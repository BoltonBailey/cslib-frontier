/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Ideal key exchange

This module defines a two-party ideal key exchange functionality `fke` for the execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`. If no party is corrupted, the functionality
draws the key from the law `keyGen κ` when it starts. If some party is corrupted, the adversary
chooses the key, once, in the key domain `dom κ`. In both cases the adversary decides when each
party may obtain the key, and a party obtains it at its next activation after that.

The functionality is a construction of this library after the key exchange functionality of
Canetti and Krawczyk (*Universally Composable Notions of Key Exchange and Secure Channels*, 2002),
not that definition. The differences are conventions of this library:

* *Queried backdoor.* Messages are pulled in this execution model. The functionality does not
  notify the adversary; the adversary queries the backdoor, and every reply tells it which parties
  have asked for a key.
* *Static corruption.* The corrupted parties are fixed before the execution. The functionality
  reads them only when it starts, to decide who chooses the key.
* *One session, two parties.* There are no session identifiers and no party identities beyond
  `0 : Fin 2` and `1 : Fin 2`.
* *Keys are words.* The key law and the key domain are parameters, indexed by the security
  parameter, which the functionality stores when it starts.

Multi-session and adaptive-corruption key exchange and push-based extensions are tracked in #8377;
computational key-exchange realizations and polynomial-time certificates are tracked in #6043.

Nothing is proved about the functionality here. It is given by its two step functions on the
state, and it is the ideal key source of the one-time-pad secure channel of
`CslibFrontier/Crypto/Protocols/UC/Constructions/OTPSecureChannel.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.KeState`: the state, with the flag operations `KeState.setReq`,
  `KeState.out` and `KeState.setOut`.
* `Cslib.Crypto.Protocols.UC.fke`: the key exchange functionality, with the steps
  `KeState.input` and `KeState.backdoor`.

## References

* R. Canetti, H. Krawczyk, *Universally Composable Notions of Key Exchange and Secure Channels*,
  2002: the key exchange functionality.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: the framework.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-- Backdoor queries of `fke`: read the request flags (`status`), let party `i` obtain the key
(`deliver i`), or choose the key (`setKey k`). Every query is answered with the request flags
after it. -/
inductive KeBackdoor : Type
  | status
  | deliver (i : Fin 2)
  | setKey (k : List Bool)
  deriving DecidableEq, Repr

/-- The state of `fke`. -/
structure KeState : Type where
  /-- The security parameter, stored at initialization; it fixes the key domain. -/
  secParam : ℕ
  /-- Whether some party is corrupted, in which case the adversary chooses the key. -/
  external : Bool
  /-- The key, once it is fixed. -/
  key : Option (List Bool)
  /-- Whether party `0` has asked for the key. -/
  req0 : Bool := false
  /-- Whether party `1` has asked for the key. -/
  req1 : Bool := false
  /-- Whether party `0` may obtain the key. -/
  out0 : Bool := false
  /-- Whether party `1` may obtain the key. -/
  out1 : Bool := false
  deriving DecidableEq, Repr

/-- Record that party `i` has asked for the key. -/
def KeState.setReq (s : KeState) (i : Fin 2) : KeState :=
  if i = 0 then { s with req0 := true } else { s with req1 := true }

/-- Whether party `i` may obtain the key. -/
def KeState.out (s : KeState) (i : Fin 2) : Bool :=
  if i = 0 then s.out0 else s.out1

/-- Let party `i` obtain the key. -/
def KeState.setOut (s : KeState) (i : Fin 2) : KeState :=
  if i = 0 then { s with out0 := true } else { s with out1 := true }

/-- The step of `fke` on an activation of party `i`, as a function of the state: the party's
output and the next state. The request is recorded, and the key is returned once the adversary has
let party `i` obtain it. -/
def KeState.input (i : Fin 2) (s : KeState) : Option (List Bool) × KeState :=
  let s₁ : KeState := s.setReq i
  (if s₁.out i then s₁.key else none, s₁)

/-- The step of `fke` on the backdoor query `q`, as a function of the state, for the key domain
`dom`: the request flags after the query and the next state. -/
def KeState.backdoor (dom : ℕ → List Bool → Bool) (q : KeBackdoor) (s : KeState) :
    (Bool × Bool) × KeState :=
  let s₁ : KeState := match q with
    | .status => s
    | .deliver i => if s.key.isSome then s.setOut i else s
    | .setKey k =>
      if s.external && s.key.isNone && dom s.secParam k then { s with key := some k } else s
  ((s₁.req0, s₁.req1), s₁)

/-- Two-party key exchange for the key law `keyGen` and the key domain `dom`: two parties, static
corruption, one key, queried backdoor. If no party is corrupted the key is drawn from `keyGen κ`
at initialization; otherwise the adversary chooses it with `setKey`, once, in `dom κ`. An
activation of party `i` records its request and returns the key if the adversary has issued
`deliver i`, which has an effect only once the key is fixed. Every backdoor reply is the pair of
request flags.

This is a construction of this library after the key exchange functionality of Canetti and
Krawczyk (2002), not that definition: the adversary queries instead of being notified, corruption
is static, and there is a single session between two fixed parties. -/
def fke (keyGen : ℕ → ProbComp (List Bool)) (dom : ℕ → List Bool → Bool) :
    IdealFunctionality 2 Unit (List Bool) KeBackdoor (Bool × Bool) where
  State := KeState
  init κ C :=
    if C = ∅ then
      (fun k => ({ secParam := κ, external := false, key := some k } : KeState)) <$> keyGen κ
    else pure { secParam := κ, external := true, key := none }
  onInput i _ s := pure (KeState.input i s)
  onBackdoor q s := pure (KeState.backdoor dom q s)

end Cslib.Crypto.Protocols.UC
