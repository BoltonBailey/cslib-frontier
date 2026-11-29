/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Ideal UC signature functionality

This module defines a two-party ideal signature functionality `fsig` for the execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, after the signature functionality of Canetti
(*Universally Composable Signature, Certification, and Authentication*, 2004, Cryptology ePrint
Archive, Report 2003/239, Section 3). Party `0 : Fin 2` is the signer and party `1 : Fin 2` is the
verifier. The functionality does not depend on a signature scheme: public keys, signatures and
the verdicts of fresh verifications are supplied by the simulator through the backdoor.

In the source, the functionality hands control to the adversary within one activation. Messages
are pulled in this library's execution model, so every operation is a three-step exchange, as for
`fcom` in `CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean`: the party submits a
request (`SigInput.keyGen`, `SigInput.sign`, `SigInput.verify`), the simulator polls and answers
it on the backdoor (`SigBackQ`), and the party polls for the result. A request submitted while an
earlier request of the same kind is unanswered is ignored.

The verdict of a verification request `(pk, msg, sig)` follows the four rules of the source, in
this order (`SigState.verdict`):

1. *completeness*: if `pk` is the registered key and `(msg, sig)` was signed, accept;
2. *unforgeability*: if `pk` is the registered key, the signer is honest and `msg` was never
   signed, reject;
3. *consistency*: if the request was answered before, repeat that answer;
4. otherwise the simulator decides.

Two guards, departing from Canetti (2004, ePrint 2003/239, Section 3), keep these rules consistent
with one another across the pull-based exchange: a signature is not delivered if the same triple
was rejected before (`SigState.acceptsSig`), and with an honest signer a key is not registered if
a verification under it was accepted before (`SigState.acceptsKey`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigSlots`, `Cslib.Crypto.Protocols.UC.SigState`: the request and
  result slots of the exchanges, and the state of the functionality.
* `Cslib.Crypto.Protocols.UC.SigSlots.onInput`, `Cslib.Crypto.Protocols.UC.fsigOnInput`,
  `Cslib.Crypto.Protocols.UC.fsigOnBackdoor`: the deterministic transition functions.
* `Cslib.Crypto.Protocols.UC.fsig`: the ideal signature functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.fsig_isBounded`, `Cslib.Crypto.Protocols.UC.fsig_polyBounded`: the
  functionality makes no oracle calls.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239), Section 3: the signature functionality.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and emulation.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Interface -/

/-- Party inputs to `fsig`. The signer `0` requests key generation (`keyGen`) and signatures
(`sign msg`) and polls for their results (`pollKey`, `pollSign`). The verifier `1` requests the
verification of `sig` on `msg` under `pk` (`verify pk msg sig`) and polls for the verdict
(`pollVerify`). An input sent by the other party is ignored. -/
inductive SigInput : Type
  | keyGen
  | pollKey
  | sign (msg : List Bool)
  | pollSign
  | verify (pk msg sig : List Bool)
  | pollVerify
  deriving DecidableEq, Repr

/-- Party outputs of `fsig`: the registered public key, a signature, or a verdict. -/
inductive SigOutput : Type
  | key (pk : List Bool)
  | signature (sig : List Bool)
  | verified (ok : Bool)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fsig`. The simulator polls for an unanswered request (`pollKeyGen`,
`pollSign`, `pollVerify`) and answers it (`deliverKeyGen pk`, `deliverSign sig`,
`deliverVerify ok`). -/
inductive SigBackQ : Type
  | pollKeyGen
  | deliverKeyGen (pk : List Bool)
  | pollSign
  | deliverSign (sig : List Bool)
  | pollVerify
  | deliverVerify (ok : Bool)
  deriving DecidableEq, Repr

/-- Backdoor replies of `fsig`: whether key generation is requested, the message to be signed, the
verification request `(pk, msg, sig)` to be answered, or an acknowledgement of a delivery. -/
inductive SigBackR : Type
  | keyGenPending (pending : Bool)
  | signPending (msg : Option (List Bool))
  | verifyPending (req : Option (List Bool × List Bool × List Bool))
  | ack
  deriving DecidableEq, Repr

/-- The request and result slots of the three exchanges: the part of the state of `fsig` that the
party inputs write, which a protocol can reuse to schedule its parties (`SigSlots.onInput`). -/
structure SigSlots : Type where
  /-- Whether key generation was requested and not yet answered. -/
  keyGenPending : Bool := false
  /-- The message whose signature was requested and not yet delivered. -/
  pendingSign : Option (List Bool) := none
  /-- The last delivered signature, until the next signing request. -/
  sigOut : Option (List Bool) := none
  /-- The verification request `(pk, msg, sig)` not yet answered. -/
  pendingVerify : Option (List Bool × List Bool × List Bool) := none
  /-- The last verdict, until the next verification request. -/
  verifyOut : Option Bool := none
  deriving DecidableEq, Repr

/-- The private state of `fsig`: the slots of the three exchanges, the corruption status of the
signer, the registered key, and the ledger (`signedPairs` and `verifyTable`) consulted by the
verification rules. -/
structure SigState extends SigSlots where
  /-- Whether the signer `0` is corrupted; fixed at initialization. -/
  signerCorrupt : Bool
  /-- The registered public key, once the simulator delivered it. -/
  vk : Option (List Bool) := none
  /-- The delivered signatures, as pairs `(sig, msg)`, newest first. -/
  signedPairs : List (List Bool × List Bool) := []
  /-- The recorded verdicts, as entries `(ok, pk, msg, sig)`, newest first. -/
  verifyTable : List (Bool × List Bool × List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-! ### Ledger lookups and verification rules -/

/-- The recorded verdict on `(pk, msg, sig)`, if any: the newest matching entry of the table. -/
def lookupVerify : List (Bool × List Bool × List Bool × List Bool) →
    List Bool → List Bool → List Bool → Option Bool
  | [], _, _, _ => none
  | (ok, pk₀, msg₀, sig₀) :: tbl, pk, msg, sig =>
    if pk₀ = pk ∧ msg₀ = msg ∧ sig₀ = sig then some ok else lookupVerify tbl pk msg sig

/-- Whether some signature on `msg` was delivered. -/
def hasSignedMsg (pairs : List (List Bool × List Bool)) (msg : List Bool) : Bool :=
  pairs.any fun (_, msg₀) => msg₀ == msg

/-- Whether the signature `sig` on `msg` was delivered. -/
def hasSignedPair (pairs : List (List Bool × List Bool)) (msg sig : List Bool) : Bool :=
  pairs.any fun (sig₀, msg₀) => sig₀ == sig && msg₀ == msg

/-- Whether some verification under `pk` was accepted. -/
def hasAcceptedPk (t : List (Bool × List Bool × List Bool × List Bool)) (pk : List Bool) : Bool :=
  t.any fun (ok, pk₀, _, _) => ok && pk₀ == pk

/-- The key `pk` is registered only if no key is registered yet and, with an honest signer, no
verification under `pk` was accepted before: such a verdict would contradict the unforgeability
rule once `pk` is registered. -/
def SigState.acceptsKey (s : SigState) (pk : List Bool) : Bool :=
  s.vk.isNone && (s.signerCorrupt || !hasAcceptedPk s.verifyTable pk)

/-- The signature `sig` on `msg` is delivered only if a key is registered and the triple of that
key, `msg` and `sig` was not rejected before: the completeness rule would contradict that
verdict. -/
def SigState.acceptsSig (s : SigState) (msg sig : List Bool) : Bool :=
  match s.vk with
  | some pk => lookupVerify s.verifyTable pk msg sig != some false
  | none => false

/-- The verdict on `(pk, msg, sig)` together with the updated table of verdicts, where `ok` is the
simulator's proposal. The rules apply in this order: completeness, unforgeability (which also
records `false` in `verifyTable`), consistency, and finally the simulator's proposal (recorded in
`verifyTable`). -/
def SigState.verdict (s : SigState) (pk msg sig : List Bool) (ok : Bool) :
    Bool × List (Bool × List Bool × List Bool × List Bool) :=
  if s.vk = some pk ∧ hasSignedPair s.signedPairs msg sig = true then (true, s.verifyTable)
  else if s.vk = some pk ∧ s.signerCorrupt = false ∧ hasSignedMsg s.signedPairs msg = false then
    (false, (false, pk, msg, sig) :: s.verifyTable)
  else match lookupVerify s.verifyTable pk msg sig with
    | some recorded => (recorded, s.verifyTable)
    | none => (ok, (ok, pk, msg, sig) :: s.verifyTable)

/-! ### Transitions -/

/-- The signer's inputs on the slots, given the registered key `vk`: `keyGen` (before a key is
registered) and `sign msg` (after a key is registered) record a request unless one is unanswered;
`pollKey` and `pollSign` read the results. -/
def SigSlots.onSigner (p : SigSlots) (vk : Option (List Bool)) :
    SigInput → Option SigOutput × SigSlots
  | .keyGen =>
    (none, if vk.isNone && !p.keyGenPending then { p with keyGenPending := true } else p)
  | .pollKey => (vk.map .key, p)
  | .sign msg =>
    (none, if vk.isSome && p.pendingSign.isNone then
      { p with pendingSign := some msg, sigOut := none } else p)
  | .pollSign => (p.sigOut.map .signature, p)
  | _ => (none, p)

/-- The verifier's inputs on the slots: `verify pk msg sig` records a request unless one is
unanswered, and `pollVerify` reads the verdict. -/
def SigSlots.onVerifier (p : SigSlots) : SigInput → Option SigOutput × SigSlots
  | .verify pk msg sig =>
    (none, if p.pendingVerify.isNone then
      { p with pendingVerify := some (pk, msg, sig), verifyOut := none } else p)
  | .pollVerify => (p.verifyOut.map .verified, p)
  | _ => (none, p)

/-- The party inputs on the slots, given the registered key `vk`: signer `0` and verifier `1`. -/
def SigSlots.onInput (p : SigSlots) (vk : Option (List Bool)) (i : Fin 2) (x : SigInput) :
    Option SigOutput × SigSlots :=
  if i = 0 then p.onSigner vk x else p.onVerifier x

/-- The party port of `fsig`: `SigSlots.onInput` on the slots, with the registered key. -/
def fsigOnInput (i : Fin 2) (x : SigInput) (s : SigState) : Option SigOutput × SigState :=
  ((s.toSigSlots.onInput s.vk i x).1, { s with toSigSlots := (s.toSigSlots.onInput s.vk i x).2 })

/-- The backdoor of `fsig`. Polls return the unanswered requests. `deliverKeyGen pk` registers
`pk` if key generation is requested and `SigState.acceptsKey` holds; `deliverSign sig` releases
`sig` for the requested message and records the pair if `SigState.acceptsSig` holds; and
`deliverVerify ok` answers the verification request with `SigState.verdict`. A delivery that does
not apply leaves the state unchanged, so the simulator may repeat it. -/
def fsigOnBackdoor (q : SigBackQ) (s : SigState) : SigBackR × SigState :=
  match q with
  | .pollKeyGen => (.keyGenPending s.keyGenPending, s)
  | .deliverKeyGen pk =>
    (.ack, if s.keyGenPending && s.acceptsKey pk then
      { s with keyGenPending := false, vk := some pk } else s)
  | .pollSign => (.signPending s.pendingSign, s)
  | .deliverSign sig =>
    (.ack, match s.pendingSign with
      | some msg =>
        if s.acceptsSig msg sig then
          { s with pendingSign := none, sigOut := some sig,
                   signedPairs := (sig, msg) :: s.signedPairs }
        else s
      | none => s)
  | .pollVerify => (.verifyPending s.pendingVerify, s)
  | .deliverVerify ok =>
    (.ack, match s.pendingVerify with
      | some (pk, msg, sig) =>
        { s with pendingVerify := none, verifyOut := some (s.verdict pk msg sig ok).1,
                 verifyTable := (s.verdict pk msg sig ok).2 }
      | none => s)

/-- The ideal signature functionality for signer `0 : Fin 2` and verifier `1 : Fin 2`, after
Canetti (2004, Cryptology ePrint Archive, Report 2003/239, Section 3). It is deterministic and
independent of any signature scheme; the corruption set only fixes the signer's status. -/
def fsig : IdealFunctionality 2 SigInput SigOutput SigBackQ SigBackR where
  State := SigState
  init _ C := pure { signerCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput i x s := pure (fsigOnInput i x s)
  onBackdoor q s := pure (fsigOnBackdoor q s)

/-! ### Call budgets -/

/-- `fsig` is deterministic and makes no oracle calls in any activation, from any state. -/
theorem fsig_isBounded (κ : ℕ) (C : Finset (Fin 2)) : (fsig.toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fsig` has polynomial call budget `0`. -/
theorem fsig_polyBounded : fsig.toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fsig_isBounded κ C

end Cslib.Crypto.Protocols.UC
