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
Archive, Report 2003/239, August 15 revision, Section 2.2). Party `0 : Fin 2` is the signer and
party `1 : Fin 2` is the verifier. The functionality does not depend on a signature scheme: public
keys, signatures and the verdicts of fresh verifications are supplied by the simulator through the
backdoor.

## Functionality box (textbook style)

```text
+-----------------------------------------------------------------------------------------+
| Ideal Functionality fsig (deterministic, scheme-independent)                            |
| Parties: 0 (signer), 1 (verifier). Static C captured once: signerCorrupt := (0 in C).   |
| State:   slots (keyGenPending, pendingSign, sigOut, pendingVerify, verifyOut),          |
|          vk : Option (List Bool) := none, signedPairs : List (sig, msg) := [],          |
|          verifyTable : List (ok, pk, msg, sig) := [].                                   |
+-----------------------------------------------------------------------------------------+
| Party 0 (signer) -- SigSlots.onSigner:                                                  |
|   keyGen:   if vk = none and !keyGenPending, set keyGenPending := true; return none.    |
|   pollKey:  return vk.map .key.  (Non-consuming poll.)                                  |
|   sign m:   if vk is some _ and pendingSign = none,                                     |
|               set pendingSign := some m, sigOut := none; return none.                   |
|   pollSign: return sigOut.map .signature.  (Non-consuming until next accepted sign.)    |
| Party 1 (verifier) -- SigSlots.onVerifier:                                              |
|   verify pk m s: if pendingVerify = none,                                               |
|                   set pendingVerify := some (pk, m, s), verifyOut := none; return none. |
|   pollVerify:    return verifyOut.map .verified.  (Non-consuming until next verify.)    |
|   (Cross-role party inputs are no-ops returning none.)                                  |
+-----------------------------------------------------------------------------------------+
| Backdoor -- fsigOnBackdoor:                                                             |
|   pollKeyGen / pollSign / pollVerify: return pending slot contents.                     |
|   deliverKeyGen pk: if keyGenPending and acceptsKey pk                                  |
|       (vk = none and (signerCorrupt or no prior true entry for pk in verifyTable)),     |
|       set keyGenPending := false, vk := some pk.  Return ack.                           |
|   deliverSign sig:  if pendingSign = some m and acceptsSig m sig                        |
|       (vk = some pk and lookupVerify verifyTable pk m sig != some false),               |
|       clear pendingSign, set sigOut := some sig, prepend (sig, m) to signedPairs.       |
|       Return ack.                                                                       |
|   deliverVerify ok: if pendingVerify = some (pk, m, sig), clear pendingVerify,          |
|       compute (b, tbl') := SigState.verdict pk m sig ok in 4-rule order:                |
|         1. Completeness:   vk = some pk and (sig, m) in signedPairs        => true      |
|         2. Unforgeability: vk = some pk, !signerCorrupt, m never signed    => false     |
|                            (and prepend (false, pk, m, sig) to verifyTable)             |
|         3. Consistency:    lookupVerify verifyTable pk m sig = some b0     => b0        |
|         4. Simulator:      otherwise use ok and record (ok, pk, m, sig).                |
|       Set verifyOut := some b, verifyTable := tbl'.  Return ack.                        |
+-----------------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

In the source, the functionality hands control to the adversary within one activation. Messages
are pulled in this library's execution model, so every operation is a three-step exchange, as for
`fcom` in `CslibFrontier/Crypto/Protocols/UC/Functionality/Commitment.lean`:

* *Three-step pull exchanges and single pending slots.* Each party submits a request
  (`SigInput.keyGen`, `SigInput.sign`, `SigInput.verify`), the simulator polls and answers it on
  the backdoor (`SigBackQ`), and the party polls for the result (`pollKey`, `pollSign`,
  `pollVerify`). A request submitted while an earlier request of the same kind is unanswered is
  ignored silently. Result slots (`sigOut`, `verifyOut`) are non-consuming on poll and cleared
  only when the next request of that kind is accepted; `pollKey` always returns `vk.map .key` for
  the signer (and `none` for the verifier).
* *Four-rule verdict order (`SigState.verdict`).* Verification checks (1) completeness,
  (2) unforgeability, (3) consistency with `verifyTable`, and (4) simulator choice `ok`, in that
  exact order.
* *Pull-model consistency guards.* Two guards, departing from Canetti (2004, ePrint 2003/239,
  August 15 revision, Section 2.2), keep those four rules consistent across arbitrary pull
  interleavings: a signature is not delivered if `(pk, msg, sig)` was rejected before
  (`SigState.acceptsSig`), and with an honest signer a key `pk` is not registered if a verification
  under `pk` was accepted before (`SigState.acceptsKey`). Together they preserve `SigState.Inv` and
  verdict immutability (`SigState.Inv.settled_onBackdoor`).
* *Static corruption and liveness.* `fsig` captures only `signerCorrupt := decide (0 ∈ C)` at
  `init`; whether a real protocol leaks its secret key when `0 ∈ C` is a property of that
  protocol. Delivery is adversary-scheduled (no built-in liveness).

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. Any theorem targeting or
consuming `fsig` depends on `SigState`, `SigState.acceptsKey`, `SigState.acceptsSig`,
`SigState.verdict`, `SigSlots.onInput`, `fsigOnInput`, `fsigOnBackdoor`, and `fsig` below,
together with the realizing theorem's `Profile` and corruption behavior.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigSlots`, `Cslib.Crypto.Protocols.UC.SigState`: the request and
  result slots of the exchanges, and the state of the functionality.
* `Cslib.Crypto.Protocols.UC.SigSlots.onInput`, `Cslib.Crypto.Protocols.UC.fsigOnInput`,
  `Cslib.Crypto.Protocols.UC.fsigOnBackdoor`: the deterministic transition functions.
* `Cslib.Crypto.Protocols.UC.fsig`: the ideal signature functionality.
* `Cslib.Crypto.Protocols.UC.SigState.Inv`, `Cslib.Crypto.Protocols.UC.SigState.Settled`: the
  invariant of the ledger, and the triples whose verdict no longer depends on the simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.fsig_isBounded`, `Cslib.Crypto.Protocols.UC.fsig_polyBounded`: the
  functionality makes no oracle calls.
* `Cslib.Crypto.Protocols.UC.SigState.Inv.onInput`,
  `Cslib.Crypto.Protocols.UC.SigState.Inv.onBackdoor`: every transition preserves the invariant.
* `Cslib.Crypto.Protocols.UC.SigState.Inv.verdict_of_settled`,
  `Cslib.Crypto.Protocols.UC.SigState.Inv.settled_onBackdoor`: a settled verdict is the verdict of
  every later verification of the triple, whatever the simulator proposes.
* `Cslib.Crypto.Protocols.UC.fsigOnBackdoor_deliverKeyGen`,
  `Cslib.Crypto.Protocols.UC.fsigOnBackdoor_deliverSign`,
  `Cslib.Crypto.Protocols.UC.fsigOnBackdoor_deliverVerify`: the cases of a delivery on the
  backdoor.

## References

* R. Canetti, *Universally Composable Signature, Certification, and Authentication*, 2004
  (Cryptology ePrint Archive, Report 2003/239, August 15 revision), Section 2.2: the signature
  functionality (Section 2.3 treats CMA equivalence).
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

/-- On signer `0`, `fsigOnInput` runs `SigSlots.onSigner` with the registered key. -/
theorem fsigOnInput_zero (x : SigInput) (s : SigState) :
    fsigOnInput 0 x s = ((s.toSigSlots.onSigner s.vk x).1,
      { s with toSigSlots := (s.toSigSlots.onSigner s.vk x).2 }) := rfl

/-- On verifier `1`, `fsigOnInput` runs `SigSlots.onVerifier`. -/
theorem fsigOnInput_one (x : SigInput) (s : SigState) :
    fsigOnInput 1 x s = ((s.toSigSlots.onVerifier x).1,
      { s with toSigSlots := (s.toSigSlots.onVerifier x).2 }) := rfl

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
Canetti (2004, Cryptology ePrint Archive, Report 2003/239, August 15 revision, Section 2.2). It is
deterministic and independent of any signature scheme; the corruption set only fixes the signer's
status. -/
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

/-! ### Ledger invariant -/

/-- Library infrastructure (no cited result): a recorded verdict is an entry of the table. -/
theorem mem_of_lookupVerify {tbl : List (Bool × List Bool × List Bool × List Bool)}
    {pk msg sig : List Bool} {ok : Bool} (h : lookupVerify tbl pk msg sig = some ok) :
    (ok, pk, msg, sig) ∈ tbl := by
  induction tbl with
  | nil => simp [lookupVerify] at h
  | cons entry tbl ih =>
    rcases entry with ⟨ok₀, pk₀, msg₀, sig₀⟩
    simp only [lookupVerify] at h
    split_ifs at h with hc
    · rcases hc with ⟨rfl, rfl, rfl⟩
      exact List.mem_cons.2 (Or.inl (by cases h; rfl))
    · exact List.mem_cons.2 (Or.inr (ih h))

/-- `hasSignedPair` decides membership in the list of delivered signatures. -/
private theorem hasSignedPair_iff {pairs : List (List Bool × List Bool)} {msg sig : List Bool} :
    hasSignedPair pairs msg sig = true ↔ (sig, msg) ∈ pairs := by
  simp only [hasSignedPair, List.any_eq_true, Prod.exists, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨_, _, h, h1, h2⟩ => h1 ▸ h2 ▸ h, fun h => ⟨sig, msg, h, rfl, rfl⟩⟩

/-- `hasSignedMsg` decides whether some signature on the message was delivered. -/
private theorem hasSignedMsg_iff {pairs : List (List Bool × List Bool)} {msg : List Bool} :
    hasSignedMsg pairs msg = true ↔ ∃ sig, (sig, msg) ∈ pairs := by
  simp only [hasSignedMsg, List.any_eq_true, Prod.exists, beq_iff_eq]
  exact ⟨fun ⟨s, _, h, hm⟩ => ⟨s, hm ▸ h⟩, fun ⟨s, h⟩ => ⟨s, msg, h, rfl⟩⟩

/-- Library infrastructure (no cited result): `hasAcceptedPk` decides whether the table holds an
accepted verification under the key. -/
theorem hasAcceptedPk_iff {t : List (Bool × List Bool × List Bool × List Bool)} {pk : List Bool} :
    hasAcceptedPk t pk = true ↔ ∃ msg sig, (true, pk, msg, sig) ∈ t := by
  simp only [hasAcceptedPk, List.any_eq_true, Prod.exists, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨_, _, m, s, h, h1, h2⟩ => ⟨m, s, h1 ▸ h2 ▸ h⟩,
    fun ⟨m, s, h⟩ => ⟨true, pk, m, s, h, rfl, rfl⟩⟩

/-- Library infrastructure (no cited result): a signature is delivered exactly when a key is
registered and the triple of that key, the message and the signature was not rejected. -/
theorem SigState.acceptsSig_iff {s : SigState} {msg sig : List Bool} :
    s.acceptsSig msg sig = true ↔
      ∃ pk, s.vk = some pk ∧ lookupVerify s.verifyTable pk msg sig ≠ some false := by
  unfold SigState.acceptsSig
  cases s.vk <;> simp

/-- The verdict on `(pk, msg, sig)` is settled as `ok`: the pair is signed under the registered
key `pk` and `ok = true`, or `ok` is the recorded verdict. A settled verdict is the verdict of
every later verification of the triple (`SigState.Inv.verdict_of_settled`,
`SigState.Inv.settled_onBackdoor`). -/
def SigState.Settled (s : SigState) (pk msg sig : List Bool) (ok : Bool) : Prop :=
  (ok = true ∧ s.vk = some pk ∧ (sig, msg) ∈ s.signedPairs) ∨
    lookupVerify s.verifyTable pk msg sig = some ok

/-- The invariant of the states of `fsig` that makes its verification rules consistent with one
another over time: the two guards `SigState.acceptsKey` and `SigState.acceptsSig` maintain it
(`SigState.Inv.onInput`, `SigState.Inv.onBackdoor`). Library construction (no cited definition). -/
structure SigState.Inv (s : SigState) : Prop where
  /-- Before a key is registered, no signature was delivered and none is requested. -/
  noKey : s.vk = none → s.signedPairs = [] ∧ s.pendingSign = none
  /-- Key generation is requested only while no key is registered. -/
  keyGen : s.keyGenPending = true → s.vk = none
  /-- A pair that was rejected under the registered key is not signed. -/
  rejected : ∀ pk msg sig, s.vk = some pk →
    lookupVerify s.verifyTable pk msg sig = some false → (sig, msg) ∉ s.signedPairs
  /-- With an honest signer, a message with a recorded acceptance under the registered key is
  signed. -/
  accepted : ∀ pk msg sig, s.signerCorrupt = false → s.vk = some pk →
    lookupVerify s.verifyTable pk msg sig = some true → ∃ sig', (sig', msg) ∈ s.signedPairs

/-- Library infrastructure (no cited result): the initial state of `fsig` satisfies the
invariant. -/
theorem SigState.inv_init (corrupt : Bool) : ({ signerCorrupt := corrupt } : SigState).Inv :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ _ h => absurd h (by simp),
    fun _ _ _ _ h => absurd h (by simp)⟩

/-- Library infrastructure (no cited result): party inputs preserve the invariant; they do not
touch the key or the ledger. -/
theorem SigState.Inv.onInput {s : SigState} (h : s.Inv) (i : Fin 2) (x : SigInput) :
    (fsigOnInput i x s).2.Inv := by
  fin_cases i
  · refine ⟨fun hv => ⟨(h.noKey hv).1, ?_⟩, fun hk => ?_, h.rejected, h.accepted⟩
    · change (s.toSigSlots.onSigner s.vk x).2.pendingSign = none
      rw [show s.vk = none from hv]
      cases x <;>
        simp only [SigSlots.onSigner, Option.isSome_none, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte] <;>
        (try split) <;> exact (h.noKey hv).2
    · change (s.toSigSlots.onSigner s.vk x).2.keyGenPending = true at hk
      cases x <;> dsimp only [SigSlots.onSigner] at hk <;> (try split at hk) <;>
        first | exact Option.isNone_iff_eq_none.1 (Bool.and_eq_true_iff.1 ‹_›).1 | exact h.keyGen hk
  · refine ⟨fun hv => ⟨(h.noKey hv).1, ?_⟩, fun hk => h.keyGen ?_, h.rejected, h.accepted⟩
    · change (s.toSigSlots.onVerifier x).2.pendingSign = none
      cases x <;> dsimp only [SigSlots.onVerifier] <;> (try split) <;> exact (h.noKey hv).2
    · change (s.toSigSlots.onVerifier x).2.keyGenPending = true at hk
      cases x <;> dsimp only [SigSlots.onVerifier] at hk <;> (try split at hk) <;> exact hk

/-- Library infrastructure (no cited result): the four rules of `SigState.verdict`, with the
verdict and the table that each returns: completeness, unforgeability, and consistency on a
recorded or on a fresh triple. -/
theorem SigState.verdict_spec (s : SigState) (pk msg sig : List Bool) (ok : Bool) :
    (s.vk = some pk ∧ (sig, msg) ∈ s.signedPairs ∧
        s.verdict pk msg sig ok = (true, s.verifyTable)) ∨
      (s.vk = some pk ∧ s.signerCorrupt = false ∧ (∀ sig', (sig', msg) ∉ s.signedPairs) ∧
        s.verdict pk msg sig ok = (false, (false, pk, msg, sig) :: s.verifyTable)) ∨
      ((s.vk = some pk → (sig, msg) ∉ s.signedPairs) ∧
        (s.vk = some pk → s.signerCorrupt = false → ∃ sig', (sig', msg) ∈ s.signedPairs) ∧
        ((∃ b, lookupVerify s.verifyTable pk msg sig = some b ∧
            s.verdict pk msg sig ok = (b, s.verifyTable)) ∨
          (lookupVerify s.verifyTable pk msg sig = none ∧
            s.verdict pk msg sig ok = (ok, (ok, pk, msg, sig) :: s.verifyTable)))) := by
  by_cases h1 : s.vk = some pk ∧ hasSignedPair s.signedPairs msg sig = true
  · exact Or.inl ⟨h1.1, hasSignedPair_iff.1 h1.2, by simp [SigState.verdict, h1]⟩
  · by_cases h2 : s.vk = some pk ∧ s.signerCorrupt = false ∧
        hasSignedMsg s.signedPairs msg = false
    · refine Or.inr (Or.inl ⟨h2.1, h2.2.1, fun sig' hm => by
        simpa [h2.2.2] using hasSignedMsg_iff.2 ⟨sig', hm⟩, ?_⟩)
      dsimp only [SigState.verdict]
      split_ifs
      rfl
    · refine Or.inr (Or.inr ⟨fun hv hm => h1 ⟨hv, hasSignedPair_iff.2 hm⟩, fun hv hc => ?_, ?_⟩)
      · cases hm : hasSignedMsg s.signedPairs msg
        · exact absurd ⟨hv, hc, hm⟩ h2
        · exact hasSignedMsg_iff.1 hm
      · cases hl : lookupVerify s.verifyTable pk msg sig <;>
          simp [SigState.verdict, h1, h2, hl]

/-- Library infrastructure (no cited result): unforgeability rule of `SigState.verdict`: with a
registered key, an honest signer and no delivered signature on the message, the verdict is
`false`. -/
theorem SigState.verdict_of_unsigned {s : SigState} {pk msg sig : List Bool}
    (hvk : s.vk = some pk) (hc : s.signerCorrupt = false)
    (hno : ∀ sig', (sig', msg) ∉ s.signedPairs) (ok : Bool) :
    (s.verdict pk msg sig ok).1 = false := by
  rcases s.verdict_spec pk msg sig ok with ⟨-, hm, -⟩ | ⟨-, -, -, he⟩ | ⟨-, hn2, -⟩
  · exact (hno sig hm).elim
  · rw [he]
  · exact (hno _ (hn2 hvk hc).choose_spec).elim

private theorem lookupVerify_cons {t : List (Bool × List Bool × List Bool × List Bool)}
    {b₀ : Bool} {pk msg sig pk' msg' sig' : List Bool} :
    lookupVerify ((b₀, pk, msg, sig) :: t) pk' msg' sig' =
      if pk = pk' ∧ msg = msg' ∧ sig = sig' then some b₀ else lookupVerify t pk' msg' sig' := rfl

/-- A verdict found in a table with a new head entry is the head entry or was found before. -/
private theorem lookupVerify_cons_eq_some {t : List (Bool × List Bool × List Bool × List Bool)}
    {b₀ b : Bool} {pk msg sig pk' msg' sig' : List Bool}
    (h : lookupVerify ((b₀, pk, msg, sig) :: t) pk' msg' sig' = some b) :
    (pk = pk' ∧ msg = msg' ∧ sig = sig' ∧ b₀ = b) ∨ lookupVerify t pk' msg' sig' = some b := by
  rw [lookupVerify_cons] at h
  split_ifs at h with hc
  · exact Or.inl ⟨hc.1, hc.2.1, hc.2.2, Option.some.inj h⟩
  · exact Or.inr h

/-- Library infrastructure (no cited result): a signature state accepting a key generation
delivery has no verification key yet. -/
theorem SigState.vk_none_of_acceptsKey {s : SigState} {pk : List Bool}
    (h : s.acceptsKey pk = true) : s.vk = none :=
  Option.isNone_iff_eq_none.1 (Bool.and_eq_true_iff.1 h).1

/-! ### Deliveries on the backdoor -/

/-- Library infrastructure (no cited result): a delivery of a key either leaves `fsig` unchanged
or registers the key for the pending request. -/
theorem fsigOnBackdoor_deliverKeyGen (pk : List Bool) (s : SigState) :
    (fsigOnBackdoor (.deliverKeyGen pk) s).2 = s ∨
      (s.keyGenPending = true ∧ s.acceptsKey pk = true ∧
        (fsigOnBackdoor (.deliverKeyGen pk) s).2 =
          { s with keyGenPending := false, vk := some pk }) := by
  by_cases hc : (s.keyGenPending && s.acceptsKey pk) = true
  · exact Or.inr ⟨(Bool.and_eq_true_iff.1 hc).1, (Bool.and_eq_true_iff.1 hc).2,
      by simp only [fsigOnBackdoor, hc, ↓reduceIte]⟩
  · exact Or.inl (by simp only [fsigOnBackdoor, hc, Bool.false_eq_true, ↓reduceIte])

/-- Library infrastructure (no cited result): a delivery of a signature either leaves `fsig`
unchanged or releases the signature for the pending message and records the pair. -/
theorem fsigOnBackdoor_deliverSign (sig : List Bool) (s : SigState) :
    (fsigOnBackdoor (.deliverSign sig) s).2 = s ∨
      ∃ msg, s.pendingSign = some msg ∧ s.acceptsSig msg sig = true ∧
        (fsigOnBackdoor (.deliverSign sig) s).2 =
          { s with pendingSign := none, sigOut := some sig,
                   signedPairs := (sig, msg) :: s.signedPairs } := by
  cases hp : s.pendingSign with
  | none => exact Or.inl (by simp only [fsigOnBackdoor, hp])
  | some msg =>
    by_cases ha : s.acceptsSig msg sig = true
    · exact Or.inr ⟨msg, rfl, ha, by simp only [fsigOnBackdoor, hp, ha, ↓reduceIte]⟩
    · exact Or.inl (by simp only [fsigOnBackdoor, hp, ha, Bool.false_eq_true, ↓reduceIte])

/-- Library infrastructure (no cited result): a delivery of a verdict leaves `fsig` unchanged
when no verification is pending, and otherwise answers the pending request with
`SigState.verdict`. -/
theorem fsigOnBackdoor_deliverVerify (ok : Bool) (s : SigState) :
    (s.pendingVerify = none ∧ (fsigOnBackdoor (.deliverVerify ok) s).2 = s) ∨
      ∃ pk msg sig, s.pendingVerify = some (pk, msg, sig) ∧
        (fsigOnBackdoor (.deliverVerify ok) s).2 =
          { s with pendingVerify := none, verifyOut := some (s.verdict pk msg sig ok).1,
                   verifyTable := (s.verdict pk msg sig ok).2 } := by
  cases hp : s.pendingVerify with
  | none => exact Or.inl ⟨rfl, by simp only [fsigOnBackdoor, hp]⟩
  | some r =>
    obtain ⟨pk, msg, sig⟩ := r
    exact Or.inr ⟨pk, msg, sig, rfl, by simp only [fsigOnBackdoor, hp]⟩

/-- Library infrastructure (no cited result): backdoor queries to `fsig` do not change the
signer's corruption status. -/
theorem fsigOnBackdoor_signerCorrupt (q : SigBackQ) (s : SigState) :
    (fsigOnBackdoor q s).2.signerCorrupt = s.signerCorrupt := by
  cases q with
  | deliverKeyGen pk =>
    rcases fsigOnBackdoor_deliverKeyGen pk s with h | ⟨-, -, h⟩ <;>
      exact (congrArg SigState.signerCorrupt h).trans rfl
  | deliverSign sig =>
    rcases fsigOnBackdoor_deliverSign sig s with h | ⟨msg, -, -, h⟩ <;>
      exact (congrArg SigState.signerCorrupt h).trans rfl
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok s with ⟨-, h⟩ | ⟨pk, msg, sig, -, h⟩ <;>
      exact (congrArg SigState.signerCorrupt h).trans rfl
  | _ => rfl

/-- Library infrastructure (no cited result): a backdoor query to `fsig` leaves `vk` unchanged
unless it registers a key, clearing `keyGenPending` from a state with `vk = none`. -/
theorem fsigOnBackdoor_vk_eq_or (q : SigBackQ) (s : SigState) :
    (fsigOnBackdoor q s).2.vk = s.vk ∨
      (s.keyGenPending = true ∧ s.vk = none ∧ (fsigOnBackdoor q s).2.keyGenPending = false) := by
  cases q with
  | deliverKeyGen pk =>
    rcases fsigOnBackdoor_deliverKeyGen pk s with h | ⟨hkg, ha, h⟩
    · exact Or.inl (congrArg SigState.vk h)
    · exact Or.inr ⟨hkg, SigState.vk_none_of_acceptsKey ha,
        congrArg (fun x : SigState => x.keyGenPending) h⟩
  | deliverSign sig =>
    rcases fsigOnBackdoor_deliverSign sig s with h | ⟨_, _, _, h⟩ <;>
      exact Or.inl ((congrArg SigState.vk h).trans rfl)
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok s with ⟨_, h⟩ | ⟨_, _, _, _, h⟩ <;>
      exact Or.inl ((congrArg SigState.vk h).trans rfl)
  | _ => exact Or.inl rfl

/-- Library infrastructure (no cited result): backdoor queries preserve the invariant. The guard
`SigState.acceptsKey` keeps recorded acceptances away from a newly registered key,
`SigState.acceptsSig` keeps rejected pairs unsigned, and `SigState.verdict` records only verdicts
that the rules allow. -/
theorem SigState.Inv.onBackdoor {s : SigState} (h : s.Inv) (q : SigBackQ) :
    (fsigOnBackdoor q s).2.Inv := by
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact h
  | deliverKeyGen pk =>
    rcases fsigOnBackdoor_deliverKeyGen pk s with hs | ⟨-, hacc, hs⟩ <;> rw [hs]
    · exact h
    · have hvk : s.vk = none := SigState.vk_none_of_acceptsKey hacc
      have hguard : (s.signerCorrupt || !hasAcceptedPk s.verifyTable pk) = true :=
        (Bool.and_eq_true_iff.1 hacc).2
      refine ⟨fun hv => absurd hv (by simp), fun hk => absurd hk (by simp),
        fun _ _ _ _ _ hm => List.not_mem_nil ((h.noKey hvk).1 ▸ hm),
        fun pk' msg sig hcor hpk hl => ?_⟩
      have hcor' : s.signerCorrupt = false := hcor
      have hacc' : hasAcceptedPk s.verifyTable pk = true :=
        hasAcceptedPk_iff.2 ⟨msg, sig, Option.some.inj hpk ▸ mem_of_lookupVerify hl⟩
      simp [hcor', hacc'] at hguard
  | deliverSign sig =>
    rcases fsigOnBackdoor_deliverSign sig s with hs | ⟨msg, -, hacc, hs⟩ <;> rw [hs]
    · exact h
    · obtain ⟨pk, hvk, hne⟩ := SigState.acceptsSig_iff.1 hacc
      refine ⟨fun hv => absurd (hvk.symm.trans hv) (Option.some_ne_none pk), h.keyGen,
        fun pk' msg' sig' hpk hl hmem => ?_, fun pk' msg' sig' hcor hpk hl =>
          let ⟨sig'', hm⟩ := h.accepted pk' msg' sig' hcor hpk hl
          ⟨sig'', List.mem_cons_of_mem _ hm⟩⟩
      rcases List.mem_cons.1 hmem with heq | hold
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact hne (Option.some.inj (hpk.symm.trans hvk) ▸ hl)
      · exact h.rejected pk' msg' sig' hpk hl hold
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok s with ⟨-, hs⟩ | ⟨pk, msg, sig, -, hs⟩ <;> rw [hs]
    · exact h
    · rcases s.verdict_spec pk msg sig ok with
        ⟨-, -, he⟩ | ⟨-, -, hm, he⟩ | ⟨hn1, hn2, ⟨_, -, he⟩ | ⟨-, he⟩⟩ <;> simp only [he]
      · exact ⟨h.noKey, h.keyGen, h.rejected, h.accepted⟩
      · refine ⟨h.noKey, h.keyGen, fun pk' msg' sig' hv hl => ?_,
            fun pk' msg' sig' hcor hv hl => ?_⟩
        · exact (lookupVerify_cons_eq_some hl).elim
            (fun ⟨rfl, rfl, rfl, _⟩ => hm sig) (h.rejected pk' msg' sig' hv)
        · exact (lookupVerify_cons_eq_some hl).elim
            (fun ⟨_, _, _, hb⟩ => nomatch hb) (h.accepted pk' msg' sig' hcor hv)
      · exact ⟨h.noKey, h.keyGen, h.rejected, h.accepted⟩
      · refine ⟨h.noKey, h.keyGen, fun pk' msg' sig' hv hl => ?_,
            fun pk' msg' sig' hcor hv hl => ?_⟩
        · exact (lookupVerify_cons_eq_some hl).elim
            (fun ⟨rfl, rfl, rfl, _⟩ => hn1 hv) (h.rejected pk' msg' sig' hv)
        · exact (lookupVerify_cons_eq_some hl).elim
            (fun ⟨rfl, rfl, rfl, _⟩ => hn2 hv hcor) (h.accepted pk' msg' sig' hcor hv)

/-- Library infrastructure (no cited result): a settled verdict is the verdict of the
verification rules, whatever the simulator proposes. -/
theorem SigState.Inv.verdict_of_settled {s : SigState} (h : s.Inv) {pk msg sig : List Bool}
    {b : Bool} (hs : s.Settled pk msg sig b) (ok : Bool) : (s.verdict pk msg sig ok).1 = b := by
  rcases s.verdict_spec pk msg sig ok with
    ⟨hv, hm, he⟩ | ⟨hv, hc, hm, he⟩ | ⟨hn1, -, ⟨b', hl, he⟩ | ⟨hl, he⟩⟩ <;> rw [he]
  · rcases hs with ⟨hb, -, -⟩ | hl
    · exact hb.symm
    · cases b <;> first | exact absurd hm (h.rejected pk msg sig hv hl) | rfl
  · rcases hs with ⟨-, -, hm'⟩ | hl
    · exact absurd hm' (hm sig)
    · cases b <;> first | rfl | exact absurd (h.accepted pk msg sig hc hv hl).choose_spec (hm _)
  · exact hs.elim (fun ⟨_, hv, hm⟩ => absurd hm (hn1 hv))
      fun hl' => Option.some.inj (hl.symm.trans hl')
  · exact hs.elim (fun ⟨_, hv, hm⟩ => absurd hm (hn1 hv)) fun hl' => by cases hl.symm.trans hl'

/-- A recorded verdict stays recorded when a verification is answered. -/
private theorem SigState.Inv.lookup_verdict {s : SigState} (h : s.Inv)
    {pk msg sig pk' msg' sig' : List Bool} {b ok : Bool}
    (hl : lookupVerify s.verifyTable pk msg sig = some b) :
    lookupVerify (s.verdict pk' msg' sig' ok).2 pk msg sig = some b := by
  rcases s.verdict_spec pk' msg' sig' ok with
    ⟨-, -, he⟩ | ⟨hv, hc, hm, he⟩ | ⟨-, -, ⟨_, -, he⟩ | ⟨hn, he⟩⟩ <;> rw [he]
  · exact hl
  · rw [lookupVerify_cons]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl, rfl⟩
      cases b <;> first | rfl | exact absurd (h.accepted _ _ _ hc hv hl).choose_spec (hm _)
    · exact hl
  · exact hl
  · rw [lookupVerify_cons]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl, rfl⟩
      cases hn.symm.trans hl
    · exact hl

/-- Library infrastructure (no cited result): a settled verdict stays settled under every backdoor
query: the key is registered once, signatures are only added, and a recorded verdict is not
overwritten. -/
theorem SigState.Inv.settled_onBackdoor {s : SigState} (h : s.Inv) {pk msg sig : List Bool}
    {b : Bool} (hs : s.Settled pk msg sig b) (q : SigBackQ) :
    (fsigOnBackdoor q s).2.Settled pk msg sig b := by
  cases q with
  | pollKeyGen | pollSign | pollVerify => exact hs
  | deliverKeyGen pk' =>
    rcases fsigOnBackdoor_deliverKeyGen pk' s with he | ⟨-, hacc, he⟩ <;> rw [he]
    · exact hs
    · exact hs.elim (fun ⟨_, hv, _⟩ => by cases (SigState.vk_none_of_acceptsKey hacc).symm.trans hv)
        Or.inr
  | deliverSign sig' =>
    rcases fsigOnBackdoor_deliverSign sig' s with he | ⟨_, -, -, he⟩ <;> rw [he]
    · exact hs
    · exact hs.elim (fun ⟨hb, hv, hm⟩ => Or.inl ⟨hb, hv, List.mem_cons_of_mem _ hm⟩) Or.inr
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok s with ⟨-, he⟩ | ⟨_, _, _, -, he⟩ <;> rw [he]
    · exact hs
    · exact hs.elim Or.inl fun hl => Or.inr (h.lookup_verdict hl)

/-- Library infrastructure (no cited result): answering the verification request `(pk, msg, sig)`
settles its verdict. -/
theorem SigState.settled_deliverVerify {s : SigState} {pk msg sig : List Bool}
    (hp : s.pendingVerify = some (pk, msg, sig)) (ok : Bool) :
    (fsigOnBackdoor (.deliverVerify ok) s).2.Settled pk msg sig (s.verdict pk msg sig ok).1 := by
  simp only [fsigOnBackdoor, hp]
  rcases s.verdict_spec pk msg sig ok with
    ⟨hv, hm, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, ⟨_, hl, hw⟩ | ⟨-, hw⟩⟩ <;> rw [hw]
  · exact Or.inl ⟨rfl, hv, hm⟩
  · exact Or.inr (by simp [lookupVerify_cons])
  · exact Or.inr hl
  · exact Or.inr (by simp [lookupVerify_cons])

/-- Library infrastructure (no cited result): an entry of the table after a verification is an
entry from before, or the verdict just given. -/
theorem SigState.mem_verdict {s : SigState} {pk msg sig : List Bool} {ok : Bool}
    {entry : Bool × List Bool × List Bool × List Bool}
    (he : entry ∈ (s.verdict pk msg sig ok).2) :
    entry ∈ s.verifyTable ∨ entry = ((s.verdict pk msg sig ok).1, pk, msg, sig) := by
  rcases s.verdict_spec pk msg sig ok with
    ⟨-, -, hw⟩ | ⟨-, -, -, hw⟩ | ⟨-, -, ⟨_, -, hw⟩ | ⟨-, hw⟩⟩ <;> rw [hw] at he ⊢
  · exact Or.inl he
  · exact (List.mem_cons.1 he).symm
  · exact Or.inl he
  · exact (List.mem_cons.1 he).symm

end Cslib.Crypto.Protocols.UC
