/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Synchronous multi-signer PKI hybrid functionality `fsyncSig`

This module defines the `n`-party synchronous authenticated-round and ideal-PKI hybrid
functionality `fsyncSig` (`Cslib.Crypto.Protocols.UC.fsyncSig`) for the call-bounded
static-corruption UC execution model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`).

## Functionality box (textbook style)

```text
+--------------------------------------------------------------------------------+
| Ideal Functionality fsyncSig (n : N) (sender : Fin n) (rounds : N) (M : Type)  |
| Parties: i : Fin n. Captures corrupt := C at init; honest i not in C use       |
|          sendRound/readInbox, while corrupt i in C inject via backdoor.        |
| State:   corrupt := C, currentRound := 0, (pointwise) signed := {},            |
|          ready := false, outbox := {}, injected := {}, delivered := {}.        |
+--------------------------------------------------------------------------------+
| Party i -- SyncSigIn.readInbox / sendRound r chains:                           |
|   readInbox:          return some (.inbox currentRound prev) where prev is     |
|     {} if currentRound = 0, else delivered (currentRound - 1) i. (Non-consum.) |
|   sendRound r chains: if i not in corrupt && r = currentRound &&               |
|     currentRound < rounds && !ready i: filter chains by canSendChain sender i  |
|     (r = 0: i = sender && signers = [sender]; r > 0: getLast? = some i &&      |
|     i not in dropLast && {msg, dropLast} in delivered (r - 1) i) into          |
|     validChains, union validChains.image msg into signed i, set outbox i :=    |
|     validChains, and set ready i := true. Return some .ack (else no-op).       |
+--------------------------------------------------------------------------------+
| Backdoor -- SyncSigBackQ.inspectParty i / inject recipient ch / advanceRound:  |
|   inspectParty i:      return .partyView currentRound (ready i) (outbox i).    |
|   inject recipient ch: if corrupt != {} && currentRound < rounds && ch.isValid |
|     sender corrupt signed currentRound = true, insert ch into injected         |
|     recipient and return .injected true; else return .injected false.          |
|   advanceRound:        if currentRound < rounds && (forall i not in corrupt,   |
|     ready i = true), set delivered currentRound j := honestOutboxChains        |
|     corrupt outbox union injected j, increment currentRound, reset             |
|     ready/outbox/injected, return .advanced true; else return .advanced false. |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

`fsyncSig n sender rounds M` is **novel to this library**: it jointly idealizes both an
unforgeable multi-signer PKI and synchronous point-to-point round delivery in one pull-based
`IdealFunctionality`, using value-level (non-nested) signatures. Its relation to `fsig`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/Signature.lean`) or to any standard synchronous
certification functionality is not established here.

* *Queried backdoor and non-consuming unordered inbox reads.* Parties pull their previous-round
  inbox via `SyncSigIn.readInbox` (non-consuming, returning `inbox 0 ∅` in round `0`), and the
  adversary pulls party status/outboxes via `SyncSigBackQ.inspectParty i`. Delivered inboxes are
  unordered `Finset` unions `honestOutboxChains s.corrupt s.outbox ∪ s.injected j`, so honest
  recipients cannot infer the corruption set `s.corrupt` from message ordering or duplicate
  multiplicity.
* *Value-level ideal-PKI unforgeability (`SyncSigChain.isValid`) and honest provenance
  (`SyncSigState.canSendChain`).* The functionality maintains a per-party authentic signature
  ledger `signed : Fin n → Finset M`. A chain `(msg, signers)` is valid for 0-indexed round `r`
  (chain length `r + 1`) iff `signers.head? = some sender`, `signers.Nodup`,
  `signers.length = r + 1`, and every honest signer `p ∈ signers` (`p ∉ C`) has authentically
  signed `msg` (`msg ∈ signed p`). When at least one party is corrupted (`s.corrupt.Nonempty`),
  corrupted parties `p ∈ C` may freely sign and inject arbitrary valid chains via `inject` whose
  only honest signers already signed `msg` (value-level rather than syntactically nested as in
  [DolevStrong1983] §4, pp. 661–662, giving the adversary strictly more splicing freedom); when
  `C = ∅`, `inject` unconditionally rejects (matching authenticated point-to-point channels with no
  corrupted sender to spoof or splice chains). Honest parties `i ∉ C` submitting `sendRound` are
  restricted by
  `SyncSigState.canSendChain`: at round `0`, only `i = sender` may initiate `[sender]`; at round
  `r > 0`, party `i` may only extend a chain present in `delivered (r - 1) i` by appending itself
  as a fresh last signer (`i ∉ dropLast`), and only accepted chains are recorded in `signed i`.
  Because `canSendChain` does not inspect `corrupt`, honest parties cannot forge corrupt-party
  signatures or use `sendRound` as a corruption-set oracle.
* *Synchronous round barrier with a rushing adversary.* During round `currentRound < rounds`, each
  honest party `i ∉ C` submits its round batch via `SyncSigIn.sendRound` (filtering by
  `canSendChain`, recording `validChains.image msg` in `signed i`, populating `outbox i`, and
  setting
  `ready i := true`; `sendRound` from a corrupted party `i ∈ C` is a no-op returning `some .ack`,
  since corrupted parties communicate via `inject`). The adversary may inspect any party's outbox
  (`inspectParty`) and, whenever `s.corrupt.Nonempty`, inject valid chains targeted to individual
  recipients (`inject`, modeling rushing and equivocation by corrupted parties). Calling
  `advanceRound` succeeds only once
  `∀ i, i ∉ s.corrupt → s.ready i = true` (and `currentRound < rounds`), and atomically delivers
  the unordered union of every honest party's `outbox` and recipient-specific adversary injections
  into `delivered currentRound`, advancing `currentRound` by `1` and resetting `ready`, `outbox`,
  and `injected`. Delivery is adversary-scheduled (no built-in liveness guarantee).
* *Relation to `Cslib.Distributed.Byzantine.SignedChain` & call-bounded model.*
  `CslibFrontier/Computability/Distributed/Byzantine/DolevStrong.lean` defines a similar two-field
  chain record `SignedChain P V` ordered outermost-first (`getLast? = some dealer`). Here
  `SyncSigChain n M` is kept standalone to avoid pulling that lockstep distributed-systems
  development into `UC/Functionality/`, uses `head?`-rooted tail-appended signer order, and derives
  `Repr`. `fsyncSig_polyBounded` proves zero oracle calls per activation (counting oracle/coin
  draws only, not PPT ITM runtime).

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. The security meaning of any
theorem mentioning `fsyncSig` depends on `SyncSigChain`, `SyncSigChain.isValid`, `SyncSigIn`,
`SyncSigOut`, `SyncSigBackQ`, `SyncSigBackR`, `SyncSigState`, `SyncSigState.canSendChain`,
`honestOutboxChains`, `SyncSigState.onInput`, `SyncSigState.onBackdoor`,
`SyncSigState.stepRouted`, and `fsyncSig` below, together with any realizing theorem's `Profile`
and companion completeness guarantee.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSigChain`, `Cslib.Crypto.Protocols.UC.SyncSigChain.isValid`:
  signature chains and ideal-PKI round-validity predicate.
* `Cslib.Crypto.Protocols.UC.SyncSigIn`, `Cslib.Crypto.Protocols.UC.SyncSigOut`,
  `Cslib.Crypto.Protocols.UC.SyncSigBackQ`, `Cslib.Crypto.Protocols.UC.SyncSigBackR`,
  `Cslib.Crypto.Protocols.UC.SyncSigState`, `Cslib.Crypto.Protocols.UC.SyncSigState.canSendChain`:
  ports, state, and honest provenance predicate of `fsyncSig`.
* `Cslib.Crypto.Protocols.UC.fsyncSig`: the synchronous multi-signer PKI ideal functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.SyncSigChain.exists_honest_signer_of_card_le`: pigeonhole lemma
  showing every valid chain of length `t + 1` contains an honest signer who signed `msg` when
  `C.card ≤ t`.
* `Cslib.Crypto.Protocols.UC.SyncSigChain.sender_signed_of_isValid`: any valid chain with an
  honest sender requires `sender` to have authentically signed `msg`.
* `Cslib.Crypto.Protocols.UC.SyncSigState.isValid_of_canSendChain`: derived `SyncSigChain.isValid`
  preservation from honest sender/receipt provenance.
* `Cslib.Crypto.Protocols.UC.fsyncSig_polyBounded`: `fsyncSig` has polynomial call budget `0`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §4 (pp. 661–663), synchronous authenticated signature-chain model.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC hybrid functionalities.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Signature chains and ideal-PKI validity -/

/-- A broadcast payload paired with the ordered list of signers forming a signature chain
(`sender` at `head?`, cosigners appended at the tail). Kept standalone from
`Cslib.Distributed.Byzantine.SignedChain` to avoid importing `Computability/Distributed/Byzantine`
into `UC/Functionality/`. -/
structure SyncSigChain (n : ℕ) (M : Type) : Type where
  /-- The broadcast message payload. -/
  msg : M
  /-- Ordered list of signers, starting with the sender. -/
  signers : List (Fin n)
  deriving DecidableEq, Repr

/-- Ideal-PKI validity of chain `ch` at 0-indexed round `r` (chain length `r + 1`) for `sender`,
static corruption set `C`, and honest signature ledger `signed`. -/
def SyncSigChain.isValid {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (C : Finset (Fin n)) (signed : Fin n → Finset M)
    (r : ℕ) (ch : SyncSigChain n M) : Bool :=
  decide (ch.signers.head? = some sender) &&
    decide ch.signers.Nodup &&
    decide (ch.signers.length = r + 1) &&
    ch.signers.all fun p => decide (p ∈ C) || decide (ch.msg ∈ signed p)

/-! ### Interface, state, and transitions of `fsyncSig` -/

/-- Party inputs to `fsyncSig`: read the current round index and previous round's delivered inbox
(`readInbox`), or sign and broadcast a round-`r` chain batch (`sendRound r chains`). -/
inductive SyncSigIn (n : ℕ) (M : Type) : Type
  | readInbox
  | sendRound (r : ℕ) (chains : Finset (SyncSigChain n M))
  deriving DecidableEq

/-- Party outputs of `fsyncSig`. Delivered inboxes are unordered `Finset`s so recipients cannot
distinguish honest outbox chains from adversary-injected chains via list ordering or multiplicity.
-/
inductive SyncSigOut (n : ℕ) (M : Type) : Type
  | inbox (currentRound : ℕ) (chains : Finset (SyncSigChain n M))
  | ack
  deriving DecidableEq

/-- Backdoor queries of `fsyncSig`: inspect party `i`'s round status and outbox (`inspectParty i`),
inject a valid chain to `recipient` in the current round (`inject recipient ch`), or advance the
synchronous round barrier (`advanceRound`). -/
inductive SyncSigBackQ (n : ℕ) (M : Type) : Type
  | inspectParty (i : Fin n)
  | inject (recipient : Fin n) (ch : SyncSigChain n M)
  | advanceRound
  deriving DecidableEq, Repr

/-- Backdoor replies of `fsyncSig`. -/
inductive SyncSigBackR (n : ℕ) (M : Type) : Type
  | partyView (currentRound : ℕ) (ready : Bool) (outbox : Finset (SyncSigChain n M))
  | injected (accepted : Bool)
  | advanced (ok : Bool)
  deriving DecidableEq

/-- Private state of `fsyncSig n sender rounds M`. -/
structure SyncSigState (n : ℕ) (M : Type) : Type where
  /-- Static corruption set, fixed at initialization. -/
  corrupt : Finset (Fin n)
  /-- Number of completed communication rounds (`0 .. rounds`). -/
  currentRound : ℕ := 0
  /-- Authentic messages signed so far by each honest party. -/
  signed : Fin n → Finset M := fun _ => ∅
  /-- Whether each honest party has submitted its `currentRound` batch. -/
  ready : Fin n → Bool := fun _ => false
  /-- Valid chains broadcast by each honest party during `currentRound`. -/
  outbox : Fin n → Finset (SyncSigChain n M) := fun _ => ∅
  /-- Valid chains injected by the rushing adversary to each recipient during `currentRound`. -/
  injected : Fin n → Finset (SyncSigChain n M) := fun _ => ∅
  /-- Unordered delivered inbox for each completed round `r < currentRound` and recipient `j`. -/
  delivered : ℕ → Fin n → Finset (SyncSigChain n M) := fun _ _ => ∅

/-- Union of all honest parties' current-round outboxes, delivered to every recipient when
`advanceRound` fires. -/
def honestOutboxChains {n : ℕ} {M : Type} [DecidableEq M] (C : Finset (Fin n))
    (outbox : Fin n → Finset (SyncSigChain n M)) : Finset (SyncSigChain n M) :=
  (Finset.univ.filter fun p => p ∉ C).biUnion outbox

/-- Honest sender/receipt provenance check for `SyncSigIn.sendRound`: at round `0`, only
`sender` may initiate a singleton chain `[sender]`; at round `r > 0`, party `i` may only extend
a chain delivered to `i` in round `r - 1` by appending itself as a fresh last signer. Independent
of `s.corrupt`. -/
def SyncSigState.canSendChain {n : ℕ} {M : Type} [DecidableEq M]
    (sender i : Fin n) (s : SyncSigState n M) (ch : SyncSigChain n M) : Bool :=
  if s.currentRound = 0 then
    decide (i = sender ∧ ch.signers = [sender])
  else
    decide (ch.signers.getLast? = some i ∧ i ∉ ch.signers.dropLast ∧
      { msg := ch.msg, signers := ch.signers.dropLast } ∈ s.delivered (s.currentRound - 1) i)

/-- Pure party-port transition of `fsyncSig n sender rounds M`. `sendRound` acts only for honest
parties `i ∉ s.corrupt` (corrupted parties speak through `SyncSigBackQ.inject`), filtering chains
by `SyncSigState.canSendChain` and recording only accepted chains in `s.signed i`. -/
def SyncSigState.onInput {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (i : Fin n) (x : SyncSigIn n M) (s : SyncSigState n M) :
    Option (SyncSigOut n M) × SyncSigState n M :=
  match x with
  | .readInbox =>
    let prev := if s.currentRound = 0 then ∅ else s.delivered (s.currentRound - 1) i
    (some (.inbox s.currentRound prev), s)
  | .sendRound r chains =>
    if i ∉ s.corrupt ∧ r = s.currentRound ∧ s.currentRound < rounds ∧ s.ready i = false then
      let validChains := chains.filter fun ch => s.canSendChain sender i ch = true
      let signed' := Function.update s.signed i (validChains.image SyncSigChain.msg ∪ s.signed i)
      (some .ack,
        { s with
          signed := signed'
          ready := Function.update s.ready i true
          outbox := Function.update s.outbox i validChains })
    else (some .ack, s)

/-- Pure backdoor transition of `fsyncSig n sender rounds M`. `advanceRound` delivers the unordered
`Finset` union `honestOutboxChains s.corrupt s.outbox ∪ s.injected j` so inbox observations do not
leak `s.corrupt` through message ordering or duplicate multiplicity. -/
def SyncSigState.onBackdoor {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (q : SyncSigBackQ n M) (s : SyncSigState n M) :
    SyncSigBackR n M × SyncSigState n M :=
  match q with
  | .inspectParty i => (.partyView s.currentRound (s.ready i) (s.outbox i), s)
  | .inject recipient ch =>
    if s.corrupt.Nonempty ∧ s.currentRound < rounds ∧
        ch.isValid sender s.corrupt s.signed s.currentRound = true then
      (.injected true,
        { s with
          injected := Function.update s.injected recipient (insert ch (s.injected recipient)) })
    else (.injected false, s)
  | .advanceRound =>
    if s.currentRound < rounds ∧ ∀ i : Fin n, i ∉ s.corrupt → s.ready i = true then
      let honestMsgs := honestOutboxChains s.corrupt s.outbox
      (.advanced true,
        { s with
          currentRound := s.currentRound + 1
          ready := fun _ => false
          outbox := fun _ => ∅
          injected := fun _ => ∅
          delivered := Function.update s.delivered s.currentRound
            (fun j => honestMsgs ∪ s.injected j) })
    else (.advanced false, s)

/-- Pure routed-network transition of `corruptRouter C (fsyncSig n sender rounds M).toProtocol`,
built from `UC.routedPure`. -/
def SyncSigState.stepRouted {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n))
    (q : RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M)) (s : SyncSigState n M) :
    RoutedNetR (SyncSigOut n M) (SyncSigBackR n M) × SyncSigState n M :=
  routedPure C (SyncSigState.onInput sender rounds) (SyncSigState.onBackdoor sender rounds) q s

/-- The `n`-party synchronous multi-signer PKI hybrid functionality `fsyncSig n sender rounds M`. -/
def fsyncSig (n : ℕ) (sender : Fin n) (rounds : ℕ) (M : Type) [DecidableEq M] :
    IdealFunctionality n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) where
  State := SyncSigState n M
  init _ C := pure { corrupt := C }
  onInput i x s := pure (s.onInput sender rounds i x)
  onBackdoor q s := pure (s.onBackdoor sender rounds q)

end Cslib.Crypto.Protocols.UC

end

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Chain validity and outbox lemmas -/

/-- Propositional characterization of `SyncSigChain.isValid`. -/
theorem SyncSigChain.isValid_iff {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {C : Finset (Fin n)} {signed : Fin n → Finset M} {r : ℕ}
    {ch : SyncSigChain n M} :
    ch.isValid sender C signed r = true ↔
      ch.signers.head? = some sender ∧
        ch.signers.Nodup ∧
        ch.signers.length = r + 1 ∧
        ∀ p ∈ ch.signers, p ∈ C ∨ ch.msg ∈ signed p := by
  simp only [SyncSigChain.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, and_assoc]

/-- Chain validity is monotone as authentic signatures accumulate. -/
theorem SyncSigChain.isValid_mono {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {C : Finset (Fin n)} {signed₁ signed₂ : Fin n → Finset M} {r : ℕ}
    {ch : SyncSigChain n M} (hsub : ∀ p m, m ∈ signed₁ p → m ∈ signed₂ p)
    (hv : ch.isValid sender C signed₁ r = true) :
    ch.isValid sender C signed₂ r = true := by
  rw [SyncSigChain.isValid_iff] at hv ⊢
  exact ⟨hv.1, hv.2.1, hv.2.2.1, fun p hp => (hv.2.2.2 p hp).imp_right (hsub p ch.msg)⟩

/-- A singleton sender chain `{ msg := m, signers := [sender] }` is valid at round `0` whenever
`sender` is corrupted or has signed `m`. -/
theorem SyncSigChain.isValid_singleton {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {C : Finset (Fin n)} {signed : Fin n → Finset M} {m : M}
    (hs : sender ∈ C ∨ m ∈ signed sender) :
    (SyncSigChain.mk m [sender]).isValid sender C signed 0 = true := by
  rw [SyncSigChain.isValid_iff]
  exact ⟨rfl, List.nodup_singleton sender, rfl, fun p hp => List.mem_singleton.mp hp ▸ hs⟩

/-- Appending a fresh signer `i ∉ ch.signers` who has signed `ch.msg` (or is corrupted) extends a
valid round-`r` chain to a valid round-`(r + 1)` chain. -/
theorem SyncSigChain.isValid_append {n : ℕ} {M : Type} [DecidableEq M]
    {sender i : Fin n} {C : Finset (Fin n)} {signed : Fin n → Finset M} {r : ℕ}
    {ch : SyncSigChain n M} (hv : ch.isValid sender C signed r = true) (hnot : i ∉ ch.signers)
    (hi : i ∈ C ∨ ch.msg ∈ signed i) :
    (SyncSigChain.mk ch.msg (ch.signers ++ [i])).isValid sender C signed (r + 1) = true := by
  rw [SyncSigChain.isValid_iff] at hv ⊢
  obtain ⟨hhead, hnodup, hlen, hall⟩ := hv
  have hne : ch.signers ≠ [] := fun h => by rw [h] at hlen; cases hlen
  refine ⟨(List.head?_append_of_ne_nil ch.signers hne).trans hhead, ?_, ?_, fun p hp => ?_⟩
  · exact List.nodup_append.mpr ⟨hnodup, List.nodup_singleton i, fun a ha b hb heq =>
      hnot (List.mem_singleton.mp hb ▸ heq ▸ ha)⟩
  · simp only [List.length_append, List.length_singleton, hlen]
  · exact (List.mem_append.mp hp).elim (hall p) (fun hm => List.mem_singleton.mp hm ▸ hi)

/-- **Pigeonhole lemma for length-`(t + 1)` chains:** if `C.card ≤ t` and `ch` is a valid round-`t`
chain (length `t + 1` with `Nodup`), then `ch.signers` contains an honest party `p ∉ C` who
authentically signed `ch.msg`. -/
theorem SyncSigChain.exists_honest_signer_of_card_le {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {C : Finset (Fin n)} {signed : Fin n → Finset M} {t : ℕ}
    {ch : SyncSigChain n M} (hv : ch.isValid sender C signed t = true) (hC : C.card ≤ t) :
    ∃ p ∈ ch.signers, p ∉ C ∧ ch.msg ∈ signed p := by
  rw [SyncSigChain.isValid_iff] at hv
  obtain ⟨_, hnodup, hlen, hall⟩ := hv
  have hcard : ch.signers.toFinset.card = t + 1 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hnsub : ¬ ch.signers.toFinset ⊆ C := fun hsub => by
    have hle := Finset.card_le_card hsub; omega
  obtain ⟨p, hp_mem, hp_notC⟩ := Finset.not_subset.mp hnsub
  have hp : p ∈ ch.signers := List.mem_toFinset.mp hp_mem
  exact ⟨p, hp, hp_notC, (hall p hp).resolve_left hp_notC⟩

/-- Any valid chain with an honest sender requires `sender` to have authentically signed
`ch.msg`. -/
theorem SyncSigChain.sender_signed_of_isValid {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {C : Finset (Fin n)} {signed : Fin n → Finset M} {r : ℕ}
    {ch : SyncSigChain n M} (hv : ch.isValid sender C signed r = true) (hs : sender ∉ C) :
    ch.msg ∈ signed sender := by
  rw [SyncSigChain.isValid_iff] at hv
  exact (hv.2.2.2 sender (List.mem_of_head? hv.1)).resolve_left hs

/-- Propositional characterization of `SyncSigState.canSendChain`. -/
theorem SyncSigState.canSendChain_iff {n : ℕ} {M : Type} [DecidableEq M]
    {sender i : Fin n} {s : SyncSigState n M} {ch : SyncSigChain n M} :
    s.canSendChain sender i ch = true ↔
      (s.currentRound = 0 ∧ i = sender ∧ ch.signers = [sender]) ∨
    (s.currentRound ≠ 0 ∧ ch.signers.getLast? = some i ∧ i ∉ ch.signers.dropLast ∧
      { msg := ch.msg, signers := ch.signers.dropLast } ∈
        s.delivered (s.currentRound - 1) i) := by
  dsimp only [SyncSigState.canSendChain]
  split_ifs with hr0 <;> simp [hr0]

/-- Any chain passing honest sender/receipt provenance (`canSendChain`) in a state whose
previous-round delivered chains are valid is `SyncSigChain.isValid` once `i` records `ch.msg`. -/
theorem SyncSigState.isValid_of_canSendChain {n : ℕ} {M : Type} [DecidableEq M]
    {sender i : Fin n} {s : SyncSigState n M} {signed' : Fin n → Finset M} {ch : SyncSigChain n M}
    (hcan : s.canSendChain sender i ch = true)
    (hsub : ∀ p m, m ∈ s.signed p → m ∈ signed' p)
    (hdeliv : s.currentRound ≠ 0 → ∀ ch₀ ∈ s.delivered (s.currentRound - 1) i,
      ch₀.isValid sender s.corrupt s.signed (s.currentRound - 1) = true)
    (hi : ch.msg ∈ signed' i) :
    ch.isValid sender s.corrupt signed' s.currentRound = true := by
  rcases ch with ⟨m, sigs⟩
  rcases SyncSigState.canSendChain_iff.mp hcan with ⟨hr0, rfl, rfl⟩ | ⟨hrpos, hlast, hnot, hmem⟩
  · rw [hr0]
    exact SyncSigChain.isValid_singleton (Or.inr hi)
  · have hne : sigs ≠ [] := fun h => by simp [h] at hlast
    have hsplit : sigs.dropLast ++ [i] = sigs := by
      have hl : sigs.getLast hne = i :=
        Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast)
      rw [← hl, List.dropLast_append_getLast hne]
    have hv := SyncSigChain.isValid_append
      (SyncSigChain.isValid_mono hsub (hdeliv hrpos _ hmem)) hnot (Or.inr hi)
    rwa [hsplit, Nat.sub_add_cancel (Nat.pos_of_ne_zero hrpos)] at hv

/-- Membership characterization for `honestOutboxChains`. -/
theorem mem_honestOutboxChains_iff {n : ℕ} {M : Type} [DecidableEq M] {C : Finset (Fin n)}
    {outbox : Fin n → Finset (SyncSigChain n M)} {ch : SyncSigChain n M} :
    ch ∈ honestOutboxChains C outbox ↔ ∃ p : Fin n, p ∉ C ∧ ch ∈ outbox p := by
  simp [honestOutboxChains]

/-- Unfolding `SyncSigState.stepRouted` on a routed party input. -/
@[simp] theorem SyncSigState.stepRouted_inl {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : SyncSigIn n M)
    (s : SyncSigState n M) :
    s.stepRouted sender rounds C (.inl (i, x)) =
      if i ∈ C then (.inl (s.onInput sender rounds i x).1, (s.onInput sender rounds i x).2)
      else (.inl none, s) := by
  dsimp only [SyncSigState.stepRouted, routedPure, routeNet]
  split_ifs <;> rfl

/-- Unfolding `SyncSigState.stepRouted` on a backdoor query. -/
@[simp] theorem SyncSigState.stepRouted_inr {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (C : Finset (Fin n)) (bq : SyncSigBackQ n M)
    (s : SyncSigState n M) :
    s.stepRouted sender rounds C (.inr bq) =
      (.inr (s.onBackdoor sender rounds bq).1, (s.onBackdoor sender rounds bq).2) := rfl

/-! ### Call budgets -/

private theorem fsyncSig_isBounded (n : ℕ) (sender : Fin n) (rounds : ℕ) (M : Type) [DecidableEq M]
    (κ : ℕ) (C : Finset (Fin n)) :
    ((fsyncSig n sender rounds M).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fsyncSig` has polynomial call budget `0`. -/
theorem fsyncSig_polyBounded (n : ℕ) (sender : Fin n) (rounds : ℕ) (M : Type) [DecidableEq M] :
    (fsyncSig n sender rounds M).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fsyncSig_isBounded n sender rounds M κ C

/-! ### Executable corruption-indistinguishability and integrity witnesses -/

/-- Positive witness (`n = 3` relay trace): `C = {1}`, `C = {2}`, and `C = ∅` produce identical
round-2 inboxes `{⟨42, [0, 1]⟩, ⟨42, [0, 2]⟩}` at honest party `0`, including when the adversary
also injects a duplicate of an honest relay chain. -/
private example :
    let ch0 : SyncSigChain 3 ℕ := { msg := 42, signers := [0] }
    let ch01 : SyncSigChain 3 ℕ := { msg := 42, signers := [0, 1] }
    let ch02 : SyncSigChain 3 ℕ := { msg := 42, signers := [0, 2] }
    let initR1 (C : Finset (Fin 3)) : SyncSigState 3 ℕ :=
      let s0 : SyncSigState 3 ℕ := { corrupt := C }
      let s1 := (s0.onInput 0 3 0 (.sendRound 0 {ch0})).2
      let s2 := (s1.onInput 0 3 1 (.sendRound 0 ∅)).2
      let s3 := (s2.onInput 0 3 2 (.sendRound 0 ∅)).2
      (s3.onBackdoor 0 3 .advanceRound).2
    let r2Empty :=
      let s := initR1 ∅
      let s := (s.onInput 0 3 0 (.sendRound 1 ∅)).2
      let s := (s.onInput 0 3 1 (.sendRound 1 {ch01})).2
      let s := (s.onInput 0 3 2 (.sendRound 1 {ch02})).2
      (s.onBackdoor 0 3 .advanceRound).2
    let r2C1 :=
      let s := initR1 ({1} : Finset (Fin 3))
      let s := (s.onInput 0 3 0 (.sendRound 1 ∅)).2
      let s := (s.onInput 0 3 2 (.sendRound 1 {ch02})).2
      let s := (s.onBackdoor 0 3 (.inject 0 ch01)).2
      (s.onBackdoor 0 3 .advanceRound).2
    let r2C1Dup :=
      let s := initR1 ({1} : Finset (Fin 3))
      let s := (s.onInput 0 3 0 (.sendRound 1 ∅)).2
      let s := (s.onInput 0 3 2 (.sendRound 1 {ch02})).2
      let s := (s.onBackdoor 0 3 (.inject 0 ch01)).2
      let s := (s.onBackdoor 0 3 (.inject 0 ch02)).2
      (s.onBackdoor 0 3 .advanceRound).2
    let r2C2 :=
      let s := initR1 ({2} : Finset (Fin 3))
      let s := (s.onInput 0 3 0 (.sendRound 1 ∅)).2
      let s := (s.onInput 0 3 1 (.sendRound 1 {ch01})).2
      let s := (s.onBackdoor 0 3 (.inject 0 ch02)).2
      (s.onBackdoor 0 3 .advanceRound).2
    (r2Empty.onInput 0 3 0 .readInbox).1 = some (.inbox 2 {ch01, ch02}) ∧
      (r2C1.onInput 0 3 0 .readInbox).1 = (r2Empty.onInput 0 3 0 .readInbox).1 ∧
      (r2C1Dup.onInput 0 3 0 .readInbox).1 = (r2Empty.onInput 0 3 0 .readInbox).1 ∧
      (r2C2.onInput 0 3 0 .readInbox).1 = (r2Empty.onInput 0 3 0 .readInbox).1 := by
  intro ch0 ch01 ch02 initR1 r2Empty r2C1 r2C1Dup r2C2
  have hEmpty : (r2Empty.onInput 0 3 0 .readInbox).1 = some (.inbox 2 {ch01, ch02}) := by decide
  have hC1 : (r2C1.onInput 0 3 0 .readInbox).1 = some (.inbox 2 {ch01, ch02}) := by
    rw [Finset.pair_comm]
    decide
  have hC1Dup : (r2C1Dup.onInput 0 3 0 .readInbox).1 = some (.inbox 2 {ch01, ch02}) := by
    rw [Finset.pair_comm]
    decide
  have hC2 : (r2C2.onInput 0 3 0 .readInbox).1 = some (.inbox 2 {ch01, ch02}) := by decide
  exact ⟨hEmpty, hC1.trans hEmpty.symm, hC1Dup.trans hEmpty.symm, hC2.trans hEmpty.symm⟩

/-- Negative witness (`n = 3, C = {1}`): the adversary cannot drop honest party `2`'s relay chain
from party `0`'s round-2 inbox, and `inject` rejects both an unsigned message `99` from honest
sender `0` and a chain naming honest party `2` before party `2` has signed `42`. -/
private example :
    let ch0 : SyncSigChain 3 ℕ := { msg := 42, signers := [0] }
    let ch02 : SyncSigChain 3 ℕ := { msg := 42, signers := [0, 2] }
    let chForge0 : SyncSigChain 3 ℕ := { msg := 99, signers := [0, 1] }
    let s0 : SyncSigState 3 ℕ := { corrupt := ({1} : Finset (Fin 3)) }
    let s1 := (s0.onInput 0 3 0 (.sendRound 0 {ch0})).2
    let s2 := (s1.onInput 0 3 2 (.sendRound 0 ∅)).2
    let r1 := (s2.onBackdoor 0 3 .advanceRound).2
    let injForge0 := r1.onBackdoor 0 3 (.inject 0 chForge0)
    let injUnsigned2 := r1.onBackdoor 0 3 (.inject 0 ch02)
    let r1After0 := (r1.onInput 0 3 0 (.sendRound 1 ∅)).2
    let r1After2 := (r1After0.onInput 0 3 2 (.sendRound 1 {ch02})).2
    let r2NoInj := (r1After2.onBackdoor 0 3 .advanceRound).2
    injForge0.1 = .injected false ∧
      injUnsigned2.1 = .injected false ∧
      (r2NoInj.onInput 0 3 0 .readInbox).1 = some (.inbox 2 {ch02}) := by
  decide

end Cslib.Crypto.Protocols.UC
