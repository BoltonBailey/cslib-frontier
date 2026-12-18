/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal UC Verifiable Oblivious Pseudorandom Function Functionality

This module defines the two-party ideal verifiable oblivious pseudorandom function (VOPRF)
functionality `fvoprf` in `cslib-frontier`'s call-bounded, pull-based, static-corruption UC port
model (`CslibFrontier.Crypto.Protocols.UC.Execution`). Party `0 : Fin 2` is the server (key holder)
and party `1 : Fin 2` is the client (input holder).

This is an original library construction adapting the verifiable `2HashDH` VOPRF idealization of
[JareckiKiayiasKrawczyk2014] (locator not verified), the ticket-counted UC OPRF framework of
[JareckiKiayiasKrawczykXu2016] (locator not verified), and IETF RFC 9497 (2023), mode `0x01`
(locator not verified) to this library's pull-based port model; it is not a literal transcription
of a published box. Key departures from textbook push-based UC boxes:

* *Two fixed parties, one session, one pending slot.* There are no session identifiers, no party
  identities beyond `0 : Fin 2` and `1 : Fin 2`, and at most one pending honest-client request at
  a time.
* *Static corruption only.* Corruption bits (`0 ∈ C`, `1 ∈ C`) are captured at `init κ C`.
* *Write-once public-key commitment (`committedKey`).* When server `0` is honest (`0 ∉ C`), `init`
  draws both public parameters `p ← gen κ` and a committed public key `pk ← keyGen p`. When server
  `0` is corrupted (`0 ∈ C`), `committedKey` starts as `none` and may be set **at most once** via
  backdoor `registerKey pk`; subsequent `registerKey` calls are no-ops. Every honest-client
  delivery (`deliver`, which takes no key/tag argument) requires `committedKey = some pk` and
  evaluates under that single committed key, preventing a corrupted server from equivocating across
  clients or evaluations (`fvoprf_key_commitment_invariant`).
* *Authenticated honest delivery.* When both parties are honest (`C = ∅`), backdoor `deliver` can
  only trigger evaluation under the honest server's table `(none, x)` against a server ticket.
* *Queried backdoor (`status`).* The adversary polls `VOPRFBackQ.status` instead of receiving push
  notifications.
* *Direct server evaluation (`serverEval`) and corrupted offline evaluation (`offlineEval`).*
  Honest server `0` queries `T(none, x)` via `serverEval x`. When `0 ∈ C`, the adversary/simulator
  may query `T(some pk, x)` via `offlineEval pk x` (modeling offline evaluation of `H₂(x, ·)`
  before or after key registration), while every honest-client `deliver` is locked to the unique
  write-once `committedKey`.

```text
┌──────────────────────────────────────────────────────────────────────────────┐
│  Ideal Functionality F_voprf  (Server P₀, Client P₁; gen, keyGen, outBits)   │
├──────────────────────────────────────────────────────────────────────────────┤
│  Init(κ, C):   p ← gen κ; allowed := 0; used := 0; T := ∅                    │
│                if 0 ∉ C: pk ← keyGen p; committedKey := some pk              │
│                else:     committedKey := none                                │
│                                                                              │
│  Server P₀:                                                                  │
│    params         ──▶  committedKey.map (params p)                           │
│    allow          ──▶  allowed := allowed + 1; returns none                  │
│    serverEval x   ──▶  y ← lazy T(none, x); returns some (value y)           │
│                                                                              │
│  Client P₁:                                                                  │
│    params         ──▶  committedKey.map (params p)                           │
│    eval x (1 ∉ C) ──▶  if pending = none: pending := some x; ready := none   │
│    eval x (1 ∈ C) ──▶  if 0 ∉ C ∧ used < allowed:                            │
│                          used := used + 1; y ← T(none, x); some (value y)    │
│    poll           ──▶  ready.map (value ∘ DeliveredEval.value)               │
│                                                                              │
│  Backdoor (Adversary / Simulator):                                           │
│    status            ──▶  (param := p, committedKey, allowed, pending?)      │
│    registerKey pk    ──▶  if 0 ∈ C ∧ committedKey = none:                    │
│                             committedKey := some pk                          │
│    deliver           ──▶  if pending = some x ∧ committedKey = some pk:      │
│                             if 0 ∈ C:                                        │
│                               y ← T(some pk, x); ready := some ⟨x, y⟩        │
│                             else if used < allowed:                          │
│                               used += 1; y ← T(none, x); ready := some ⟨x,y⟩ │
│    offlineEval pk x  ──▶  if 0 ∈ C: some T(some pk, x)  else: none           │
└──────────────────────────────────────────────────────────────────────────────┘
```

## Scope

This module provides the ideal VOPRF functionality `fvoprf`, its constant-polynomial call budgets
(`fvoprf_isBounded`, `fvoprf_polyBounded`, counting oracle/coin calls only and not local
Turing-machine runtime), repeated-lookup consistency (`evalTable_repeat`), and execution-level
ticket, honest-table, and write-once key-commitment invariants (`fvoprf_ticket_conservation`,
`fvoprf_honestTable_invariant`, `fvoprf_key_commitment_invariant`, `fvoprf_ready_agrees_with_eval`).

Realization of `fvoprf` by the verifiable `2HashDH` + Fiat–Shamir Chaum–Pedersen DLEQ protocol
`voprfReal` in the call-bounded, static-corruption, programmable-RO UC model lives in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVOPRF/` (part of `#17987`). Honest-server
computational DH reductions and strict-PPT word-level UC realization (`UC.Computational.EmulatesOn`)
are tracked in `#17987` (Milestones 2 and 5) and `#5293`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFInput`, `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFOutput`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFStatus`, `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFBackQ`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFBackR`, `Cslib.Crypto.Protocols.UC.VOPRF.DeliveredEval`,
  `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFState`.
* `Cslib.Crypto.Protocols.UC.VOPRF.evalTable`, `Cslib.Crypto.Protocols.UC.VOPRF.fvoprfOnInput`,
  `Cslib.Crypto.Protocols.UC.VOPRF.fvoprfOnBackdoor`, `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf`.
* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFState.TicketInv`: `s.used ≤ s.allowed`.
* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFState.HonestTableInv`: when `s.serverCorrupt = false`,
  every table entry lies in the honest namespace `(none, _)`.
* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFState.KeyCommitmentInv`: honest server commits a key from
  initialization, and every delivered honest-client output agrees with the unique committed key's
  PRF table.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_isBounded`,
  `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_polyBounded`: call budgets.
* `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_init_inv`: every initial state satisfies `TicketInv`,
  `HonestTableInv`, and `KeyCommitmentInv`.
* `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_ticket_conservation`: `used ≤ allowed` across every
  reachable execution state.
* `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_honestTable_invariant`: execution preserves
  `serverCorrupt`, and no adversarial key `(some _, _)` enters `table` when `0 ∉ C`.
* `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_key_commitment_invariant`: execution preserves
  `KeyCommitmentInv`, keeps any committed key write-once immutable, and preserves all previously
  recorded table lookups.
* `Cslib.Crypto.Protocols.UC.VOPRF.fvoprf_ready_agrees_with_eval`: any delivered honest-client
  output agrees deterministically with `serverEval` (`0 ∉ C`) or `offlineEval pk` (`0 ∈ C`) under
  the unique committed key `pk`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC ideal functionalities.
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified):
  verifiable `2HashDH` VOPRF background.
* [S. Jarecki, A. Kiayias, H. Krawczyk, J. Xu, *Highly-Efficient and Composable Password-Protected
  Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)*][JareckiKiayiasKrawczykXu2016]
  (locator not verified): ticketed UC OPRF framework.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3 (pp. 454–456): OPRF background.
* IETF RFC 9497 (2023), mode `0x01` (VOPRF; locator not verified): protocol background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Polynomial Probability
open Cslib.Crypto.Protocols.UC

/-- Party inputs to `fvoprf`: server `0` uses `params`/`serverEval`/`allow`; client `1` uses
`params`/`eval`/`poll`. -/
inductive VOPRFInput : Type
  /-- Read the sampled public parameters and committed public key (once registered). -/
  | params
  /-- Server `0` directly evaluates the honest PRF table on `x`. -/
  | serverEval (x : List Bool)
  /-- Server `0` authorizes one oblivious evaluation (`allowed := allowed + 1`). -/
  | allow
  /-- Client `1` submits an oblivious evaluation request for `x`. -/
  | eval (x : List Bool)
  /-- Client `1` polls for the last delivered evaluation output. -/
  | poll
  deriving DecidableEq, Repr

/-- Party outputs of `fvoprf`. -/
inductive VOPRFOutput (Param Key : Type) : Type
  /-- Public parameters and committed server public key. -/
  | params (p : Param) (pk : Key)
  /-- PRF evaluation output digest. -/
  | value (y : ℕ)
  deriving DecidableEq, Repr

/-- Backdoor-visible status of `fvoprf`; `pending` exposes only presence, never the client input. -/
structure VOPRFStatus (Param Key : Type) : Type where
  /-- Public parameters sampled at initialization. -/
  param : Param
  /-- Committed server public key (`some pk` from init when `0 ∉ C`; write-once when `0 ∈ C`). -/
  committedKey : Option Key
  /-- Total number of oblivious evaluations authorized by the server. -/
  allowed : ℕ
  /-- Whether an honest client has an undelivered `eval` request. -/
  pending : Bool
  deriving DecidableEq, Repr

/-- Backdoor queries of `fvoprf`. Unlike `foprf`, `deliver` takes no key/tag argument and always
evaluates under the single write-once `committedKey`. -/
inductive VOPRFBackQ (Key : Type) : Type
  /-- Read `VOPRFStatus`. -/
  | status
  /-- Corrupted server registers its single committed public key `pk` (write-once; no-op when
  `0 ∉ C` or a key is already committed). -/
  | registerKey (pk : Key)
  /-- Deliver a pending honest-client request under the committed key (requires
  `committedKey = some pk`; also requires `used < allowed` when `0 ∉ C`). -/
  | deliver
  /-- Corrupted-server offline evaluation of `T(some pk, x)` (always `none` when `0 ∉ C`). -/
  | offlineEval (pk : Key) (x : List Bool)
  deriving DecidableEq, Repr

/-- Backdoor replies of `fvoprf`. -/
inductive VOPRFBackR (Param Key : Type) : Type
  /-- Current status summary. -/
  | status (st : VOPRFStatus Param Key)
  /-- Result of an `offlineEval` query (`none` when the server is honest). -/
  | evalResult (val : Option ℕ)
  deriving DecidableEq, Repr

/-- Delivered honest-client evaluation pairing the evaluated input with its digest (only `value`
is exposed via `poll`, while `input` witnesses consistency with the committed-key PRF table). -/
structure DeliveredEval : Type where
  /-- Client input `x` that was evaluated. -/
  input : List Bool
  /-- Delivered PRF output digest `y`. -/
  value : ℕ
  deriving DecidableEq, Repr

/-- Private state of `fvoprf`. Keys `(none, x)` belong to the honest server's PRF table; keys
`(some pk, x)` belong to corrupted-server key namespaces. All honest-client deliveries require
`committedKey = some pk` and evaluate exclusively under that unique committed key. -/
structure VOPRFState (Param Key : Type) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Public parameters sampled at initialization. -/
  param : Param
  /-- Single write-once committed server public key. -/
  committedKey : Option Key := none
  /-- Whether server `0` is statically corrupted (`0 ∈ C`). -/
  serverCorrupt : Bool
  /-- Whether client `1` is statically corrupted (`1 ∈ C`). -/
  clientCorrupt : Bool
  /-- Total evaluations authorized by server `0`. -/
  allowed : ℕ := 0
  /-- Honest-server tickets consumed by client evaluations. -/
  used : ℕ := 0
  /-- Pending honest-client input awaiting backdoor delivery. -/
  pending : Option (List Bool) := none
  /-- Most recently delivered evaluation ready for `poll`. -/
  ready : Option DeliveredEval := none
  /-- Lazy random-function cache indexed by `(key?, input)`. -/
  table : List ((Option Key × List Bool) × ℕ) := []
  deriving DecidableEq, Repr

/-- Backdoor-visible status summary of `VOPRFState`. -/
@[expose] def VOPRFState.toStatus {Param Key : Type} (s : VOPRFState Param Key) :
    VOPRFStatus Param Key :=
  { param := s.param, committedKey := s.committedKey, allowed := s.allowed,
    pending := s.pending.isSome }

/-- Ticket conservation invariant: `s.used ≤ s.allowed`. -/
@[expose] def VOPRFState.TicketInv {Param Key : Type} (s : VOPRFState Param Key) : Prop :=
  s.used ≤ s.allowed

/-- Honest-server table-namespace invariant: when `s.serverCorrupt = false`, every entry in
`s.table` lies in the honest server's namespace `(none, _)`. -/
@[expose] def VOPRFState.HonestTableInv {Param Key : Type} (s : VOPRFState Param Key) : Prop :=
  s.serverCorrupt = false → ∀ tag x y, ((tag, x), y) ∈ s.table → tag = none

/-- Key-commitment invariant of `fvoprf`:
1. When `s.serverCorrupt = false`, a public key is committed (`s.committedKey.isSome = true`).
2. Whenever an honest-client evaluation `d` is ready (`s.ready = some d`), a unique public key `pk`
   is committed (`s.committedKey = some pk`) and `s.table.lookup` at `(keyTag, d.input)` equals
   `some d.value` (with `keyTag = some pk` if `s.serverCorrupt`, else `none`), witnessing exact
   agreement with `offlineEval pk d.input` / `serverEval d.input`. -/
@[expose] def VOPRFState.KeyCommitmentInv {Param Key : Type} [DecidableEq Key]
    (s : VOPRFState Param Key) : Prop :=
  (s.serverCorrupt = false → s.committedKey.isSome = true) ∧
  ∀ d : DeliveredEval, s.ready = some d →
    ∃ pk : Key, s.committedKey = some pk ∧
      s.table.lookup (if s.serverCorrupt then some pk else none, d.input) = some d.value

/-- Evaluate the lazy PRF table of `fvoprf` at `(tag, x)` by delegating to `evalRandomOracle` with
`dyadicSample`. -/
@[expose] def evalTable {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (key : Option Key × List Bool) (s : VOPRFState Param Key) :
    ProbComp (ℕ × VOPRFState Param Key) := do
  let (y, ro') ← (evalRandomOracle (fun κ _ => dyadicSample outBits κ) key).run
    { secParam := s.secParam, cache := s.table }
  return (y, { s with table := ro'.cache })

/-- Party-port transition of `fvoprf`. -/
@[expose] def fvoprfOnInput {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (i : Fin 2) (x : VOPRFInput) (s : VOPRFState Param Key) :
    ProbComp (Option (VOPRFOutput Param Key) × VOPRFState Param Key) :=
  if i = 0 then
    match x with
    | .params => pure (s.committedKey.map (.params s.param), s)
    | .allow => pure (none, { s with allowed := s.allowed + 1 })
    | .serverEval inp => do
      let (y, s') ← evalTable outBits (none, inp) s
      return (some (.value y), s')
    | .eval _ | .poll => pure (none, s)
  else
    match x with
    | .params => pure (s.committedKey.map (.params s.param), s)
    | .eval inp =>
      if s.clientCorrupt then
        if !s.serverCorrupt ∧ s.used < s.allowed then do
          let (y, s') ← evalTable outBits (none, inp) { s with used := s.used + 1 }
          return (some (.value y), s')
        else pure (none, s)
      else
        match s.pending with
        | none => pure (none, { s with pending := some inp, ready := none })
        | some _ => pure (none, s)
    | .poll => pure (s.ready.map fun d => .value d.value, s)
    | .serverEval _ | .allow => pure (none, s)

/-- Backdoor transition of `fvoprf`. `registerKey` commits at most one key when `0 ∈ C`, and
`deliver` evaluates only under that committed key. -/
@[expose] def fvoprfOnBackdoor {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (q : VOPRFBackQ Key) (s : VOPRFState Param Key) :
    ProbComp (VOPRFBackR Param Key × VOPRFState Param Key) :=
  match q with
  | .status => pure (.status s.toStatus, s)
  | .registerKey pk =>
    if s.serverCorrupt ∧ s.committedKey.isNone then
      let s' := { s with committedKey := some pk }
      pure (.status s'.toStatus, s')
    else pure (.status s.toStatus, s)
  | .deliver =>
    match s.pending, s.committedKey with
    | some inp, some pk =>
      if s.serverCorrupt then do
        let (y, s') ← evalTable outBits (some pk, inp) { s with pending := none }
        let s₂ := { s' with ready := some { input := inp, value := y } }
        return (.status s₂.toStatus, s₂)
      else if s.used < s.allowed then do
        let (y, s') ← evalTable outBits (none, inp) { s with pending := none, used := s.used + 1 }
        let s₂ := { s' with ready := some { input := inp, value := y } }
        return (.status s₂.toStatus, s₂)
      else pure (.status s.toStatus, s)
    | _, _ => pure (.status s.toStatus, s)
  | .offlineEval pk inp =>
    if s.serverCorrupt then do
      let (y, s') ← evalTable outBits (some pk, inp) s
      return (.evalResult (some y), s')
    else pure (.evalResult none, s)

/-- Ideal two-party verifiable OPRF functionality `fvoprf` with parameter sampler `gen`, honest
public-key sampler `keyGen`, and output bit length `outBits`. -/
@[expose] def fvoprf {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (keyGen : Param → ProbComp Key) (outBits : ℕ → ℕ) :
    IdealFunctionality 2 VOPRFInput (VOPRFOutput Param Key) (VOPRFBackQ Key)
      (VOPRFBackR Param Key) where
  State := VOPRFState Param Key
  init κ C := do
    let p ← gen κ
    if (0 : Fin 2) ∈ C then
      return {
        secParam := κ, param := p, committedKey := none
        serverCorrupt := true, clientCorrupt := decide ((1 : Fin 2) ∈ C)
      }
    else
      let pk ← keyGen p
      return {
        secParam := κ, param := p, committedKey := some pk
        serverCorrupt := false, clientCorrupt := decide ((1 : Fin 2) ∈ C)
      }
  onInput i x s := fvoprfOnInput outBits i x s
  onBackdoor q s := fvoprfOnBackdoor outBits q s

/-! ### Call budgets and table lemmas -/

private theorem evalTable_isQueryBounded {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (key : Option Key × List Bool) (s : VOPRFState Param Key) :
    (evalTable outBits key s).IsQueryBounded 1 :=
  (evalRandomOracle_isQueryBounded (fun κ _ => dyadicSample_isQueryBounded outBits κ)
    key { secParam := s.secParam, cache := s.table }).bind_pure

/-- `fvoprf gen keyGen outBits` has per-activation call bound `max (BGen + BKey) 1` when `gen κ`
uses `≤ BGen` calls and `keyGen p` uses `≤ BKey` calls. -/
theorem fvoprf_isBounded {Param Key : Type} [DecidableEq Key]
    {gen : ℕ → ProbComp Param} {keyGen : Param → ProbComp Key} {outBits : ℕ → ℕ}
    {BGen BKey : ℕ} (κ : ℕ) (C : Finset (Fin 2))
    (hgen : (gen κ).IsQueryBounded BGen) (hkey : ∀ p, (keyGen p).IsQueryBounded BKey) :
    ((fvoprf gen keyGen outBits).toProtocol κ C).IsBounded (max (BGen + BKey) 1) := by
  refine ⟨(hgen.bind (m := BKey) fun p => by
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]; exact .pure _ BKey
      · simp only [h0, ↓reduceIte]; exact (hkey p).bind_pure).mono (le_max_left _ 1),
    fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · refine (Machine.isQueryBounded_sample (program := fvoprfOnInput outBits i x s) ?_).mono
      (le_max_right _ 1)
    by_cases hi : i = 0 <;> simp only [fvoprfOnInput, hi, ↓reduceIte]
    · cases x
      all_goals first | exact (evalTable_isQueryBounded ..).bind_pure | exact .pure _ 1
    · cases x
      all_goals try exact .pure _ 1
      dsimp only; split_ifs
      · exact (evalTable_isQueryBounded ..).bind_pure
      · exact .pure _ 1
      · cases s.pending <;> exact .pure _ 1
  · refine (Machine.isQueryBounded_sample (program := fvoprfOnBackdoor outBits q s) ?_).mono
      (le_max_right _ 1)
    cases q with
    | status => exact .pure _ 1
    | registerKey pk =>
      dsimp only [fvoprfOnBackdoor]; split_ifs <;> exact .pure _ 1
    | deliver =>
      dsimp only [fvoprfOnBackdoor]
      cases s.pending with
      | none => exact .pure _ 1
      | some inp =>
        cases s.committedKey with
        | none => exact .pure _ 1
        | some pk =>
          dsimp only; split_ifs
          all_goals first | exact (evalTable_isQueryBounded ..).bind_pure | exact .pure _ 1
    | offlineEval pk inp =>
      dsimp only [fvoprfOnBackdoor]; split_ifs
      · exact (evalTable_isQueryBounded ..).bind_pure
      · exact .pure _ 1

/-- `fvoprf gen keyGen outBits` has polynomial call budget `pGen + Polynomial.C (BKey + 1)` when
`gen` has budget `pGen` and `keyGen` has constant call bound `BKey`. -/
theorem fvoprf_polyBounded {Param Key : Type} [DecidableEq Key]
    {gen : ℕ → ProbComp Param} {keyGen : Param → ProbComp Key} {outBits : ℕ → ℕ}
    {pGen : Polynomial ℕ} {BKey : ℕ}
    (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ))
    (hkey : ∀ p, (keyGen p).IsQueryBounded BKey) :
    (fvoprf gen keyGen outBits).toProtocol.PolyBounded (pGen + Polynomial.C (BKey + 1)) :=
  fun κ C => by
    rw [Polynomial.eval_add, Polynomial.eval_C]
    exact (fvoprf_isBounded κ C (hgen κ) hkey).mono (by omega)

/-- Two consecutive evaluations of `evalTable` at the same `(tag, x)` return identical digests and
sample at most once, derived from `evalRandomOracle_repeat`. -/
theorem evalTable_repeat {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (key : Option Key × List Bool) (s : VOPRFState Param Key) :
    (do let (y₁, s₁) ← evalTable outBits key s; let (y₂, s₂) ← evalTable outBits key s₁
        return ((y₁, y₂), s₂)).eval =
    (do let (y, s₁) ← evalTable outBits key s; return ((y, y), s₁)).eval := by
  let sample : ℕ → Option Key × List Bool → ProbComp ℕ :=
    fun κ _ => dyadicSample outBits κ
  let ro₀ : RandomOracleState (Option Key × List Bool) ℕ :=
    { secParam := s.secParam, cache := s.table }
  have hstep :
      (do let (y₁, s₁) ← evalTable outBits key s; let (y₂, s₂) ← evalTable outBits key s₁
          return ((y₁, y₂), s₂)).eval =
      ((do let (y₁, ro₁) ← (evalRandomOracle sample key).run ro₀
           let (y₂, ro₂) ← (evalRandomOracle sample key).run ro₁
           return ((y₁, y₂), ro₂)).eval).map
        fun (p, (ro₂ : RandomOracleState (Option Key × List Bool) ℕ)) =>
          (p, { s with table := ro₂.cache }) := by
    uc_norm [evalTable, sample, ro₀]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, ro₁⟩ hmem => ?_
    have hsec := evalRandomOracle_secParam_eq sample key ro₀ hmem
    rcases ro₁ with ⟨sec, cache⟩
    dsimp only at hsec; subst hsec; rfl
  rw [hstep, evalRandomOracle_repeat sample key ro₀]
  uc_norm [evalTable, sample, ro₀]

private theorem evalTable_mem_support_entries {Param Key : Type} [DecidableEq Key]
    (outBits : ℕ → ℕ) (key : Option Key × List Bool) (s : VOPRFState Param Key)
    {y : ℕ} {s' : VOPRFState Param Key}
    (h : (y, s') ∈ (evalTable outBits key s).eval.support) :
    (s.table.lookup key = some y ∧ s' = s) ∨
      (s.table.lookup key = none ∧ s' = { s with table := (key, y) :: s.table }) := by
  simp only [evalTable, evalRandomOracle, StateT.run, bind_assoc, pure_bind] at h
  cases hlk : s.table.lookup key with
  | some v =>
    supp_cases h [memoize_of_some _ _ _ _ hlk, pure_bind]
    exact Or.inl ⟨rfl, rfl⟩
  | none =>
    supp_cases h [memoize_of_none _ _ _ hlk, bind_assoc, pure_bind]
    exact Or.inr ⟨rfl, rfl⟩

/-- Every outcome in `(evalTable outBits key s).eval.support` changes only `s.table`. -/
theorem evalTable_mem_support {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (key : Option Key × List Bool) (s : VOPRFState Param Key)
    {y : ℕ} {s' : VOPRFState Param Key}
    (h : (y, s') ∈ (evalTable outBits key s).eval.support) :
    ∃ table', s' = { s with table := table' } :=
  (evalTable_mem_support_entries outBits key s h).elim
    (fun ⟨_, heq⟩ => ⟨s.table, heq⟩) (fun ⟨_, heq⟩ => ⟨(key, y) :: s.table, heq⟩)

private theorem evalTable_lookup_spec {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (key : Option Key × List Bool) (s : VOPRFState Param Key)
    {y : ℕ} {s' : VOPRFState Param Key}
    (h : (y, s') ∈ (evalTable outBits key s).eval.support) :
    s'.table.lookup key = some y ∧
      ∀ k v, s.table.lookup k = some v → s'.table.lookup k = some v := by
  rcases evalTable_mem_support_entries outBits key s h with ⟨hlk, rfl⟩ | ⟨hlk, rfl⟩
  · exact ⟨hlk, fun _ _ hv => hv⟩
  · refine ⟨by simp, fun k v hv => ?_⟩
    have hne : k ≠ key := fun heq => by rw [heq, hlk] at hv; cases hv
    simp [List.lookup_cons, beq_false_of_ne hne, hv]

/-! ### Execution invariants -/

/-- Every initial state in `((fvoprf gen keyGen outBits).init κ C).eval.support` satisfies
`TicketInv`, `HonestTableInv`, and `KeyCommitmentInv`. -/
theorem fvoprf_init_inv {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (keyGen : Param → ProbComp Key) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {s₀ : VOPRFState Param Key}
    (h : s₀ ∈ ((fvoprf gen keyGen outBits).init κ C).eval.support) :
    s₀.TicketInv ∧ s₀.HonestTableInv ∧ s₀.KeyCommitmentInv := by
  dsimp only [fvoprf] at h
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte] at h
    supp_cases h with ⟨p, -, rfl⟩
    exact ⟨Nat.le_refl 0, fun hf => Bool.noConfusion hf,
      ⟨fun hf => Bool.noConfusion hf, fun _ hd => nomatch hd⟩⟩
  · simp only [h0, ↓reduceIte] at h
    supp_cases h with ⟨p, -, pk, -, rfl⟩
    exact ⟨Nat.le_refl 0, (fun _ _ _ _ hm => by cases hm),
      ⟨fun _ => rfl, fun _ hd => nomatch hd⟩⟩

/-- Any predicate `P` on `VOPRFState Param Key` closed under ticket increments, pending/ready slot
updates, and `evalTable` evaluation is preserved by `fvoprfOnInput`. -/
theorem fvoprfOnInput_inv {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (P : VOPRFState Param Key → Prop)
    (hallow : ∀ s, P s → P { s with allowed := s.allowed + 1 })
    (huse : ∀ s, P s → s.used < s.allowed → P { s with used := s.used + 1 })
    (hpend : ∀ s inp, P s → P { s with pending := some inp, ready := none })
    (htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s')
    (i : Fin 2) (x : VOPRFInput) (s : VOPRFState Param Key) (hs : P s)
    {out : Option (VOPRFOutput Param Key)} {s' : VOPRFState Param Key}
    (h : (out, s') ∈ (fvoprfOnInput outBits i x s).eval.support) : P s' := by
  by_cases hi : i = 0 <;> simp only [fvoprfOnInput, hi, ↓reduceIte] at h
  · cases x <;>
      · supp_cases h
        first | exact hs | exact hallow s hs | exact htab s (none, _) _ _ hs (fun _ => rfl) ‹_›
  · cases x with
    | eval x =>
      supp_cases h [apply_ite ProbComp.eval]
        with ⟨-, ⟨⟨-, hlt⟩, ⟨_, _⟩, hmem, -, rfl⟩ | ⟨-, -, rfl⟩⟩ | ⟨-, hp'⟩
      · exact htab _ (none, _) _ _ (huse s hs hlt) (fun _ => rfl) hmem
      · exact hs
      · cases hp : s.pending <;>
          · supp_cases hp' [hp]
            first | exact hpend s x hs | exact hs
    | _ =>
      supp_cases h
      exact hs

/-- Any predicate `P` on `VOPRFState Param Key` closed under corrupted-server key registration,
honest/corrupted committed-key delivery, and `evalTable` evaluation is preserved by
`fvoprfOnBackdoor`. -/
theorem fvoprfOnBackdoor_inv {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (P : VOPRFState Param Key → Prop)
    (hreg : ∀ s pk, P s → s.serverCorrupt = true → s.committedKey = none →
      P { s with committedKey := some pk })
    (hdelCorrupt : ∀ s inp pk y s', P s → s.serverCorrupt = true → s.committedKey = some pk →
      (y, s') ∈ (evalTable outBits (some pk, inp) { s with pending := none }).eval.support →
      P { s' with ready := some { input := inp, value := y } })
    (hdelHonest : ∀ s inp pk y s', P s → s.serverCorrupt = false → s.committedKey = some pk →
      s.used < s.allowed →
      (y, s') ∈ (evalTable outBits (none, inp)
        { s with pending := none, used := s.used + 1 }).eval.support →
      P { s' with ready := some { input := inp, value := y } })
    (hoff : ∀ s pk inp y s', P s → s.serverCorrupt = true →
      (y, s') ∈ (evalTable outBits (some pk, inp) s).eval.support → P s')
    (q : VOPRFBackQ Key) (s : VOPRFState Param Key) (hs : P s)
    {out : VOPRFBackR Param Key} {s' : VOPRFState Param Key}
    (h : (out, s') ∈ (fvoprfOnBackdoor outBits q s).eval.support) : P s' := by
  cases q with
  | status =>
    supp_cases h [fvoprfOnBackdoor]
    exact hs
  | registerKey pk =>
    dsimp only [fvoprfOnBackdoor] at h
    split_ifs at h with hcond
    · supp_cases h
      exact hreg s pk hs hcond.1 (Option.isNone_iff_eq_none.mp hcond.2)
    · supp_cases h
      exact hs
  | deliver =>
    dsimp only [fvoprfOnBackdoor] at h
    cases hp : s.pending with
    | none =>
      supp_cases h [hp]
      exact hs
    | some inp =>
      cases hpk : s.committedKey with
      | none =>
        supp_cases h [hp, hpk]
        exact hs
      | some pk =>
        cases s
        simp only at hp hpk
        subst hp hpk
        dsimp only at h
        split_ifs at h with hsc hlt
        · supp_cases h with ⟨⟨y, s₁⟩, hmem, -, rfl⟩
          exact hdelCorrupt _ inp pk y s₁ hs hsc rfl hmem
        · supp_cases h with ⟨⟨y, s₁⟩, hmem, -, rfl⟩
          exact hdelHonest _ inp pk y s₁ hs (Bool.eq_false_iff.mpr hsc) rfl hlt hmem
        · supp_cases h
          exact hs
  | offlineEval pk inp =>
    dsimp only [fvoprfOnBackdoor] at h
    split_ifs at h with hsc
    · supp_cases h with ⟨⟨y, _⟩, hmem, -, rfl⟩
      exact hoff s pk inp y s' hs hsc hmem
    · supp_cases h
      exact hs

private theorem fvoprf_runFrom_inv {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (keyGen : Param → ProbComp Key) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (P : VOPRFState Param Key → Prop)
    (hallow : ∀ s, P s → P { s with allowed := s.allowed + 1 })
    (huse : ∀ s, P s → s.used < s.allowed → P { s with used := s.used + 1 })
    (hpend : ∀ s inp, P s → P { s with pending := some inp, ready := none })
    (htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s')
    (hreg : ∀ s pk, P s → s.serverCorrupt = true → s.committedKey = none →
      P { s with committedKey := some pk })
    (hdelCorrupt : ∀ s inp pk y s', P s → s.serverCorrupt = true → s.committedKey = some pk →
      (y, s') ∈ (evalTable outBits (some pk, inp) { s with pending := none }).eval.support →
      P { s' with ready := some { input := inp, value := y } })
    (hdelHonest : ∀ s inp pk y s', P s → s.serverCorrupt = false → s.committedKey = some pk →
      s.used < s.allowed →
      (y, s') ∈ (evalTable outBits (none, inp)
        { s with pending := none, used := s.used + 1 }).eval.support →
      P { s' with ready := some { input := inp, value := y } })
    (hoff : ∀ s pk inp y s', P s → s.serverCorrupt = true →
      (y, s') ∈ (evalTable outBits (some pk, inp) s).eval.support → P s')
    {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
        (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))) α)
    (s₀ : VOPRFState Param Key) (hs₀ : P s₀) (a : α) (s' : VOPRFState Param Key)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((fvoprf gen keyGen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    P s' := by
  have hstep : ∀ q (s₁ : VOPRFState Param Key) (y : _ × VOPRFState Param Key),
      y ∈ (Machine.closeEval
        ((((fvoprf gen keyGen outBits).toProtocol κ C).handle q).run s₁)).support →
      P s₁ → P y.2 := by
    rintro (⟨i, x⟩ | q) s₁ ⟨out, s₂⟩ hy hs₁
    · change (out, s₂) ∈ (Machine.closeEval
        (ProbOracleComp.sample (fvoprfOnInput outBits i x s₁))).support at hy
      rw [Machine.closeEval_sample] at hy
      exact fvoprfOnInput_inv outBits P hallow huse hpend htab i x s₁ hs₁ hy
    · change (out, s₂) ∈ (Machine.closeEval
        (ProbOracleComp.sample (fvoprfOnBackdoor outBits q s₁))).support at hy
      rw [Machine.closeEval_sample] at hy
      exact fvoprfOnBackdoor_inv outBits P hreg hdelCorrupt hdelHonest hoff q s₁ hs₁ hy
  exact corruptRouter_invariant_of_mem_support_runFrom C
    ((fvoprf gen keyGen outBits).toProtocol κ C) (fun s₁ s₂ => P s₁ → P s₂)
    (fun _ h => h) (fun h12 h23 h1 => h23 (h12 h1)) hstep prog s₀ h hs₀

/-- Ticket conservation holds across every reachable state of any execution against `fvoprf`. -/
theorem fvoprf_ticket_conservation {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (keyGen : Param → ProbComp Key) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
        (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))) α)
    (s₀ : VOPRFState Param Key) (hs₀ : s₀.TicketInv) (a : α) (s' : VOPRFState Param Key)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((fvoprf gen keyGen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    s'.TicketInv :=
  fvoprf_runFrom_inv gen keyGen outBits κ C VOPRFState.TicketInv
    (fun _ h => Nat.le_succ_of_le h) (fun _ _ hlt => Nat.succ_le_of_lt hlt) (fun _ _ h => h)
    (fun _ _ _ _ ht _ hm => by rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact ht)
    (fun _ _ h _ _ => h)
    (fun _ _ _ _ _ ht _ _ hm => by
      rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact ht)
    (fun _ _ _ _ _ _ _ _ hlt hm => by
      rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact Nat.succ_le_of_lt hlt)
    (fun _ _ _ _ _ ht _ hm => by
      rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact ht)
    prog s₀ hs₀ a s' h

/-- Honest-server table-namespace isolation holds across every reachable state of any execution
against `fvoprf`: execution preserves `serverCorrupt`, and when `s₀.serverCorrupt = false`, no
entry `(some _, _)` ever enters `table`. -/
theorem fvoprf_honestTable_invariant {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (keyGen : Param → ProbComp Key) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
        (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))) α)
    (s₀ : VOPRFState Param Key) (hs₀ : s₀.HonestTableInv) (a : α) (s' : VOPRFState Param Key)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((fvoprf gen keyGen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    s'.serverCorrupt = s₀.serverCorrupt ∧ s'.HonestTableInv := by
  have htabStep : ∀ (s : VOPRFState Param Key) key y s',
      (s.serverCorrupt = s₀.serverCorrupt ∧ s.HonestTableInv) →
      (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support →
      s'.serverCorrupt = s₀.serverCorrupt ∧ s'.HonestTableInv := fun s key y s' ⟨he, hh⟩ hk hm => by
    rcases evalTable_mem_support_entries outBits key s hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨he, hh⟩
    · refine ⟨he, fun hsf tag x v heMem => ?_⟩
      rcases List.mem_cons.mp heMem with hEq | hmem
      · rcases key with ⟨ktag, kx⟩
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨⟨rfl, rfl⟩, rfl⟩
        exact hk hsf
      · exact hh hsf tag x v hmem
  exact fvoprf_runFrom_inv gen keyGen outBits κ C
    (fun s => s.serverCorrupt = s₀.serverCorrupt ∧ s.HonestTableInv)
    (fun _ h => h) (fun _ h _ => h) (fun _ _ h => h) htabStep
    (fun _ _ h _ _ => h)
    (fun s inp pk y s' hp hsc _ hm =>
      htabStep { s with pending := none } (some pk, inp) y s' hp
        (fun hsf => by simp [hsc] at hsf) hm)
    (fun s inp pk y s' hp _ _ _ hm =>
      htabStep { s with pending := none, used := s.used + 1 } (none, inp) y s' hp
        (fun _ => rfl) hm)
    (fun s pk inp y s' hp hsc hm =>
      htabStep s (some pk, inp) y s' hp (fun hsf => by simp [hsc] at hsf) hm)
    prog s₀ ⟨rfl, hs₀⟩ a s' h

private theorem keyCommit_evalTable_step {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    (s₀ s : VOPRFState Param Key) (key : Option Key × List Bool) (y : ℕ)
    (s' : VOPRFState Param Key)
    (hp : s.KeyCommitmentInv ∧ (∀ pk, s₀.committedKey = some pk → s.committedKey = some pk) ∧
      (∀ k v, s₀.table.lookup k = some v → s.table.lookup k = some v))
    (hm : (y, s') ∈ (evalTable outBits key s).eval.support) :
    s'.KeyCommitmentInv ∧ (∀ pk, s₀.committedKey = some pk → s'.committedKey = some pk) ∧
      (∀ k v, s₀.table.lookup k = some v → s'.table.lookup k = some v) := by
  have ⟨_, hmono⟩ := evalTable_lookup_spec outBits key s hm
  rcases evalTable_mem_support outBits key s hm with ⟨tab', rfl⟩
  refine ⟨⟨hp.1.1, fun d hd => ?_⟩, hp.2.1, fun k v hv => hmono k v (hp.2.2 k v hv)⟩
  obtain ⟨pk, hpk, hlu⟩ := hp.1.2 d hd
  exact ⟨pk, hpk, hmono _ _ hlu⟩

/-- **Key-commitment invariant of `fvoprf`:** across every reachable execution state `s'` starting
from any `s₀` satisfying `KeyCommitmentInv`:
1. `s'.KeyCommitmentInv` holds (every ready honest-client output agrees with the unique committed
   key's PRF table);
2. any committed key is write-once immutable
   (`s₀.committedKey = some pk → s'.committedKey = some pk`);
3. every previously recorded table lookup is preserved across all transitions.

In particular, even when server `0` is corrupted (`0 ∈ C`), once `committedKey = some pk` is set,
it can never change and every honest-client output agrees with `offlineEval pk` — equivocating
across clients under different keys is impossible. -/
theorem fvoprf_key_commitment_invariant {Param Key : Type} [DecidableEq Key]
    (gen : ℕ → ProbComp Param) (keyGen : Param → ProbComp Key) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 VOPRFInput (VOPRFOutput Param Key)
        (RoutedNetQ 2 VOPRFInput (VOPRFBackQ Key))
        (RoutedNetR (VOPRFOutput Param Key) (VOPRFBackR Param Key))) α)
    (s₀ : VOPRFState Param Key) (hs₀ : s₀.KeyCommitmentInv) (a : α) (s' : VOPRFState Param Key)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((fvoprf gen keyGen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    s'.KeyCommitmentInv ∧
      (∀ pk, s₀.committedKey = some pk → s'.committedKey = some pk) ∧
      (∀ k v, s₀.table.lookup k = some v → s'.table.lookup k = some v) := by
  refine fvoprf_runFrom_inv gen keyGen outBits κ C
    (fun s => s.KeyCommitmentInv ∧
      (∀ pk, s₀.committedKey = some pk → s.committedKey = some pk) ∧
      (∀ k v, s₀.table.lookup k = some v → s.table.lookup k = some v))
    (fun _ hp => hp) (fun _ hp _ => hp)
    (fun _ _ hp => ⟨⟨hp.1.1, fun _ h => nomatch h⟩, hp.2.1, hp.2.2⟩)
    (fun s key y s' hp _ hm => keyCommit_evalTable_step outBits s₀ s key y s' hp hm)
    (fun s pk hp hsc hnone => by
      refine ⟨⟨fun _ => rfl, fun d hd => ?_⟩, ?_, hp.2.2⟩
      · obtain ⟨pk', hpk', _⟩ := hp.1.2 d hd
        rw [hnone] at hpk'
        cases hpk'
      · intro pk₀ h0
        have := hp.2.1 pk₀ h0
        rw [hnone] at this
        cases this)
    (fun s inp pk y s' hp hsc hpk hm => by
      have ⟨hlu, hmono⟩ :=
        evalTable_lookup_spec outBits (some pk, inp) { s with pending := none } hm
      rcases evalTable_mem_support outBits (some pk, inp) { s with pending := none } hm with
        ⟨tab', rfl⟩
      refine ⟨⟨hp.1.1, fun d hd => ?_⟩, hp.2.1, fun k v hv => hmono k v (hp.2.2 k v hv)⟩
      cases hd
      exact ⟨pk, hpk, by simpa [hsc] using hlu⟩)
    (fun s inp pk y s' hp hsc hpk _ hm => by
      have ⟨hlu, hmono⟩ := evalTable_lookup_spec outBits (none, inp)
        { s with pending := none, used := s.used + 1 } hm
      rcases evalTable_mem_support outBits (none, inp)
        { s with pending := none, used := s.used + 1 } hm with ⟨tab', rfl⟩
      refine ⟨⟨hp.1.1, fun d hd => ?_⟩, hp.2.1, fun k v hv => hmono k v (hp.2.2 k v hv)⟩
      cases hd
      exact ⟨pk, hpk, by simpa [hsc] using hlu⟩)
    (fun s pk inp y s' hp _ hm => keyCommit_evalTable_step outBits s₀ s (some pk, inp) y s' hp hm)
    prog s₀ ⟨hs₀, fun _ h0 => h0, fun _ _ h0 => h0⟩ a s' h

/-- Direct operational consequence of `KeyCommitmentInv`: whenever `s` has a delivered honest-client
evaluation `d` (`s.ready = some d`) and committed key `pk`, evaluating `d.input` via `serverEval`
(when `0 ∉ C`) or `offlineEval pk` (when `0 ∈ C`) deterministically returns `d.value` without
modifying state. -/
theorem fvoprf_ready_agrees_with_eval {Param Key : Type} [DecidableEq Key] (outBits : ℕ → ℕ)
    {s : VOPRFState Param Key} (hinv : s.KeyCommitmentInv) {d : DeliveredEval}
    (hready : s.ready = some d) :
    ∃ pk : Key, s.committedKey = some pk ∧
      (s.serverCorrupt = false →
        fvoprfOnInput outBits 0 (.serverEval d.input) s = pure (some (.value d.value), s)) ∧
      (s.serverCorrupt = true →
        fvoprfOnBackdoor outBits (.offlineEval pk d.input) s =
          pure (.evalResult (some d.value), s)) := by
  obtain ⟨pk, hpk, hlu⟩ := hinv.2 d hready
  refine ⟨pk, hpk, fun hsf => ?_, fun hst => ?_⟩
  · simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hlu
    simp only [fvoprfOnInput, ↓reduceIte, evalTable, evalRandomOracle, StateT.run]
    rw [memoize_of_some _ _ _ _ hlu]
    simp
  · cases s
    simp only at hst hlu
    subst hst
    simp only [↓reduceIte] at hlu
    simp only [fvoprfOnBackdoor, ↓reduceIte, evalTable, evalRandomOracle, StateT.run]
    rw [memoize_of_some _ _ _ _ hlu]
    simp only [pure_bind]

end Cslib.Crypto.Protocols.UC.VOPRF
