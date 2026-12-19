/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.RandomOracle
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal UC Oblivious Pseudorandom Function Functionality

This module defines the two-party ideal oblivious pseudorandom function (OPRF) functionality
`foprf` in `cslib-frontier`'s pull-based, static-corruption UC port model
(`CslibFrontier.Crypto.Protocols.UC.Execution`). Party `0 : Fin 2` is the server (key holder) and
party `1 : Fin 2` is the client (input holder).

This is an original library construction adapted from the ticket-counted UC OPRF idealization of
[JareckiKiayiasKrawczykXu2016] (locator not verified; building on the `2HashDH` OPRF of
[JareckiKiayiasKrawczyk2014], locator not verified) to this library's pull-based port model,
capturing the informal security requirement of [BonehShoup2023], Section 11.6.3 (p. 454) that a
receiver "cannot learn anything about the value of F(k, ·) at ℓ inputs unless it interacts with the
sender ℓ or more times" (the book states this informal requirement rather than a UC ideal
functionality); it is not a literal transcription of a published box. Key departures from the
published ticketed OPRF functionality:

* *Two fixed parties, one session, one pending slot.* There are no session identifiers, no party
  identities beyond `0 : Fin 2` and `1 : Fin 2`, and at most one pending honest-client request at
  a time.
* *Static corruption only.* Corruption bits (`0 ∈ C`, `1 ∈ C`) are captured at `init κ C`.
* *Authenticated honest delivery.* When both parties are honest (`C = ∅`), backdoor `deliver` can
  only trigger evaluation under the honest server's table `(none, x)` against a server ticket; the
  adversary cannot force an honest client to evaluate under an adversarial tag unless `0 ∈ C`.
* *Queried backdoor (`status`).* The adversary polls `OPRFBackQ.status` instead of receiving push
  notifications.
* *Sampled public parameters (`gen κ`).* `foprf gen outBits` draws `param ← gen κ` at `init` and
  exposes it via `params` and `OPRFStatus.param`.
* *Direct server evaluation (`serverEval`).* Server `0` has a direct port input `serverEval x`
  querying `T(none, x)`.

```text
┌────────────────────────────────────────────────────────────────────────────┐
│  Ideal Functionality F_oprf  (Server P₀, Client P₁; setup gen, outBits)    │
├────────────────────────────────────────────────────────────────────────────┤
│  Init(κ, C):   p ← gen κ; allowed := 0; used := 0; T := ∅                  │
│                                                                            │
│  Server P₀:                                                                │
│    params         ──▶  some (params p)                                     │
│    allow          ──▶  allowed := allowed + 1; returns none                │
│    serverEval x   ──▶  y ← lazy T(none, x); returns some (value y)         │
│                                                                            │
│  Client P₁:                                                                │
│    params         ──▶  some (params p)                                     │
│    eval x (1 ∉ C) ──▶  if pending = none: pending := some x; ready := none │
│    eval x (1 ∈ C) ──▶  if 0 ∉ C ∧ used < allowed:                          │
│                          used := used + 1; y ← T(none, x); some (value y)  │
│    poll           ──▶  ready.map value                                     │
│                                                                            │
│  Backdoor (Adversary / Simulator):                                         │
│    status            ──▶  (param := p, allowed, pending := pending.isSome) │
│    deliver tag       ──▶  if pending = some x:                             │
│                             if 0 ∈ C:                                      │
│                               ready := some T(some (tag.getD []), x)       │
│                             else if used < allowed:                        │
│                               used := used + 1; ready := some T(none, x)   │
│    offlineEval tag x ──▶  if 0 ∈ C: some T(some tag, x)  else: none        │
└────────────────────────────────────────────────────────────────────────────┘
```

## Model-specific mechanics (pull vs. textbook push)

Because `CslibFrontier/Crypto/Protocols/UC/Execution.lean` is pull-driven (`onInput` returns
synchronously without activating the simulator) and static-corruption, `foprf` separates
cryptographic guarantees from pull-model mechanics as follows:

* **Delayed output via `eval` / `deliver` / `poll`:** An honest client (`1 ∉ C`) submits `eval x`
  into a reusable single pending slot (`pending`), the adversary/simulator triggers evaluation via
  backdoor `deliver tag`, and the client reads the delivered digest via `poll` (non-consuming,
  cleared by the next accepted `eval`). `eval` returns `none` both when accepted and when dropped
  while `pending.isSome`, and `poll` returns only the digest without its input, so any hybrid
  protocol calling `foprf` must track slot occupancy itself.
* **Explicit `status` polling:** Instead of pushing notifications to the simulator,
  `OPRFBackQ.status` returns `OPRFStatus` exposing only
  `(param, allowed, pending := s.pending.isSome)` — never the client's input `x`.
* **Explicit server ticket authorization (`allow`) and `serverEval`:** Each `allow` activation
  increments `allowed` without output. Whenever `0 ∉ C`, both honest client delivery and corrupted
  client `.eval x` require `used < allowed` and increment `used`, preserving `used ≤ allowed` across
  every execution (`foprf_ticket_conservation`). Direct `serverEval x` lets honest server `0` query
  the same table `T(none, x)`, making ticket conservation observable by the environment when
  `C = {1}`. When `0 ∈ C`, party `0`'s `allow` and `serverEval` inputs remain callable through
  corrupt-party routing, but are inert with respect to honest-client deliveries (which evaluate
  under `some (tag.getD [])` and ignore tickets whenever `0 ∈ C`).
* **Corrupted-server key namespaces (`tag`) and `offlineEval`:** When `0 ∈ C`, `deliver tag`
  evaluates under key namespace `some (tag.getD [])` (so `deliver none` defaults to tag `[]`)
  without ticket checks, and `offlineEval tag x` exposes `T(some tag, x)` to the simulator. When
  `0 ∉ C`, `offlineEval` returns `none` without modifying `table`, and no entry `(some _, _)` ever
  enters `table` (`foprf_honestTable_invariant`).
* **Parameterized setup (`gen`) and call-budget scope:** `foprf gen outBits` draws `param ← gen κ`
  at initialization and delegates lazy table evaluation to `evalRandomOracle` with `dyadicSample`.
  `foprf_polyBounded` counts oracle/coin calls only, not local Turing-machine runtime.

## Scope

This module provides the ideal functionality `foprf`, its constant-polynomial call budgets,
repeated-lookup consistency (`evalTable_repeat`), and execution-level ticket and table-namespace
invariants. **Realization of `foprf` by the Hashed-DH protocol `oprfReal` (defined in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCOPRF/Protocol.lean`) is not proved here for any
corruption set.** The simulator and UC emulation proofs across all four static corruption sets
`C ⊆ {0, 1}` are tracked as a concrete next step in #8377
(https://github.com/cslib-community/cslib-frontier/issues/8377#issuecomment-7379845332), with
computational reductions and polynomial-time execution tracked in #5293 and #11047. The call budgets
`foprf_isBounded` and `foprf_polyBounded` feed the call-bounded UC execution and composition
interfaces of `CslibFrontier/Crypto/Protocols/UC/Execution.lean` and
`CslibFrontier/Crypto/Protocols/UC/Composition.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.OPRF.OPRFInput`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFOutput`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFStatus`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFBackQ`,
  `Cslib.Crypto.Protocols.UC.OPRF.OPRFBackR`, `Cslib.Crypto.Protocols.UC.OPRF.OPRFState`.
* `Cslib.Crypto.Protocols.UC.OPRF.evalTable`, `Cslib.Crypto.Protocols.UC.OPRF.foprfOnInput`,
  `Cslib.Crypto.Protocols.UC.OPRF.foprfOnBackdoor`, `Cslib.Crypto.Protocols.UC.OPRF.foprf`.
* `Cslib.Crypto.Protocols.UC.OPRF.OPRFState.TicketInv`: `s.used ≤ s.allowed`.
* `Cslib.Crypto.Protocols.UC.OPRF.OPRFState.HonestTableInv`: when `s.serverCorrupt = false`, every
  table entry lies in the honest namespace `(none, _)`.

## Main results

* `Cslib.Crypto.Protocols.UC.OPRF.foprf_isBounded`,
  `Cslib.Crypto.Protocols.UC.OPRF.foprf_polyBounded`: call budgets.
* `Cslib.Crypto.Protocols.UC.OPRF.foprf_ticket_conservation`: `used ≤ allowed` across every
  reachable execution state.
* `Cslib.Crypto.Protocols.UC.OPRF.foprf_honestTable_invariant`: execution preserves
  `serverCorrupt`, and no adversarial tag `(some _, _)` enters `table` across any reachable
  execution state when `0 ∉ C`.

`evalTable_repeat` transports `evalRandomOracleOn_repeat` across `evalTable` as an interface lemma.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC ideal functionalities.
* [S. Jarecki, A. Kiayias, H. Krawczyk, *Round-Optimal Password-Protected Secret Sharing and
  T-PAKE in the Password-Only Model*][JareckiKiayiasKrawczyk2014] (locator not verified): `2HashDH`
  OPRF construction and VOPRF background.
* [S. Jarecki, A. Kiayias, H. Krawczyk, J. Xu, *Highly-Efficient and Composable Password-Protected
  Secret Sharing (Or: How to Protect Your Bitcoin Wallet Online)*][JareckiKiayiasKrawczykXu2016]
  (locator not verified): ticketed UC OPRF idealization.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 11.6.3 (pp. 454–456): OPRF background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.OPRF

open Polynomial Probability
open Cslib.Crypto.Protocols.UC

/-- Party inputs to `foprf`: server `0` uses `params`/`serverEval`/`allow`; client `1` uses
`params`/`eval`/`poll`. -/
inductive OPRFInput : Type
  /-- Read the sampled public parameters. -/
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

/-- Party outputs of `foprf`. -/
inductive OPRFOutput (Param : Type) : Type
  /-- Public parameters sampled at initialization. -/
  | params (p : Param)
  /-- PRF evaluation output digest. -/
  | value (y : ℕ)
  deriving DecidableEq, Repr

/-- Backdoor-visible status of `foprf`; `pending` exposes only presence, never the client input. -/
structure OPRFStatus (Param : Type) : Type where
  /-- Public parameters sampled at initialization. -/
  param : Param
  /-- Total number of oblivious evaluations authorized by the server. -/
  allowed : ℕ
  /-- Whether an honest client has an undelivered `eval` request. -/
  pending : Bool
  deriving DecidableEq, Repr

/-- Backdoor queries of `foprf`. -/
inductive OPRFBackQ : Type
  /-- Read `OPRFStatus`. -/
  | status
  /-- Deliver a pending honest-client request (under `some (tag.getD [])` if `0 ∈ C`, else the
  honest server's table `(none, _)`). -/
  | deliver (tag : Option (List Bool))
  /-- Corrupted-server offline evaluation of `T(some tag, x)` (always `none` when `0 ∉ C`). -/
  | offlineEval (tag : List Bool) (x : List Bool)
  deriving DecidableEq, Repr

/-- Backdoor replies of `foprf`. -/
inductive OPRFBackR (Param : Type) : Type
  /-- Current status summary. -/
  | status (st : OPRFStatus Param)
  /-- Result of an `offlineEval` query (`none` when the server is honest). -/
  | evalResult (val : Option ℕ)
  deriving DecidableEq, Repr

/-- Private state of `foprf`. Keys `(none, x)` belong to the honest server's PRF table; keys
`(some tag, x)` belong to corrupted-server key namespaces. When `serverCorrupt = true`, party `0`'s
port remains callable via corrupt routing, but honest-client deliveries read only `(some _, _)` and
ignore `allowed`/`used`. -/
structure OPRFState (Param : Type) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Public parameters sampled at initialization. -/
  param : Param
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
  /-- Most recently delivered output ready for `poll`. -/
  ready : Option ℕ := none
  /-- Lazy random-function cache indexed by `(keyTag, input)`. -/
  table : List ((Option (List Bool) × List Bool) × ℕ) := []
  deriving DecidableEq, Repr

/-- Backdoor-visible status summary of `OPRFState`. -/
@[expose] def OPRFState.toStatus {Param : Type} (s : OPRFState Param) : OPRFStatus Param :=
  { param := s.param, allowed := s.allowed, pending := s.pending.isSome }

/-- Ticket conservation invariant: `s.used ≤ s.allowed`. -/
@[expose] def OPRFState.TicketInv {Param : Type} (s : OPRFState Param) : Prop :=
  s.used ≤ s.allowed

/-- Honest-server table-namespace invariant: when `s.serverCorrupt = false`, every entry in
`s.table` lies in the honest server's namespace `(none, _)`. -/
@[expose] def OPRFState.HonestTableInv {Param : Type} (s : OPRFState Param) : Prop :=
  s.serverCorrupt = false → ∀ tag x y, ((tag, x), y) ∈ s.table → tag = none

/-- Evaluate the lazy PRF table of `foprf` at `(tag, x)` by delegating to `evalRandomOracleOn`
with `dyadicSample`. `OPRFState` keeps `table` as a flat list field rather than embedding
`RandomOracleState` so state updates touch `table` directly without nested record wrapping. -/
@[expose] def evalTable {Param : Type} (outBits : ℕ → ℕ)
    (key : Option (List Bool) × List Bool) (s : OPRFState Param) :
    ProbComp (ℕ × OPRFState Param) :=
  evalRandomOracleOn (fun κ _ => dyadicSample outBits κ)
    OPRFState.secParam OPRFState.table (fun s c => { s with table := c }) key s

/-- Party-port transition of `foprf`. When `0 ∈ C`, party `0` inputs remain callable through
corrupt-party routing without affecting honest-client deliveries, which use `(some _, _)` and do
not check tickets. -/
@[expose] def foprfOnInput {Param : Type} (outBits : ℕ → ℕ)
    (i : Fin 2) (x : OPRFInput) (s : OPRFState Param) :
    ProbComp (Option (OPRFOutput Param) × OPRFState Param) :=
  if i = 0 then
    match x with
    | .params => pure (some (.params s.param), s)
    | .allow => pure (none, { s with allowed := s.allowed + 1 })
    | .serverEval inp => do
      let (y, s') ← evalTable outBits (none, inp) s
      return (some (.value y), s')
    | .eval _ | .poll => pure (none, s)
  else
    match x with
    | .params => pure (some (.params s.param), s)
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
    | .poll => pure (s.ready.map .value, s)
    | .serverEval _ | .allow => pure (none, s)

/-- Backdoor transition of `foprf`. -/
@[expose] def foprfOnBackdoor {Param : Type} (outBits : ℕ → ℕ)
    (q : OPRFBackQ) (s : OPRFState Param) :
    ProbComp (OPRFBackR Param × OPRFState Param) :=
  match q with
  | .status => pure (.status s.toStatus, s)
  | .deliver tag =>
    match s.pending with
    | none => pure (.status s.toStatus, s)
    | some inp =>
      if s.serverCorrupt then do
        let (y, s') ← evalTable outBits (some (tag.getD []), inp) { s with pending := none }
        let s₂ := { s' with ready := some y }
        return (.status s₂.toStatus, s₂)
      else if s.used < s.allowed then do
        let (y, s') ← evalTable outBits (none, inp) { s with pending := none, used := s.used + 1 }
        let s₂ := { s' with ready := some y }
        return (.status s₂.toStatus, s₂)
      else pure (.status s.toStatus, s)
  | .offlineEval tag inp =>
    if s.serverCorrupt then do
      let (y, s') ← evalTable outBits (some tag, inp) s
      return (.evalResult (some y), s')
    else pure (.evalResult none, s)

/-- Ideal two-party OPRF functionality `foprf` with sampled setup `gen` and output length
`outBits`. -/
@[expose] def foprf {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ) :
    IdealFunctionality 2 OPRFInput (OPRFOutput Param) OPRFBackQ (OPRFBackR Param) where
  State := OPRFState Param
  init κ C := do
    let p ← gen κ
    return {
      secParam := κ, param := p
      serverCorrupt := decide ((0 : Fin 2) ∈ C), clientCorrupt := decide ((1 : Fin 2) ∈ C)
    }
  onInput i x s := foprfOnInput outBits i x s
  onBackdoor q s := foprfOnBackdoor outBits q s

/-! ### Call budgets and invariants -/

/-- `foprf gen outBits` has per-activation call bound `max B 1` when `gen κ` uses `≤ B` calls. -/
theorem foprf_isBounded {Param : Type} {gen : ℕ → ProbComp Param} {outBits : ℕ → ℕ} {B : ℕ}
    (κ : ℕ) (C : Finset (Fin 2)) (hgen : (gen κ).IsQueryBounded B) :
    ((foprf gen outBits).toProtocol κ C).IsBounded (max B 1) := by
  have htab : ∀ k (s : OPRFState Param), (evalTable outBits k s).IsQueryBounded 1 := fun k s =>
    evalRandomOracleOn_isQueryBounded _ _ _ _ k s (dyadicSample_isQueryBounded outBits s.secParam)
  refine ⟨hgen.bind_pure.mono (le_max_left B 1), fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · refine (Machine.isQueryBounded_sample (program := foprfOnInput outBits i x s) ?_).mono
      (le_max_right B 1)
    by_cases hi : i = 0 <;> simp only [foprfOnInput, hi, ↓reduceIte]
    · cases x
      all_goals
        first | exact (htab ..).bind_pure | exact .pure _ 1
    · cases x
      all_goals try exact .pure _ 1
      dsimp only; split_ifs
      · exact (htab ..).bind_pure
      · exact .pure _ 1
      · cases s.pending <;> exact .pure _ 1
  · refine (Machine.isQueryBounded_sample (program := foprfOnBackdoor outBits q s) ?_).mono
      (le_max_right B 1)
    cases q with
    | status => exact .pure _ 1
    | deliver tag =>
      dsimp only [foprfOnBackdoor]
      cases s.pending with
      | none => exact .pure _ 1
      | some inp =>
        dsimp only; split_ifs
        all_goals
          first | exact (htab ..).bind_pure | exact .pure _ 1
    | offlineEval tag inp =>
      dsimp only [foprfOnBackdoor]; split_ifs
      · exact (htab ..).bind_pure
      · exact .pure _ 1

/-- `foprf gen outBits` has polynomial call budget `pGen + 1` when `gen` has budget `pGen`. -/
theorem foprf_polyBounded {Param : Type} {gen : ℕ → ProbComp Param} {outBits : ℕ → ℕ}
    {pGen : Polynomial ℕ} (hgen : ∀ κ, (gen κ).IsQueryBounded (pGen.eval κ)) :
    (foprf gen outBits).toProtocol.PolyBounded (pGen + 1) := fun κ C => by
  rw [Polynomial.eval_add, Polynomial.eval_one]
  exact (foprf_isBounded κ C (hgen κ)).mono (by omega)

/-- Two consecutive evaluations of `evalTable` at the same `(tag, x)` return identical digests and
sample at most once, derived from `evalRandomOracleOn_repeat`. -/
theorem evalTable_repeat {Param : Type} (outBits : ℕ → ℕ)
    (key : Option (List Bool) × List Bool) (s : OPRFState Param) :
    (do let (y₁, s₁) ← evalTable outBits key s; let (y₂, s₂) ← evalTable outBits key s₁
        return ((y₁, y₂), s₂)).eval =
    (do let (y, s₁) ← evalTable outBits key s; return ((y, y), s₁)).eval :=
  congrArg ProbComp.eval <|
    evalRandomOracleOn_repeat _ _ _ _ key s (fun _ => rfl) (fun _ => rfl)

/-- Every outcome in `(evalTable outBits key s).eval.support` changes only `s.table`. -/
theorem evalTable_mem_support {Param : Type} (outBits : ℕ → ℕ)
    (key : Option (List Bool) × List Bool) (s : OPRFState Param) {y : ℕ} {s' : OPRFState Param}
    (h : (y, s') ∈ (evalTable outBits key s).eval.support) :
    ∃ table', s' = { s with table := table' } :=
  (evalRandomOracleOn_mem_support _ _ _ _ key s rfl h).elim
    (fun ⟨_, heq⟩ => ⟨s.table, heq⟩) (fun ⟨_, heq⟩ => ⟨(key, y) :: s.table, heq⟩)

/-- Any predicate `P` on `OPRFState Param` closed under ticket increments, slot updates, and
`evalTable` evaluation is preserved by `foprfOnInput`. -/
theorem foprfOnInput_inv {Param : Type} (outBits : ℕ → ℕ) (P : OPRFState Param → Prop)
    (hallow : ∀ s, P s → P { s with allowed := s.allowed + 1 })
    (huse : ∀ s, P s → s.used < s.allowed → P { s with used := s.used + 1 })
    (hslot : ∀ s p r, P s → P { s with pending := p, ready := r })
    (htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s')
    (i : Fin 2) (x : OPRFInput) (s : OPRFState Param) (hs : P s)
    {out : Option (OPRFOutput Param)} {s' : OPRFState Param}
    (h : (out, s') ∈ (foprfOnInput outBits i x s).eval.support) : P s' := by
  by_cases hi : i = 0 <;> simp only [foprfOnInput, hi, ↓reduceIte] at h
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
            first | exact hslot s _ none hs | exact hs
    | _ =>
      supp_cases h
      exact hs

/-- Any predicate `P` on `OPRFState Param` closed under ticket consumption, slot updates, and
`evalTable` evaluation is preserved by `foprfOnBackdoor`. -/
theorem foprfOnBackdoor_inv {Param : Type} (outBits : ℕ → ℕ) (P : OPRFState Param → Prop)
    (huse : ∀ s, P s → s.used < s.allowed → P { s with used := s.used + 1 })
    (hslot : ∀ s p r, P s → P { s with pending := p, ready := r })
    (htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s')
    (q : OPRFBackQ) (s : OPRFState Param) (hs : P s)
    {out : OPRFBackR Param} {s' : OPRFState Param}
    (h : (out, s') ∈ (foprfOnBackdoor outBits q s).eval.support) : P s' := by
  cases q with
  | status =>
    supp_cases h [foprfOnBackdoor]
    exact hs
  | deliver tag =>
    dsimp only [foprfOnBackdoor] at h
    cases hp : s.pending with
    | none =>
      supp_cases h [hp]
      exact hs
    | some inp =>
      simp only [hp] at h
      split_ifs at h with hsc hlt
      · supp_cases h with ⟨⟨y, s₁⟩, hmem, -, rfl⟩
        have hs₁ := htab { s with pending := none } (some (tag.getD []), inp) y s₁
          (hslot s none s.ready hs) (fun hsf => by simp [hsc] at hsf) hmem
        exact hslot s₁ s₁.pending (some y) hs₁
      · supp_cases h with ⟨⟨y, s₁⟩, hmem, -, rfl⟩
        have hs₁ := htab { s with pending := none, used := s.used + 1 } (none, inp) y s₁
          (hslot { s with used := s.used + 1 } none s.ready (huse s hs hlt)) (fun _ => rfl) hmem
        exact hslot s₁ s₁.pending (some y) hs₁
      · supp_cases h
        exact hs
  | offlineEval tag inp =>
    dsimp only [foprfOnBackdoor] at h
    split_ifs at h with hsc
    · supp_cases h with ⟨⟨y, s₁⟩, hmem, -, rfl⟩
      exact htab s (some tag, inp) y s' hs (fun hsf => by simp [hsc] at hsf) hmem
    · supp_cases h
      exact hs

private theorem foprf_runFrom_inv {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (P : OPRFState Param → Prop)
    (hallow : ∀ s, P s → P { s with allowed := s.allowed + 1 })
    (huse : ∀ s, P s → s.used < s.allowed → P { s with used := s.used + 1 })
    (hslot : ∀ s p r, P s → P { s with pending := p, ready := r })
    (htab : ∀ s key y s', P s → (s.serverCorrupt = false → key.1 = none) →
      (y, s') ∈ (evalTable outBits key s).eval.support → P s')
    {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 OPRFInput (OPRFOutput Param)
        (RoutedNetQ 2 OPRFInput OPRFBackQ) (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))) α)
    (s₀ : OPRFState Param) (hs₀ : P s₀) (a : α) (s' : OPRFState Param)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((foprf gen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    P s' := by
  have hstep : ∀ q (s₁ : OPRFState Param) (y : _ × OPRFState Param),
      y ∈ (Machine.closeEval
        ((((foprf gen outBits).toProtocol κ C).handle q).run s₁)).support →
      P s₁ → P y.2 := by
    rintro (⟨i, x⟩ | q) s₁ ⟨out, s₂⟩ hy hs₁
    · change (out, s₂) ∈ (Machine.closeEval
        (ProbOracleComp.sample (foprfOnInput outBits i x s₁))).support at hy
      rw [Machine.closeEval_sample] at hy
      exact foprfOnInput_inv outBits P hallow huse hslot htab i x s₁ hs₁ hy
    · change (out, s₂) ∈ (Machine.closeEval
        (ProbOracleComp.sample (foprfOnBackdoor outBits q s₁))).support at hy
      rw [Machine.closeEval_sample] at hy
      exact foprfOnBackdoor_inv outBits P huse hslot htab q s₁ hs₁ hy
  exact corruptRouter_invariant_of_mem_support_runFrom C ((foprf gen outBits).toProtocol κ C)
    (fun s₁ s₂ => P s₁ → P s₂)
    (fun _ h => h) (fun h12 h23 h1 => h23 (h12 h1)) hstep prog s₀ h hs₀

/-- Ticket conservation holds across every reachable state of any execution against `foprf`. -/
theorem foprf_ticket_conservation {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 OPRFInput (OPRFOutput Param)
        (RoutedNetQ 2 OPRFInput OPRFBackQ) (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))) α)
    (s₀ : OPRFState Param) (hs₀ : s₀.TicketInv) (a : α) (s' : OPRFState Param)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((foprf gen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    s'.TicketInv :=
  foprf_runFrom_inv gen outBits κ C OPRFState.TicketInv
    (fun _ h => Nat.le_succ_of_le h) (fun _ _ hlt => Nat.succ_le_of_lt hlt) (fun _ _ _ h => h)
    (fun _ _ _ _ ht _ hm => by rcases evalTable_mem_support outBits _ _ hm with ⟨_, rfl⟩; exact ht)
    prog s₀ hs₀ a s' h

/-- Honest-server table-namespace isolation holds across every reachable state of any execution
against `foprf`: execution preserves `serverCorrupt`, and when `s₀.serverCorrupt = false`, no
entry `(some _, _)` ever enters `table`. -/
theorem foprf_honestTable_invariant {Param : Type} (gen : ℕ → ProbComp Param) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp
      (execSpec 2 OPRFInput (OPRFOutput Param)
        (RoutedNetQ 2 OPRFInput OPRFBackQ) (RoutedNetR (OPRFOutput Param) (OPRFBackR Param))) α)
    (s₀ : OPRFState Param) (hs₀ : s₀.HonestTableInv) (a : α) (s' : OPRFState Param)
    (h : (a, s') ∈
      (Machine.closeEval
        ((corruptRouter C ((foprf gen outBits).toProtocol κ C)).runFrom prog s₀)).support) :
    s'.serverCorrupt = s₀.serverCorrupt ∧ s'.HonestTableInv :=
  foprf_runFrom_inv gen outBits κ C (fun s => s.serverCorrupt = s₀.serverCorrupt ∧ s.HonestTableInv)
    (fun _ ⟨he, hh⟩ => ⟨he, hh⟩) (fun _ ⟨he, hh⟩ _ => ⟨he, hh⟩) (fun _ _ _ ⟨he, hh⟩ => ⟨he, hh⟩)
    (fun s key y s' ⟨he, hh⟩ hkey hm => by
      rcases evalRandomOracleOn_mem_support _ _ _ _ key s rfl hm with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨he, hh⟩
      · exact ⟨he, fun hsf tag x v heMem =>
          (List.mem_cons.mp heMem).elim
            (fun hEq => (congrArg (Prod.fst ∘ Prod.fst) hEq).trans (hkey hsf)) (hh hsf tag x v)⟩)
    prog s₀ ⟨rfl, hs₀⟩ a s' h

end Cslib.Crypto.Protocols.UC.OPRF
