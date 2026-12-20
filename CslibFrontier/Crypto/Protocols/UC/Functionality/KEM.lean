/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Languages.Probabilistic.BitString.UniformBits
public import CslibFrontier.Probability.BitString
import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTable
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal UC Key Encapsulation Mechanism Functionality (`fkem`)

This module defines `fkem`, a single-session, static-corruption, pull-port ideal two-party key
encapsulation mechanism (KEM) functionality $\mathcal{F}_{\mathrm{kem}}$ for the execution model
of `CslibFrontier/Crypto/Protocols/UC/Execution.lean`, together with its single-draw uniform
bit-string specialization (`fkemUniform`), polynomial call-budget theorems, reachable-state
invariants, honest encapsulation/decapsulation agreement, key-uniformity and single-call backdoor
reply independence theorems across all four static corruption sets `C : Finset (Fin 2)`.

Binary `WordPort` codecs and strict-PPT certificates are intentionally kept out of this core
specification (#11047), and KEM–DEM hybrid PKE / IND-CCA KEM realizations are tracked in #8377.

```text
+-------------------------------------------------------------------------+
| Ideal Functionality F_kem (parameterized by key sampler sampleKey)      |
| Parties: 0 (receiver / key owner), 1 (sender / encapsulator)            |
| Static corruption set: C : Finset (Fin 2)                               |
+-------------------------------------------------------------------------+
| 1. KeyGen (party 0, once, while pk = none and receiver slots are free): |
|    - Buffer pending0 := keyGen; backdoor delivers pk via deliverKeyGen. |
|    - Register pk := some pk and ready0 := publicKey pk; party 0 polls.  |
|                                                                         |
| 2. Encap (party 1, target public key pk', while sender slots are free): |
|    - Buffer pending1 := some pk'; readPending1 exposes pk' only.        |
|    - On deliverEncap c kAdv (classified at delivery time):              |
|      * Honest receiver (0 not in C) and pk' matches current pk:         |
|        - If c is already in table: no-op (prevents handle collision).   |
|        - Otherwise: sample fresh k <- sampleKey(kappa) (ignoring kAdv), |
|          record (c, k) in table, set ready1 := some (c, k).             |
|      * Otherwise (0 in C, or pk = none, or pk' != pk):                  |
|        - Use k := kAdv; do not touch table; set ready1 := some (c, k).  |
|    - Party 1 pops (c, k) via consuming poll.                            |
|                                                                         |
| 3. Decap (party 0, ciphertext c, once pk is set and slots are free):    |
|    - Buffer pending0 := decap c.                                        |
|    - Classified at each backdoor call (readPending0 / deliverDecap):    |
|      * If 0 not in C and c is currently recorded in table:              |
|        readPending0 returns decapRecorded (hiding c and k);             |
|        deliverDecap ignores its fallback and sets ready0 :=             |
|        decapTable c; party 0 pops table.lookup c via consuming poll.    |
|      * Otherwise (unrecorded c or 0 in C):                              |
|        readPending0 reveals decap c; deliverDecap k? sets ready0 :=     |
|        key k?; party 0 pops k? via consuming poll.                      |
+-------------------------------------------------------------------------+
```

## Model-specific mechanics (pull vs. textbook push)

`fkem` is an original `cslib-frontier` pull-port construction motivated by KEM indistinguishability
and KEM–DEM hybrid encryption ([CramerShoup2003], Section 7.1.2; [BonehShoup2023], Exercise 11.9
and Exercise 12.5; [HofheinzHoevelmannsKiltz2017], Section 2.2) inside this library's static-
corruption pull model ([Canetti2020], Section 7.2, pp. 28:73–74, for static corruption conventions
and UC framework context). No equivalence with push-based ITM UC is claimed. Key pull-model
conventions:

* **Consuming `poll` and single in-flight slot per party**: unlike `fpke` (where `poll` is
  nonconsuming and later deliveries overwrite unread outputs) and `fae` (where `poll` consumes but
  later deliveries still overwrite an unread slot), both `poll` handlers of `fkem` consume and
  clear `ready0` / `ready1`, and new `keyGen`, `decap`, or `encap` inputs are admitted only when
  both `pending` and `ready` for that party are empty (otherwise the input is silently ignored,
  returning `none`). Consequently, every delivered output is returned by at most one `poll`, no
  delivery overwrites an unread output, and once a request is admitted the next output belongs to
  that request; calling protocols must still poll each delivered output before submitting their
  next request, since accepted and dropped requests both return `none`.
* **Fresh-handle guard on honest `deliverEncap`**: when `0 ∉ C` and `s.pk == some pk'`,
  `deliverEncap c _` is a no-op if `c` is already recorded in `s.table`
  (`(s.table.lookup c).isSome`). Beyond keeping `table` handles duplicate-free and immutable, this
  ensures sender `1` is never handed `(c, k₂)` for a handle `c` already bound in `table` to a
  different key `k₁`, enabling exact encap/decap agreement (`fkem_honest_encap_decap_agreement`)
  for every honestly delivered fresh handle under free receiver slots.
* **Dynamic backdoor classification timing**: as in `fpke`, the predicates "honest receiver and
  matching registered key" and "recorded handle" are evaluated at each backdoor call rather than
  frozen on request submission. Thus an `encap pk'` delivered before `deliverKeyGen pk'` receives
  the adversary's `kAdv` without recording; a pending `decap c` that `readPending0` showed in clear
  becomes recorded if `deliverEncap c` fires before `deliverDecap`; and unrecorded ciphertexts need
  not be answered consistently across repeated `decap` calls.
* **Deferred table lookup (`KEMReady0.decapTable`)**: on `deliverDecap` for a recorded honest
  ciphertext, `fkem` stores `KEMReady0.decapTable c` rather than copying `k` out of `table` and
  resolves `s.table.lookup c` at `poll` time, matching `PKEReady0.decryptTable` in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/PKE.lean`. Reachable states satisfy
  `KEMState.Inv.ready0_decapTable_recorded` (and table entries are immutable), so deferred lookup
  always resolves to the recorded key (`KEMState.Inv.poll_decapTable_isSome`).
* **Single-draw uniform sampler (`fkemUniform`)**: because `IdealFunctionality` does not pass
  `κ` into `onBackdoor`, `KEMState` latches `secParam`. Following `dyadicSample` / `froDyadic` in
  `CslibFrontier/Crypto/Protocols/UC/Functionality/RandomOracle.lean`,
  `BitString.uniformBits n` (`CslibFrontier/Languages/Probabilistic/BitString/UniformBits.lean`)
  draws a uniform `n`-bit word in a single `ProbComp.unifFin` call (matching
  `BitString.uniformList n` exactly via `BitString.eval_uniformBits`), giving `fkemUniform keyLen`
  an unconditional `Protocol.PolyBounded 1` budget on every state (`fkemUniform_polyBounded`),
  compatible with `UC.compose_polyBounded`, `MultiSession`, `JointState`, and
  `DynamicMultiSession`.
* **All four static corruption sets `C : Finset (Fin 2)`**: `receiverCorrupt := decide (0 ∈ C)`
  is latched at `init κ C`. When `0 ∈ C` (`C = {0}` or `C = {0, 1}`), `table` stays empty and the
  backdoor controls encapsulation keys and decapsulation outputs directly. When `0 ∉ C` (`C = ∅`
  or `C = {1}`), honest-receiver key sampling, handle agreement, and single-call `KEMBackQ`
  backdoor reply independence (`fkem_onBackdoor_reply_indep_of_keys`) remain in force. When
  `C = {1}`, however, `routeNet` (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`) allows the
  adversary to submit `.inl (1, .poll)` on the corrupted sender port, and `KEMState.onInput`
  returns the pending `.encapped c k` including `k`; the `Prod.fst` equality in
  `fkem_onBackdoor_reply_indep_of_keys` covers only single-call `KEMBackQ` backdoor replies, not
  routed party-input replies or multi-step transcripts.

## Main definitions

* `Cslib.Crypto.Protocols.UC.KEMInput`, `Cslib.Crypto.Protocols.UC.KEMOutput`,
  `Cslib.Crypto.Protocols.UC.KEMPending0`, `Cslib.Crypto.Protocols.UC.KEMReady0`,
  `Cslib.Crypto.Protocols.UC.KEMBackPending0`, `Cslib.Crypto.Protocols.UC.KEMBackQ`,
  `Cslib.Crypto.Protocols.UC.KEMBackR`, `Cslib.Crypto.Protocols.UC.KEMState`: typed interface and
  state of `fkem`.
* `Cslib.Crypto.Protocols.UC.KEMReady0.resolve`, `Cslib.Crypto.Protocols.UC.KEMState.onInput`,
  `Cslib.Crypto.Protocols.UC.KEMState.onBackdoor`, `Cslib.Crypto.Protocols.UC.fkem`: transitions
  and generic ideal KEM functionality.
* `Cslib.Crypto.Protocols.UC.fkemUniform`, `Cslib.Crypto.Protocols.UC.KEMProg`: single-draw
  uniform bit-string specialization and routed-program alias.
* `Cslib.Crypto.Protocols.UC.KEMState.Inv`: reachable-state invariant of `fkem`.

## Main results

* `Cslib.Crypto.Protocols.UC.fkem_isBounded`, `Cslib.Crypto.Protocols.UC.fkem_polyBounded`,
  `Cslib.Crypto.Protocols.UC.fkemUniform_polyBounded`: call budgets compatible with
  `UC.compose_polyBounded`.
* `Cslib.Crypto.Protocols.UC.KEMState.inv_init`,
  `Cslib.Crypto.Protocols.UC.KEMState.Inv.onInput`,
  `Cslib.Crypto.Protocols.UC.KEMState.Inv.onBackdoor`,
  `Cslib.Crypto.Protocols.UC.fkem_inv_of_mem_support_runFrom`,
  `Cslib.Crypto.Protocols.UC.fkem_pk_preserved`,
  `Cslib.Crypto.Protocols.UC.fkem_table_preserved`,
  `Cslib.Crypto.Protocols.UC.KEMState.Inv.poll_decapTable_isSome`,
  `Cslib.Crypto.Protocols.UC.fkemUniform_table_key_length`: initial and single-step/multi-step
  invariant preservation, write-once public-key and table immutability, guaranteed deferred-slot
  resolution, and exact uniform key lengths.
* `Cslib.Crypto.Protocols.UC.fkem_deliverEncap_honest_eval`: exact marginal distribution of
  honest-receiver matching-key `deliverEncap` on a fresh handle.
* `Cslib.Crypto.Protocols.UC.fkem_honest_encap_decap_agreement`: multi-step honest
  encapsulation/decapsulation agreement across arbitrary intervening routed executions.
* `Cslib.Crypto.Protocols.UC.fkemUniform_honest_key_uniform`: exact `BitString.uniformList`
  marginal distribution of honestly encapsulated session keys under `fkemUniform`.
* `Cslib.Crypto.Protocols.UC.fkem_onBackdoor_reply_indep_of_keys`: single-call backdoor reply
  independence (equating immediate `Prod.fst` reply distributions for one `q : KEMBackQ` across
  states differing only in stored session keys; does not cover routed party-input replies such as
  `.inl (1, .poll)` under `C = {1}` or multi-step transcripts).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (pp. 28:73–74): UC
  execution framework and static corruption conventions.
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2: KEM security.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Exercise 11.9 (pp. 460–461) and Exercise 12.5 (pp. 513–514): KEM and KEM–DEM hybrid encryption.
* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], Section 2.2: KEM syntax.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Interface and state types -/

/-- Party inputs to `fkem`: receiver `0` submits `keyGen`, `decap c`, and `poll`; sender `1`
submits `encap pk` and `poll`. -/
inductive KEMInput : Type
  | keyGen
  | encap (pk : List Bool)
  | decap (c : List Bool)
  | poll
  deriving DecidableEq, Repr

/-- Party outputs of `fkem`: receiver `0` receives `publicKey pk` or `key k?`; sender `1` receives
`encapped c k`. `key none` distinguishes decapsulation rejection from `key (some [])`. -/
inductive KEMOutput : Type
  | publicKey (pk : List Bool)
  | encapped (c k : List Bool)
  | key (k? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Pending request slot for receiver `0` in `fkem`. -/
inductive KEMPending0 : Type
  | keyGen
  | decap (c : List Bool)
  deriving DecidableEq, Repr

/-- Delivered output slot for receiver `0` in `fkem`. Storing `decapTable c` defers table lookup
until `poll`, keeping backdoor state growth independent of `table.length`. -/
inductive KEMReady0 : Type
  | publicKey (pk : List Bool)
  | decapTable (c : List Bool)
  | key (k? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Backdoor view of receiver `0`'s pending slot: `decapRecorded` hides recorded ciphertexts from
the adversary when receiver `0` is honest. -/
inductive KEMBackPending0 : Type
  | keyGen
  | decap (c : List Bool)
  | decapRecorded
  deriving DecidableEq, Repr

/-- Backdoor queries to `fkem`. In `deliverEncap c kAdv`, `kAdv` is used only when `0 ∈ C` or the
target public key does not match the registered `pk`; on the honest matching branch `kAdv` is
ignored. -/
inductive KEMBackQ : Type
  | readPending0
  | readPending1
  | deliverKeyGen (pk : List Bool)
  | deliverEncap (c kAdv : List Bool)
  | deliverDecap (k? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Backdoor replies from `fkem`. `pending1` reveals only the target public key `pk?`, never any
encapsulated session key. -/
inductive KEMBackR : Type
  | pending0 (p : Option KEMBackPending0)
  | pending1 (pk? : Option (List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Private state of `fkem`, latching `secParam` and `receiverCorrupt := decide ((0 : Fin 2) ∈ C)`
at `init κ C`. -/
structure KEMState : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Whether receiver `0 : Fin 2` belongs to the static corruption set `C`. -/
  receiverCorrupt : Bool
  /-- Registered public key of receiver `0`, once `deliverKeyGen` completes. -/
  pk : Option (List Bool) := none
  /-- Pending request submitted by receiver `0` awaiting delivery. -/
  pending0 : Option KEMPending0 := none
  /-- Delivered output waiting for receiver `0` to pop via `poll`. -/
  ready0 : Option KEMReady0 := none
  /-- Pending target public key submitted by sender `1` awaiting delivery. -/
  pending1 : Option (List Bool) := none
  /-- Delivered `(c, k)` waiting for sender `1` to pop via `poll`. -/
  ready1 : Option (List Bool × List Bool) := none
  /-- Recorded `(ciphertext, key)` table for honest-receiver encapsulations. -/
  table : List (List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-! ### Transitions and ideal functionality `fkem` -/

/-- Resolve receiver `0`'s ready slot against `table` at `poll` time. -/
def KEMReady0.resolve (table : List (List Bool × List Bool)) : KEMReady0 → KEMOutput
  | .publicKey pk => .publicKey pk
  | .decapTable c => .key (table.lookup c)
  | .key k? => .key k?

/-- Pure party-port transition of `fkem`. `poll` consumes and clears the caller's ready slot, and
new operations are admitted only while both `pending` and `ready` for that role are empty. -/
def KEMState.onInput (i : Fin 2) (x : KEMInput) (s : KEMState) : Option KEMOutput × KEMState :=
  if i = 0 then
    match x with
    | .keyGen =>
      if s.pk.isNone && s.pending0.isNone && s.ready0.isNone then
        (none, { s with pending0 := some .keyGen })
      else (none, s)
    | .decap c =>
      if s.pk.isSome && s.pending0.isNone && s.ready0.isNone then
        (none, { s with pending0 := some (.decap c) })
      else (none, s)
    | .poll =>
      match s.ready0 with
      | none => (none, s)
      | some r => (some (r.resolve s.table), { s with ready0 := none })
    | .encap _ => (none, s)
  else
    match x with
    | .encap pk' =>
      if s.pending1.isNone && s.ready1.isNone then
        (none, { s with pending1 := some pk' })
      else (none, s)
    | .poll =>
      match s.ready1 with
      | none => (none, s)
      | some (c, k) => (some (.encapped c k), { s with ready1 := none })
    | _ => (none, s)

/-- Backdoor transition of `fkem sampleKey`. When receiver `0` is honest
(`receiverCorrupt = false`) and `pending1 = some pk'` matches the registered `s.pk`,
`deliverEncap c _` rejects colliding handles already in `s.table` as a no-op and otherwise draws a
fresh key `k ← sampleKey s.secParam`, prepends `(c, k)` to `table`, and places `(c, k)` in
`ready1`. -/
def KEMState.onBackdoor (sampleKey : ℕ → ProbComp (List Bool)) (q : KEMBackQ) (s : KEMState) :
    ProbComp (KEMBackR × KEMState) :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => pure (.pending0 none, s)
    | some .keyGen => pure (.pending0 (some .keyGen), s)
    | some (.decap c) =>
      if !s.receiverCorrupt && (s.table.lookup c).isSome then
        pure (.pending0 (some .decapRecorded), s)
      else pure (.pending0 (some (.decap c)), s)
  | .readPending1 => pure (.pending1 s.pending1, s)
  | .deliverKeyGen pk =>
    if s.pk.isNone && s.pending0 == some .keyGen then
      pure (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
    else pure (.ack, s)
  | .deliverEncap c kAdv =>
    match s.pending1 with
    | none => pure (.ack, s)
    | some pk' =>
      if !s.receiverCorrupt && s.pk == some pk' then
        if (s.table.lookup c).isSome then
          pure (.ack, s)
        else do
          let k ← sampleKey s.secParam
          pure (.ack, { s with
            pending1 := none, ready1 := some (c, k), table := (c, k) :: s.table })
      else
        pure (.ack, { s with pending1 := none, ready1 := some (c, kAdv) })
  | .deliverDecap k? =>
    match s.pending0 with
    | some (.decap c) =>
      let r0' :=
        if !s.receiverCorrupt && (s.table.lookup c).isSome then KEMReady0.decapTable c
        else KEMReady0.key k?
      pure (.ack, { s with pending0 := none, ready0 := some r0' })
    | _ => pure (.ack, s)

/-- Single-session, static-corruption, pull-port ideal key encapsulation mechanism functionality
$\mathcal{F}_{\mathrm{kem}}$ parameterized by session-key sampler `sampleKey`. -/
def fkem (sampleKey : ℕ → ProbComp (List Bool)) :
    IdealFunctionality 2 KEMInput KEMOutput KEMBackQ KEMBackR where
  State := KEMState
  init κ C := pure { secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput i x s := pure (s.onInput i x)
  onBackdoor q s := s.onBackdoor sampleKey q

end Cslib.Crypto.Protocols.UC

end

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-- Uniform `keyLen κ`-bit key specialization of `fkem` drawing each session key in one uniform
call via `BitString.uniformBits`. -/
abbrev fkemUniform (keyLen : ℕ → ℕ) :
    IdealFunctionality 2 KEMInput KEMOutput KEMBackQ KEMBackR :=
  fkem (fun κ => BitString.uniformBits (keyLen κ))

/-- Program calling the routed party and network interface of `fkem`. -/
abbrev KEMProg (α : Type) : Type :=
  ProbOracleComp
    (protocolSpec 2 KEMInput KEMOutput
      (RoutedNetQ 2 KEMInput KEMBackQ)
      (RoutedNetR KEMOutput KEMBackR)) α

/-! ### Call budgets -/

private theorem onBackdoor_isQueryBounded {sampleKey : ℕ → ProbComp (List Bool)} {t : ℕ}
    (q : KEMBackQ) (s : KEMState) (ht : (sampleKey s.secParam).IsQueryBounded t) :
    (s.onBackdoor sampleKey q).IsQueryBounded t := by
  cases q <;> dsimp only [KEMState.onBackdoor]
  · rcases s.pending0 with _ | (_ | _) <;> try exact .pure _ t
    dsimp only
    split_ifs <;> exact .pure _ t
  · exact .pure _ t
  · split_ifs <;> exact .pure _ t
  · cases s.pending1 with
    | none => exact .pure _ t
    | some _ =>
      dsimp only
      split_ifs
      · exact .pure _ t
      · exact (ht.bind fun _ => .pure _ 0).mono (by omega)
      · exact .pure _ t
  · rcases s.pending0 with _ | (_ | _) <;> exact .pure _ t

/-- `fkem sampleKey` has per-activation call budget `B` on every state whenever `sampleKey κ'`
makes at most `B` calls for every `κ'`. -/
theorem fkem_isBounded {sampleKey : ℕ → ProbComp (List Bool)} {B : ℕ}
    (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fkem sampleKey).toProtocol κ C).IsBounded B := by
  refine ⟨OracleComp.IsCostBounded.pure _ B, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ B)
  · exact Machine.isQueryBounded_sample (onBackdoor_isQueryBounded bq s (hB s.secParam))

/-- `fkem sampleKey` has constant polynomial call budget `Polynomial.C B` whenever `sampleKey κ'`
makes at most `B` calls for every `κ'`. -/
theorem fkem_polyBounded {sampleKey : ℕ → ProbComp (List Bool)} {B : ℕ}
    (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) :
    (fkem sampleKey).toProtocol.PolyBounded (Polynomial.C B) := fun κ C => by
  rw [Polynomial.eval_C]
  exact fkem_isBounded hB κ C

/-- `fkemUniform keyLen` has unconditional polynomial call budget `1` on every state, for
arbitrary key-length schedule `keyLen`. -/
theorem fkemUniform_polyBounded (keyLen : ℕ → ℕ) :
    (fkemUniform keyLen).toProtocol.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  exact fkem_isBounded (fun κ' => BitString.uniformBits_isQueryBounded (keyLen κ')) κ C

/-! ### Reachable-state invariant and monotonicity -/

/-- Reachable-state invariant of `fkem sampleKey` at `(κ, C)`: parameters stay latched, every
recorded table key lies in `(sampleKey κ).eval.support`, `table` stays empty when receiver `0` is
corrupted, and deferred `decapTable` slots refer to recorded handles. -/
structure KEMState.Inv (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ) (C : Finset (Fin 2))
    (s : KEMState) : Prop where
  /-- Security parameter remains equal to `κ`. -/
  secParam_eq : s.secParam = κ
  /-- Corruption flag remains `decide ((0 : Fin 2) ∈ C)`. -/
  corrupt_eq : s.receiverCorrupt = decide ((0 : Fin 2) ∈ C)
  /-- Every key recorded in `table` lies in `(sampleKey κ).eval.support`. -/
  table_support : ∀ c k, s.table.lookup c = some k → k ∈ (sampleKey κ).eval.support
  /-- When receiver `0` is corrupted, `table` stays empty. -/
  table_empty_of_corrupt : (0 : Fin 2) ∈ C → s.table = []
  /-- Every deferred `decapTable c` slot in `ready0` refers to a handle recorded in `table`. -/
  ready0_decapTable_recorded : ∀ c, s.ready0 = some (.decapTable c) →
    (s.table.lookup c).isSome = true

/-- The initial state of `fkem sampleKey` at `(κ, C)` satisfies `KEMState.Inv`. -/
theorem KEMState.inv_init (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ) (C : Finset (Fin 2)) :
    ({ secParam := κ, receiverCorrupt := decide ((0 : Fin 2) ∈ C) } : KEMState).Inv
      sampleKey κ C where
  secParam_eq := rfl
  corrupt_eq := rfl
  table_support _ _ h := by cases h
  table_empty_of_corrupt _ := rfl
  ready0_decapTable_recorded _ h := by cases h

/-- On any state satisfying `KEMState.Inv`, a deferred `KEMReady0.decapTable c` slot resolves on
`poll` to `some (.key (some k))` for some supported key `k ∈ (sampleKey κ).eval.support`. -/
theorem KEMState.Inv.poll_decapTable_isSome {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {C : Finset (Fin 2)} {s : KEMState} (hinv : s.Inv sampleKey κ C) {c : List Bool}
    (hr : s.ready0 = some (.decapTable c)) :
    ∃ k ∈ (sampleKey κ).eval.support, (s.onInput 0 .poll).1 = some (.key (some k)) := by
  have hsome := hinv.ready0_decapTable_recorded c hr
  cases hl : s.table.lookup c with
  | none => rw [hl] at hsome; cases hsome
  | some k =>
    refine ⟨k, hinv.table_support c k hl, ?_⟩
    simp only [KEMState.onInput, ↓reduceIte, hr, KEMReady0.resolve, hl]

private structure KEMStepRel (sampleKey : ℕ → ProbComp (List Bool)) (s₁ s₂ : KEMState) : Prop where
  secParam_eq : s₂.secParam = s₁.secParam
  corrupt_eq : s₂.receiverCorrupt = s₁.receiverCorrupt
  pk_mono : ∀ pk, s₁.pk = some pk → s₂.pk = some pk
  table_mono : ∀ c k, s₁.table.lookup c = some k → s₂.table.lookup c = some k
  inv_step : ∀ κ C, s₁.Inv sampleKey κ C → s₂.Inv sampleKey κ C

private theorem kemStepRel_refl (sampleKey : ℕ → ProbComp (List Bool)) (s : KEMState) :
    KEMStepRel sampleKey s s :=
  ⟨rfl, rfl, fun _ h => h, fun _ _ h => h, fun _ _ h => h⟩

private theorem kemStepRel_trans {sampleKey : ℕ → ProbComp (List Bool)} {a b c : KEMState}
    (hab : KEMStepRel sampleKey a b) (hbc : KEMStepRel sampleKey b c) :
    KEMStepRel sampleKey a c :=
  ⟨hbc.secParam_eq.trans hab.secParam_eq, hbc.corrupt_eq.trans hab.corrupt_eq,
    fun pk h => hbc.pk_mono pk (hab.pk_mono pk h),
    fun ct k h => hbc.table_mono ct k (hab.table_mono ct k h),
    fun κ C ha => hbc.inv_step κ C (hab.inv_step κ C ha)⟩

private theorem kemStepRel_of_same_table {sampleKey : ℕ → ProbComp (List Bool)}
    {s₁ s₂ : KEMState} (hsec : s₂.secParam = s₁.secParam)
    (hcor : s₂.receiverCorrupt = s₁.receiverCorrupt) (hpk : ∀ pk, s₁.pk = some pk → s₂.pk = some pk)
    (htbl : s₂.table = s₁.table)
    (hr0 : ∀ c, s₂.ready0 = some (.decapTable c) →
      (s₁.table.lookup c).isSome = true ∨ s₁.ready0 = some (.decapTable c)) :
    KEMStepRel sampleKey s₁ s₂ :=
  ⟨hsec, hcor, hpk, fun _ _ h => htbl.symm ▸ h, fun _ _ hinv =>
    ⟨hsec.trans hinv.secParam_eq, hcor.trans hinv.corrupt_eq,
      fun c k h => hinv.table_support c k (htbl ▸ h),
      fun h0 => htbl.trans (hinv.table_empty_of_corrupt h0),
      fun c h => htbl.symm ▸ (hr0 c h).elim id (hinv.ready0_decapTable_recorded c)⟩⟩

private theorem kemStepRel_onInput (sampleKey : ℕ → ProbComp (List Bool)) (i : Fin 2)
    (x : KEMInput) (s : KEMState) : KEMStepRel sampleKey s (s.onInput i x).2 := by
  dsimp only [KEMState.onInput]
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> cases x <;> dsimp only
  all_goals try exact kemStepRel_refl sampleKey s
  · split_ifs <;> exact kemStepRel_of_same_table rfl rfl (fun _ h => h) rfl (fun _ h => Or.inr h)
  · split_ifs <;> exact kemStepRel_of_same_table rfl rfl (fun _ h => h) rfl (fun _ h => Or.inr h)
  · cases s.ready0
    · exact kemStepRel_refl sampleKey s
    · exact kemStepRel_of_same_table rfl rfl (fun _ h => h) rfl (fun _ h => by cases h)
  · split_ifs <;> exact kemStepRel_of_same_table rfl rfl (fun _ h => h) rfl (fun _ h => Or.inr h)
  · cases s.ready1 <;>
      exact kemStepRel_of_same_table rfl rfl (fun _ h => h) rfl (fun _ h => Or.inr h)

private theorem kemStepRel_deliverEncap_honest (sampleKey : ℕ → ProbComp (List Bool))
    (s : KEMState) (c pk' : List Bool)
    (hH : (!s.receiverCorrupt && s.pk == some pk') = true)
    (hFresh : (s.table.lookup c).isSome = false)
    {k : List Bool} (hk : k ∈ (sampleKey s.secParam).eval.support) :
    KEMStepRel sampleKey s
      { s with pending1 := none, ready1 := some (c, k), table := (c, k) :: s.table } := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hH
  refine ⟨rfl, rfl, fun _ hp => hp,
    fun _ _ hl => by
      simpa [insertTableIfAbsent, hFresh] using lookup_insertTableIfAbsent_of_some hl c k,
    fun κ C hinv =>
      { secParam_eq := hinv.secParam_eq
        corrupt_eq := hinv.corrupt_eq
        table_support := fun c' k' hl => by
          rw [List.lookup_cons] at hl
          cases hEq : (c' == c) <;> simp only [hEq] at hl
          · exact hinv.table_support c' k' hl
          · cases hl
            exact hinv.secParam_eq ▸ hk
        table_empty_of_corrupt := fun h0 =>
          absurd h0 (of_decide_eq_false (hinv.corrupt_eq.symm.trans hH.1))
        ready0_decapTable_recorded := fun c' hr => by
          rw [List.lookup_cons]
          cases c' == c
          · exact hinv.ready0_decapTable_recorded c' hr
          · rfl }⟩

private theorem kemStepRel_onBackdoor (sampleKey : ℕ → ProbComp (List Bool)) (q : KEMBackQ)
    (s : KEMState) {r : KEMBackR × KEMState} (hr : r ∈ (s.onBackdoor sampleKey q).eval.support) :
    KEMStepRel sampleKey s r.2 := by
  cases q with
  | readPending0 =>
    rcases hpend : s.pending0 with _ | (_ | c) <;>
      simp only [KEMState.onBackdoor, hpend] at hr <;>
      (try split_ifs at hr) <;> supp_cases hr <;> exact kemStepRel_refl sampleKey s
  | readPending1 =>
    supp_cases hr [KEMState.onBackdoor]
    exact kemStepRel_refl sampleKey s
  | deliverKeyGen pk =>
    dsimp only [KEMState.onBackdoor] at hr
    split_ifs at hr with h <;> supp_cases hr
    · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at h
      exact kemStepRel_of_same_table rfl rfl (fun _ hp => nomatch h.1.symm.trans hp)
        rfl (fun _ hr0 => by cases hr0)
    · exact kemStepRel_refl sampleKey s
  | deliverEncap c kAdv =>
    rcases hpend : s.pending1 with _ | pk'
    · supp_cases hr [KEMState.onBackdoor, hpend]
      exact kemStepRel_refl sampleKey s
    · simp only [KEMState.onBackdoor, hpend] at hr
      split_ifs at hr with hH hFresh
      · supp_cases hr
        exact kemStepRel_refl sampleKey s
      · supp_cases hr with ⟨k, hk, rfl⟩
        exact kemStepRel_deliverEncap_honest sampleKey s c pk' hH
          (Bool.eq_false_iff.mpr hFresh) hk
      · supp_cases hr
        exact kemStepRel_of_same_table rfl rfl (fun _ h => h) rfl (fun _ h => Or.inr h)
  | deliverDecap k? =>
    rcases hpend : s.pending0 with _ | (_ | c) <;>
      supp_cases hr [KEMState.onBackdoor, hpend] <;>
      try exact kemStepRel_refl sampleKey s
    refine kemStepRel_of_same_table rfl rfl (fun _ h => h) rfl fun c' hr0 => ?_
    dsimp only at hr0
    split_ifs at hr0 with hcond <;> cases hr0
    exact Or.inl (Bool.and_eq_true _ _ |>.mp hcond).2

/-- Single-step preservation of `KEMState.Inv` across party-port transition `KEMState.onInput`. -/
theorem KEMState.Inv.onInput {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ} {C : Finset (Fin 2)}
    {s : KEMState} (hinv : s.Inv sampleKey κ C) (i : Fin 2) (x : KEMInput) :
    (s.onInput i x).2.Inv sampleKey κ C :=
  (kemStepRel_onInput sampleKey i x s).inv_step κ C hinv

/-- Single-step preservation of `KEMState.Inv` across backdoor transition `KEMState.onBackdoor`. -/
theorem KEMState.Inv.onBackdoor {sampleKey : ℕ → ProbComp (List Bool)} {κ : ℕ}
    {C : Finset (Fin 2)} {s : KEMState} (hinv : s.Inv sampleKey κ C) (q : KEMBackQ)
    {r : KEMBackR × KEMState} (hr : r ∈ (s.onBackdoor sampleKey q).eval.support) :
    r.2.Inv sampleKey κ C :=
  (kemStepRel_onBackdoor sampleKey q s hr).inv_step κ C hinv

private theorem kemStepRel_runFrom {α : Type} (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : KEMProg α) (s : KEMState) {x : α × KEMState}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fkem sampleKey).toProtocol κ C)).runFrom prog s)).support) :
    KEMStepRel sampleKey s x.2 := by
  refine corruptRouter_invariant_of_mem_support_runFrom C ((fkem sampleKey).toProtocol κ C)
    (KEMStepRel sampleKey) (kemStepRel_refl sampleKey) kemStepRel_trans ?_ prog s hx
  intro q s' r hr
  rcases q with ⟨i, x'⟩ | bq
  · have hr' : r = s'.onInput i x' := Machine.mem_support_closeEval_pure.mp hr
    rw [hr']
    exact kemStepRel_onInput sampleKey i x' s'
  · change r ∈ (Machine.closeEval
      (ProbOracleComp.sample (s'.onBackdoor sampleKey bq))).support at hr
    rw [Machine.closeEval_sample] at hr
    exact kemStepRel_onBackdoor sampleKey bq s' hr

/-- Every state reachable from a state satisfying `KEMState.Inv` (in particular, from `fkem`'s
initial state) along any routed execution satisfies `KEMState.Inv`. -/
theorem fkem_inv_of_mem_support_runFrom {α : Type} (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : KEMProg α) {s : KEMState} (hs : s.Inv sampleKey κ C)
    {x : α × KEMState}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fkem sampleKey).toProtocol κ C)).runFrom prog s)).support) :
    x.2.Inv sampleKey κ C :=
  (kemStepRel_runFrom sampleKey κ C prog s hx).inv_step κ C hs

/-- Once receiver `0`'s public key `pk` is registered, it remains immutable across arbitrary
subsequent executions of `corruptRouter C (fkem sampleKey)`. -/
theorem fkem_pk_preserved {α : Type} (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : KEMProg α) {s : KEMState} {pk : List Bool}
    (hpk : s.pk = some pk) {x : α × KEMState}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fkem sampleKey).toProtocol κ C)).runFrom prog s)).support) :
    x.2.pk = some pk :=
  (kemStepRel_runFrom sampleKey κ C prog s hx).pk_mono pk hpk

/-- Once a `(ciphertext, key)` pair `(c, k)` is recorded in `fkem.table`, it remains immutable
across arbitrary subsequent executions of `corruptRouter C (fkem sampleKey)`. -/
theorem fkem_table_preserved {α : Type} (sampleKey : ℕ → ProbComp (List Bool)) (κ : ℕ)
    (C : Finset (Fin 2)) (prog : KEMProg α) {s : KEMState} {c k : List Bool}
    (hl : s.table.lookup c = some k) {x : α × KEMState}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fkem sampleKey).toProtocol κ C)).runFrom prog s)).support) :
    x.2.table.lookup c = some k :=
  (kemStepRel_runFrom sampleKey κ C prog s hx).table_mono c k hl

/-- Under `fkemUniform keyLen`, every key recorded in `table` at a reachable state has exact length
`keyLen κ`. -/
theorem fkemUniform_table_key_length (keyLen : ℕ → ℕ) {κ : ℕ} {C : Finset (Fin 2)} {s : KEMState}
    (hinv : s.Inv (fun n => BitString.uniformBits (keyLen n)) κ C) {c k : List Bool}
    (hl : s.table.lookup c = some k) : k.length = keyLen κ := by
  have hk := hinv.table_support c k hl
  rw [BitString.eval_uniformBits] at hk
  exact BitString.length_of_mem_support_uniformList hk

/-! ### Agreement, uniformity, and backdoor reply independence -/

/-- Exact distribution of an honest-receiver matching-key `deliverEncap` on a fresh handle `c`:
draws `k ← sampleKey s.secParam`, ignores `kAdv`, records `(c, k)` in `table`, and sets
`ready1 := some (c, k)`. -/
theorem fkem_deliverEncap_honest_eval (sampleKey : ℕ → ProbComp (List Bool)) {s : KEMState}
    {pk c : List Bool} (hHon : s.receiverCorrupt = false) (hpk : s.pk = some pk)
    (hpend : s.pending1 = some pk) (hFresh : s.table.lookup c = none) (kAdv : List Bool) :
    (s.onBackdoor sampleKey (.deliverEncap c kAdv)).eval =
      (sampleKey s.secParam).eval.map fun k =>
        (.ack, { s with pending1 := none, ready1 := some (c, k), table := (c, k) :: s.table }) := by
  simp only [KEMState.onBackdoor, hpend, hHon, Bool.not_false, hpk, beq_self_eq_true,
    Bool.and_self, ↓reduceIte, hFresh, Option.isSome_none, Bool.false_eq_true,
    ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- Under `fkemUniform keyLen`, the session key delivered to sender `1` by an honest-receiver
matching-key `deliverEncap` on a fresh handle `c` is distributed exactly as
`BitString.uniformList (keyLen s.secParam)`, independent of `c`, `kAdv`, and prior `table`. -/
theorem fkemUniform_honest_key_uniform (keyLen : ℕ → ℕ) {s : KEMState} {pk c : List Bool}
    (hHon : s.receiverCorrupt = false) (hpk : s.pk = some pk)
    (hpend : s.pending1 = some pk) (hFresh : s.table.lookup c = none) (kAdv : List Bool) :
    ((s.onBackdoor (fun n => BitString.uniformBits (keyLen n)) (.deliverEncap c kAdv)).eval).map
      (fun r => (r.2.onInput 1 .poll).1) =
      (BitString.uniformList (keyLen s.secParam)).map fun k => some (.encapped c k) := by
  uc_norm [fkem_deliverEncap_honest_eval _ hHon hpk hpend hFresh kAdv,
    BitString.eval_uniformBits]

/-- **Honest encapsulation/decapsulation agreement:** when receiver `0` is honest, an honest-key
`deliverEncap c kAdv` on fresh handle `c` binds `c ↦ k` in `table` and outputs `(c, k)` on sender
`1`'s `poll`; along any subsequent routed execution reaching `x.2` with free receiver slots,
`readPending0` hides `c` as `decapRecorded`, and receiver `0`'s `decap c` → `deliverDecap
kFallback` → `poll` recovers `some (.key (some k))` for every `kAdv` and `kFallback`. -/
theorem fkem_honest_encap_decap_agreement {α : Type} (sampleKey : ℕ → ProbComp (List Bool))
    (κ : ℕ) (C : Finset (Fin 2)) {s : KEMState} {pk c : List Bool}
    (hHon : s.receiverCorrupt = false) (hpk : s.pk = some pk)
    (hpend : s.pending1 = some pk) (hFresh : s.table.lookup c = none)
    (kAdv : List Bool) {r₁ : KEMBackR × KEMState}
    (hr₁ : r₁ ∈ (s.onBackdoor sampleKey (.deliverEncap c kAdv)).eval.support)
    (prog : KEMProg α) {x : α × KEMState}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fkem sampleKey).toProtocol κ C)).runFrom prog r₁.2)).support)
    (hP0 : x.2.pending0 = none) (hR0 : x.2.ready0 = none) (kFallback : Option (List Bool)) :
    ∃ k ∈ (sampleKey s.secParam).eval.support,
      (r₁.2.onInput 1 .poll).1 = some (.encapped c k) ∧
      let sDec := (x.2.onInput 0 (.decap c)).2
      (sDec.onBackdoor sampleKey .readPending0).eval =
        PMF.pure (.pending0 (some .decapRecorded), sDec) ∧
      (sDec.onBackdoor sampleKey (.deliverDecap kFallback)).eval.map
        (fun r => (r.2.onInput 0 .poll).1) = PMF.pure (some (.key (some k))) := by
  rw [fkem_deliverEncap_honest_eval sampleKey hHon hpk hpend hFresh kAdv,
    PMF.mem_support_map_iff] at hr₁
  obtain ⟨k, hk, rfl⟩ := hr₁
  have hrel := kemStepRel_runFrom sampleKey κ C prog _ hx
  have hlook1 : (((c, k) :: s.table).lookup c) = some k := by
    simp only [List.lookup_cons, beq_self_eq_true]
  have hlook2 : x.2.table.lookup c = some k := hrel.table_mono c k hlook1
  have hpk2 : x.2.pk = some pk := hrel.pk_mono pk hpk
  have hhon2 : x.2.receiverCorrupt = false := hrel.corrupt_eq.trans hHon
  refine ⟨k, hk, rfl, ?_, ?_⟩
  · simp only [KEMState.onInput, ↓reduceIte, hpk2, Option.isSome_some, hP0, Option.isNone_none,
      hR0, Bool.and_self, KEMState.onBackdoor, hhon2, Bool.not_false, hlook2, ProbComp.eval_pure]
  · simp only [KEMState.onInput, ↓reduceIte, hpk2, Option.isSome_some, hP0, Option.isNone_none,
      hR0, Bool.and_self, KEMState.onBackdoor, hhon2, Bool.not_false, hlook2, ProbComp.eval_pure,
      PMF.pure_map, KEMReady0.resolve]

/-- **Single-call backdoor reply independence:** for any single `q : KEMBackQ`, any two states
agreeing on `receiverCorrupt`, `pending0`, `pending1`, and recorded handle presence (even if they
differ arbitrarily on stored session keys in `table` and `ready1`) produce identical immediate
`Prod.fst` backdoor reply distributions. This covers single-call `KEMBackQ` backdoor replies only;
it does not cover routed party-input replies (such as `.inl (1, .poll)` via `routeNet` when
`C = {1}`, where `KEMState.onInput` returns the pending `.encapped c k` including `k`) or
multi-step transcripts. -/
theorem fkem_onBackdoor_reply_indep_of_keys (sampleKey : ℕ → ProbComp (List Bool))
    {s₁ s₂ : KEMState} (hcor : s₁.receiverCorrupt = s₂.receiverCorrupt)
    (hp0 : s₁.pending0 = s₂.pending0) (hp1 : s₁.pending1 = s₂.pending1)
    (htbl : ∀ c, (s₁.table.lookup c).isSome = (s₂.table.lookup c).isSome) (q : KEMBackQ) :
    (s₁.onBackdoor sampleKey q).eval.map Prod.fst =
      (s₂.onBackdoor sampleKey q).eval.map Prod.fst := by
  have hfst (s : KEMState) : match q with
      | .readPending0 | .readPending1 => True
      | _ => (s.onBackdoor sampleKey q).eval.map Prod.fst = PMF.pure .ack := by
    cases q <;> try trivial
    · dsimp only [KEMState.onBackdoor]
      split_ifs <;> uc_norm
    · dsimp only [KEMState.onBackdoor]
      cases s.pending1 <;> dsimp only <;> (try split_ifs) <;> uc_norm [PMF.bind_const]
    · dsimp only [KEMState.onBackdoor]
      rcases s.pending0 with _ | (_ | _) <;> uc_norm
  cases q with
  | readPending0 =>
    dsimp only [KEMState.onBackdoor]
    rw [hp0]
    rcases s₂.pending0 with _ | (_ | c) <;> try uc_norm
    dsimp only
    rw [hcor, htbl c]
    split_ifs <;> uc_norm
  | readPending1 => simp only [KEMState.onBackdoor, hp1, ProbComp.eval_pure, PMF.pure_map]
  | deliverKeyGen _ | deliverEncap _ _ | deliverDecap _ => exact (hfst s₁).trans (hfst s₂).symm

end Cslib.Crypto.Protocols.UC
