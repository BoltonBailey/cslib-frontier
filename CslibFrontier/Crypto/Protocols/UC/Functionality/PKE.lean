/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.FirstWriteTable
public import CslibFrontier.Crypto.Protocols.UC.PortCodec

/-!
# Ideal UC Public-Key Encryption Functionality

This module defines `fpke`, a `cslib-frontier` single-session, pull-port variant of the plain
(unauthenticated) ideal two-party public-key encryption functionality $\mathcal{F}_{\mathrm{pke}}$,
together with its total binary word-port codecs for `Cslib.Crypto.Protocols.UC.Computational`. The
UC framework and delayed-output conventions follow [Canetti2020] (Section 7.2, p. 28:74), which
points elsewhere for encryption; for the closest plain-$\mathcal{F}_{\mathrm{pke}}$ source
comparison, see Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security
Analysis* (J. Cryptol. 24(1), 2011; full manuscript Appendix B.2, Figure 14). No equivalence or
negligible-gap theorem between `fpke` and Canetti–Herzog Figure 14 is proved here.

Party `0 : Fin 2` is the decryptor (key owner) and party `1 : Fin 2` is the encryptor. Party `1`
supplies its own target public key on every request (there is no authenticated public-key
directory). Because `Cslib.Crypto.Protocols.UC.Execution` is pull-based
(`IdealFunctionality.onInput` returns synchronously without activating the simulator), both `fpke`
and `pkeProtocol` use pull-based delayed output delivery: party `0` submits `PKEInput.keyGen` or
`PKEInput.decrypt c` and reads delivered outputs via `PKEInput.poll`, while party `1` submits
`PKEInput.encrypt pk m` and reads ciphertexts via `PKEInput.poll`. Each role has one pending slot
(new inputs while pending are ignored), `poll` is nonconsuming, and later deliveries replace the
previous ready output. Invalid messages (`validMsg κ m = false`) are ignored rather than returning
an error (unlike Figure 14). This keeps `fpke` scheme-independent, parameterized only by message
validity `validMsg` and leakage function `dummy`. Static corruptions (`0 ∈ C`) are captured in
`PKEState.decryptorCorrupt` at `init κ C`.

## Functionality box (textbook style)

```text
+-----------------------------------------------------------------------------------------+
| Ideal Functionality fpke (validMsg : N -> List Bool -> Bool,                            |
|                           dummy : N -> List Bool -> List Bool)                          |
|   Special case: fpkeWord accepts all bit strings; dummy _ m = List.replicate |m| false. |
| Parties: 0 (decryptor / key owner), 1 (encryptor).                                      |
| Init:    secParam := kappa, decryptorCorrupt := (0 in C), pk := none,                   |
|          pending0/ready0/pending1/ready1 := none, table := [].                          |
+-----------------------------------------------------------------------------------------+
| Party 0 (decryptor):                                                                    |
|   keyGen:    if pk = none and pending0 = none, set pending0 := some .keyGen; -> none.   |
|   decrypt c: if pk is some _ and pending0 = none, set pending0 := some (.decrypt c);    |
|              -> none.                                                                   |
|   poll:      non-consuming read of ready0:                                              |
|                none              -> none                                                |
|                publicKey pk'     -> some (.publicKey pk')                               |
|                decryptTable c    -> some (.plaintext (table.lookup c))  [poll-time]     |
|                plaintext m?      -> some (.plaintext m?)                                |
| Party 1 (encryptor):                                                                    |
|   encrypt pk' m: if pending1 = none and validMsg kappa m = true,                        |
|                    set pending1 := some (pk', m); -> none.  (Invalid m ignored.)        |
|   poll:          return ready1.  (Non-consuming poll.)                                  |
|   (Cross-role party inputs are no-ops returning none.)                                  |
+-----------------------------------------------------------------------------------------+
| Backdoor -- PKEBackQ:                                                                   |
|   readPending0:   returns pending0, masking (.decrypt c) as .decryptRecorded when       |
|                   !decryptorCorrupt and (table.lookup c).isSome.                        |
|   readPending1:   returns pending1, masking m as (dummy kappa m) when                   |
|                   !decryptorCorrupt and pk = some pk'; else reveals (pk', m).           |
|   deliverKeyGen pk': if pk = none and pending0 = some .keyGen,                          |
|       set pk := some pk', pending0 := none, ready0 := some (.publicKey pk'); -> ack.    |
|   deliverEncrypt c: if pending1 = some (pk', m), clear pending1,                        |
|       set ready1 := some (.ciphertext c); if !decryptorCorrupt and pk = some pk',       |
|       insert (c, m) into table via insertTableIfAbsent (first-write-wins); -> ack.      |
|   deliverDecrypt m?: if pending0 = some (.decrypt c), clear pending0, set ready0 :=     |
|       some (if !decryptorCorrupt and (table.lookup c).isSome                            |
|             then .decryptTable c else .plaintext m?); -> ack.                           |
+-----------------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* **Single pending and ready slots with non-consuming `poll`**: each party has one pending slot
  (`pending0`, `pending1`) and one ready slot (`ready0`, `ready1`); overlapping submissions while
  pending and invalid messages (`validMsg κ m = false`) are silently ignored, `poll` is
  non-consuming, and later deliveries overwrite the previous ready output.
* **Poll-time `table` lookup (`PKEReady0.decryptTable`)**: on `deliverDecrypt` for a recorded
  honest-owner ciphertext `c`, `fpke` stores `PKEReady0.decryptTable c` and resolves
  `table.lookup c` at `poll` time, keeping `onBackdoor .deliverDecrypt` state growth `O(1)` beyond
  `c` (matching the additive state-growth obligation of `IdealFunctionality.PPTCertificate`; a
  strict-PPT certificate `fpke_isPPT` is proved in
  `CslibFrontier.Crypto.Protocols.UC.Constructions.UCPKE.Certificates`).
* **Per-request pull backdoor vs. registered algorithms**: instead of Canetti–Herzog Figure 14's
  push-model algorithm registration, the backdoor polls `readPending0`/`readPending1` and answers
  each request individually via `deliverKeyGen`/`deliverEncrypt`/`deliverDecrypt`. Delivery is
  adversary-scheduled (no built-in liveness).

## Observable differences from Canetti–Herzog (Appendix B.2, Figure 14)

* **First-write-wins collision rule**: if the backdoor delivers the same ciphertext `c` for two
  distinct honest-key encryptions, `fpke` retains and returns the first plaintext via
  `insertTableIfAbsent` (unlike Canetti–Herzog Figure 14, which outputs an ambiguity error when
  multiple distinct messages correspond to `c`).
* **Recording conditions and current-key predicates**: `fpke` records `(c, m)` in `table` only for
  encryptions under an honest owner (`0 ∉ C`) matching the currently registered public key
  (`s.pk == some pk'`), whereas Figure 14 records `(m, c)` for every valid encryption. Before key
  registration, on a wrong key, or for a corrupt owner (`0 ∈ C`), `readPending1` reveals `(pk', m)`
  and nothing is recorded in `table`. Under an honest owner and matching registered key,
  `readPending1` reveals `(pk', dummy s.secParam m)`. These predicates inspect the *current* `s.pk`
  at read and delivery time rather than freezing a classification on submission (an arbitrary
  backdoor may read a pending message before registration and deliver its ciphertext after
  registering a matching key). Generic `fpke validMsg dummy` makes no length-only leakage promise;
  `fpkeWord` specializes `validMsg` to accept all bit strings and `dummy` to leak only `m.length`.
* **Per-request backdoor powers**: for an honest owner's recorded ciphertext, `readPending0`
  returns `decryptRecorded` (hiding both ciphertext and plaintext), `deliverDecrypt` ignores its
  supplied answer, and `poll` defers table lookup via `PKEReady0.decryptTable c`. On unrecorded
  decryption misses (or when `0 ∈ C`), the backdoor sees `c` and may supply an arbitrary answer
  (`none` or `some m`, not forced to match across repeated calls), whereas the canonical simulator
  `pkeSim` decrypts misses with its saved secret key. The zero call budget below counts
  deterministic oracle calls, not constant running time for `table` lookup.
* **Corrupt-encryptor (`C = {1}`) masking and recording**: `fpke` records only
  `decryptorCorrupt := (0 ∈ C)` and ignores whether `1 ∈ C`. Consequently, when `C = {1}`
  (`0 ∉ C`, `1 ∈ C`), encryptions submitted through party `1`'s corrupted port under the registered
  key `s.pk = some pk'` are still masked as `dummy s.secParam m` on `readPending1` and recorded in
  `table`. This matches `pkeProtocol E`'s sealed-coin black-box port corruption model for party `1`
  (where party `1`'s encryption coins are not exposed to the adversary).

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. Typed statements about
`fpke` or `fpkeWord` (such as `fpke_isBounded`, `fpke_polyBounded`, or state-transition lemmas)
depend only on `fpke` and `insertTableIfAbsent` (`FirstWriteTable.lean`) below. Word-level
statements on the unrouted functionality ports depend on `pkePartyPort` and `pkeBackPort`, while
`pkeIdealNetPort` enters when the backdoor is combined with corruption routing (for example in
`pkeSim_isPPT` and `pkeTargetProfile`). Computational realization theorems in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCPKE/Realize.lean` additionally depend on
simulator-independent `pkeSourceProfile` (source-side `Computational.ExecCap` on `pkeProtocol E`
when `0 ∉ C`) and uncapped `pkeTargetProfile` (`#10521`) or, for `OutputBounded` schemes (such as
Cramer-Shoup over `schnorrDecodableGroups`), matched `Profile.execCut` profiles in
`Computational.BoundedEmulation` (`boundedEmulation_pkeProtocol_of_outputBounded`,
`boundedEmulation_cramerShoup`), together with each theorem's hardness premise
(`Encryption.INDCCA2On`, `Encryption.WordINDCCA2`, or DDH plus collision resistance).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PKEInput`, `Cslib.Crypto.Protocols.UC.PKEOutput`,
  `Cslib.Crypto.Protocols.UC.PKENetQ`, `Cslib.Crypto.Protocols.UC.PKEPending0`,
  `Cslib.Crypto.Protocols.UC.PKEReady0`, `Cslib.Crypto.Protocols.UC.PKEBackPending0`,
  `Cslib.Crypto.Protocols.UC.PKEBackQ`, `Cslib.Crypto.Protocols.UC.PKEBackR`,
  `Cslib.Crypto.Protocols.UC.PKEState`: typed interface and state of `fpke`.
* `Cslib.Crypto.Protocols.UC.PKEState.input`, `Cslib.Crypto.Protocols.UC.PKEState.backdoor`: typed
  party-input and backdoor transitions of `fpke`.
* `Cslib.Crypto.Protocols.UC.fpke`, `Cslib.Crypto.Protocols.UC.fpkeWord`: scheme-independent ideal
  public-key encryption functionality and its bit-string specialization.
* `Cslib.Crypto.Protocols.UC.pkeInputPort`, `Cslib.Crypto.Protocols.UC.pkePartyPort`,
  `Cslib.Crypto.Protocols.UC.pkeNetPort`, `Cslib.Crypto.Protocols.UC.pkeRealNetPort`,
  `Cslib.Crypto.Protocols.UC.pkeBackPort`, `Cslib.Crypto.Protocols.UC.pkeIdealNetPort`: total
  binary word ports.

## Main results

* `Cslib.Crypto.Protocols.UC.fpke_isBounded`, `Cslib.Crypto.Protocols.UC.fpke_polyBounded`: zero
  oracle call budget for `fpke`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 7.2 (p. 28:74), for the UC
  framework and delayed-output conventions.
* Ran Canetti and Jonathan Herzog, *Universally Composable Symbolic Security Analysis*,
  J. Cryptol. 24(1):83–147, 2011 (full manuscript, Appendix B.2, Figure 14), for the plain
  $\mathcal{F}_{\mathrm{pke}}$ comparison.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial Turing.MultiTapeTM

/-! ### Interface and state types -/

/-- Party inputs to `fpke` and `pkeProtocol`: party `0` (decryptor) submits `keyGen`, `decrypt c`,
and `poll`; party `1` (encryptor) submits `encrypt pk m` and `poll`. -/
inductive PKEInput : Type
  | keyGen | encrypt (pk m : List Bool) | decrypt (c : List Bool) | poll
  deriving DecidableEq, Repr

/-- Party outputs of `fpke` and `pkeProtocol`. `plaintext none` distinguishes decryption rejection
from `plaintext (some [])` (valid decryption of the empty bit string). -/
inductive PKEOutput : Type
  | publicKey (pk : List Bool) | ciphertext (c : List Bool) | plaintext (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Network delivery-scheduling queries for `pkeProtocol` (zero leakage: reply type is `Unit`). -/
inductive PKENetQ : Type
  | deliver0 | deliver1
  deriving DecidableEq, Repr

/-- Pending request slot for decryptor `0` in `fpke`. -/
inductive PKEPending0 : Type
  | keyGen | decrypt (c : List Bool)
  deriving DecidableEq, Repr

/-- Ready output slot for decryptor `0` in `fpke`. Deferring recorded-ciphertext lookup via
`decryptTable c` keeps `onBackdoor .deliverDecrypt` state growth independent of `table`. -/
inductive PKEReady0 : Type
  | publicKey (pk : List Bool) | decryptTable (c : List Bool) | plaintext (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Backdoor view of decryptor `0`'s pending slot: `decryptRecorded` hides recorded ciphertexts
from the simulator when decryptor `0` is honest. -/
inductive PKEBackPending0 : Type
  | keyGen | decrypt (c : List Bool) | decryptRecorded
  deriving DecidableEq, Repr

/-- Backdoor queries to `fpke`. -/
inductive PKEBackQ : Type
  | readPending0 | readPending1 | deliverKeyGen (pk : List Bool)
  | deliverEncrypt (c : List Bool) | deliverDecrypt (m? : Option (List Bool))
  deriving DecidableEq, Repr

/-- Backdoor replies from `fpke`. -/
inductive PKEBackR : Type
  | pending0 (p : Option PKEBackPending0) | pending1 (p : Option (List Bool × List Bool)) | ack
  deriving DecidableEq, Repr

/-- Private state of `fpke`. Captures `secParam` and `decryptorCorrupt := decide ((0 : Fin 2) ∈ C)`
at `init κ C`. -/
structure PKEState : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Whether decryptor `0 : Fin 2` belongs to the static corruption set `C`. -/
  decryptorCorrupt : Bool
  /-- Delivered public key of party `0`, once key generation completes. -/
  pk : Option (List Bool) := none
  /-- Pending request submitted by decryptor `0` awaiting delivery. -/
  pending0 : Option PKEPending0 := none
  /-- Last delivered output ready for decryptor `0` to retrieve via `poll`. -/
  ready0 : Option PKEReady0 := none
  /-- Pending encryption request `(pk', m)` submitted by encryptor `1` awaiting delivery. -/
  pending1 : Option (List Bool × List Bool) := none
  /-- Last delivered output ready for encryptor `1` to retrieve via `poll`. -/
  ready1 : Option PKEOutput := none
  /-- Table mapping honest-key ciphertexts to their plaintexts (first-write-wins). -/
  table : List (List Bool × List Bool) := []
  deriving DecidableEq, Repr

/-! ### Ideal public-key encryption functionality `fpke` -/

/-- Typed party-input transition of `fpke validMsg dummy`: decryptor `0` submits `keyGen` and
`decrypt c` into its pending slot and polls `ready0` (resolving `PKEReady0.decryptTable c` against
`table` at poll time); encryptor `1` submits valid `encrypt pk' m` requests and polls `ready1`.
Cross-role inputs and submissions while a request is pending leave the state unchanged. -/
def PKEState.input (validMsg : ℕ → List Bool → Bool) (i : Fin 2) (x : PKEInput) (s : PKEState) :
    Option PKEOutput × PKEState :=
  if i = 0 then
    match x with
    | .keyGen =>
      if s.pk.isNone && s.pending0.isNone then (none, { s with pending0 := some .keyGen })
      else (none, s)
    | .decrypt c =>
      if s.pk.isSome && s.pending0.isNone then (none, { s with pending0 := some (.decrypt c) })
      else (none, s)
    | .poll =>
      match s.ready0 with
      | none => (none, s)
      | some (.publicKey pk) => (some (.publicKey pk), s)
      | some (.decryptTable c) => (some (.plaintext (s.table.lookup c)), s)
      | some (.plaintext m?) => (some (.plaintext m?), s)
    | .encrypt _ _ => (none, s)
  else
    match x with
    | .encrypt pk' m =>
      if s.pending1.isNone && validMsg s.secParam m then
        (none, { s with pending1 := some (pk', m) })
      else (none, s)
    | .poll => (s.ready1, s)
    | _ => (none, s)

/-- Typed backdoor transition of `fpke validMsg dummy`: `readPending0` and `readPending1` report
the pending slots (masking recorded ciphertexts as `decryptRecorded` and honest-key plaintexts
through `dummy` when decryptor `0` is honest), and `deliverKeyGen`, `deliverEncrypt` and
`deliverDecrypt` complete the pending request, recording honest-key ciphertexts in `table` via
`insertTableIfAbsent`. -/
def PKEState.backdoor (dummy : ℕ → List Bool → List Bool) (q : PKEBackQ) (s : PKEState) :
    PKEBackR × PKEState :=
  match q with
  | .readPending0 =>
    match s.pending0 with
    | none => (.pending0 none, s)
    | some .keyGen => (.pending0 (some .keyGen), s)
    | some (.decrypt c) =>
      if !s.decryptorCorrupt && (s.table.lookup c).isSome then
        (.pending0 (some .decryptRecorded), s)
      else (.pending0 (some (.decrypt c)), s)
  | .readPending1 =>
    match s.pending1 with
    | none => (.pending1 none, s)
    | some (pk', m) =>
      if !s.decryptorCorrupt && s.pk == some pk' then
        (.pending1 (some (pk', dummy s.secParam m)), s)
      else (.pending1 (some (pk', m)), s)
  | .deliverKeyGen pk =>
    if s.pk.isNone && s.pending0 == some .keyGen then
      (.ack, { s with pk := some pk, pending0 := none, ready0 := some (.publicKey pk) })
    else (.ack, s)
  | .deliverEncrypt c =>
    match s.pending1 with
    | none => (.ack, s)
    | some (pk', m) =>
      let tbl' := if !s.decryptorCorrupt && s.pk == some pk'
                  then insertTableIfAbsent s.table c m else s.table
      (.ack, { s with pending1 := none, ready1 := some (.ciphertext c), table := tbl' })
  | .deliverDecrypt m? =>
    match s.pending0 with
    | some (.decrypt c) =>
      let r0' := if !s.decryptorCorrupt && (s.table.lookup c).isSome
                 then PKEReady0.decryptTable c else PKEReady0.plaintext m?
      (.ack, { s with pending0 := none, ready0 := some r0' })
    | _ => (.ack, s)

/-- `cslib-frontier` single-session, pull-port variant of the plain ideal two-party public-key
encryption functionality $\mathcal{F}_{\mathrm{pke}}$ (UC delayed-output conventions:
[Canetti2020], Section 7.2, p. 28:74; observable differences from Canetti–Herzog, Appendix B.2,
Figure 14 are documented in the module docstring), parameterized by `validMsg` and leakage
function `dummy`. Its transitions are `PKEState.input` and `PKEState.backdoor`. -/
def fpke (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool) :
    IdealFunctionality 2 PKEInput PKEOutput PKEBackQ PKEBackR where
  State := PKEState
  init κ C := pure { secParam := κ, decryptorCorrupt := decide ((0 : Fin 2) ∈ C) }
  onInput i x s := pure (PKEState.input validMsg i x s)
  onBackdoor q s := pure (PKEState.backdoor dummy q s)

/-- Canonical bit-string `F_pke` accepting all bit strings and leaking only message length via
`List.replicate m.length false`. -/
abbrev fpkeWord : IdealFunctionality 2 PKEInput PKEOutput PKEBackQ PKEBackR :=
  fpke (fun _ _ => true) (fun _ m => List.replicate m.length false)

/-! ### Call budgets -/

/-- `fpke` is purely deterministic and makes zero oracle calls per activation. -/
theorem fpke_isBounded (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool)
    (κ : ℕ) (C : Finset (Fin 2)) : ((fpke validMsg dummy).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;>
    exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ 0)

/-- `fpke` has polynomial call budget `0`. -/
theorem fpke_polyBounded (validMsg : ℕ → List Bool → Bool) (dummy : ℕ → List Bool → List Bool) :
    (fpke validMsg dummy).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fpke_isBounded validMsg dummy κ C

/-! ### Total `WordPort` codecs -/

/-- Equivalence presenting `PKENetQ` as `Bool`. -/
port_equiv pkeNetQEquiv : PKENetQ ≃ Bool where
  | .deliver0 <=> false
  | .deliver1 <=> true

/-- Right-nested sum encoding of `PKEInput` in constructor order. -/
dec_inductive encPKEInput decPKEInput pkeInputEquiv : PKEInput where
  | keyGen
  | encrypt : Decoder.bits, Decoder.bits
  | decrypt : Decoder.bits
  | poll

/-- Right-nested sum encoding of `PKEOutput` in constructor order. -/
dec_inductive encPKEOutput decPKEOutput pkeOutputEquiv : PKEOutput where
  | publicKey : Decoder.bits
  | ciphertext : Decoder.bits
  | plaintext : (Decoder.option Decoder.bits)

/-- Right-nested sum encoding of `PKEBackPending0` in constructor order. -/
dec_inductive encPKEBackPending0 decPKEBackPending0 pkeBackPending0Equiv : PKEBackPending0 where
  | keyGen
  | decrypt : Decoder.bits
  | decryptRecorded

/-- Right-nested sum encoding of `PKEBackQ` in constructor order. -/
dec_inductive encPKEBackQ decPKEBackQ pkeBackQEquiv : PKEBackQ where
  | readPending0
  | readPending1
  | deliverKeyGen : Decoder.bits
  | deliverEncrypt : Decoder.bits
  | deliverDecrypt : (Decoder.option Decoder.bits)

/-- Right-nested sum encoding of `PKEBackR` in constructor order. -/
dec_inductive encPKEBackR decPKEBackR pkeBackREquiv : PKEBackR where
  | pending0 : (Decoder.option decPKEBackPending0)
  | pending1 : (Decoder.option (Decoder.bits.pair Decoder.bits))
  | ack

/-- Total binary word port for individual `PKEInput` / `PKEOutput` messages. An input is coded as
a value of `Unit ⊕ (List Bool × List Bool) ⊕ List Bool ⊕ Unit` (key generation, encryption,
decryption, poll) and an output as a value of `List Bool ⊕ List Bool ⊕ Option (List Bool)` (public
key, ciphertext, plaintext). -/
def pkeInputPort : WordPort PKEInput PKEOutput := .ofDecoder decPKEInput decPKEOutput

/-- Total binary word port for two-party `PKEInput` / `Option PKEOutput` party ports. -/
abbrev pkePartyPort : WordPort (Fin 2 × PKEInput) (Option PKEOutput) :=
  WordPort.party pkeInputPort

/-- Total binary word port for `pkeProtocol`'s delivery-scheduling network queries. -/
def pkeNetPort : WordPort PKENetQ Unit :=
  .ofDecoder (Decoder.bool.mapEquiv pkeNetQEquiv) .unit

/-- Routed real network word port combining corrupted party inputs and delivery queries. -/
def pkeRealNetPort : WordPort (RoutedNetQ 2 PKEInput PKENetQ) (RoutedNetR PKEOutput Unit) :=
  WordPort.sum pkePartyPort pkeNetPort

/-- Total binary word port for `fpke`'s backdoor interface. -/
def pkeBackPort : WordPort PKEBackQ PKEBackR := .ofDecoder decPKEBackQ decPKEBackR

/-- Routed ideal network word port combining corrupted party inputs and `fpke` backdoor queries. -/
def pkeIdealNetPort : WordPort (RoutedNetQ 2 PKEInput PKEBackQ) (RoutedNetR PKEOutput PKEBackR) :=
  WordPort.sum pkePartyPort pkeBackPort

end Cslib.Crypto.Protocols.UC
