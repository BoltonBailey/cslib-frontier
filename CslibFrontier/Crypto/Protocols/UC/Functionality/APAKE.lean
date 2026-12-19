/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.PAKE
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Tactic.SuppCases

/-!
# Ideal UC Augmented Password-Authenticated Key Exchange Functionality

This module defines the two-party ideal augmented (asymmetric) password-authenticated key exchange
(aPAKE) functionality `fapake` and its uniform bit-string specialization `fapakeUniform` with
explicit key-confirmation / abort semantics in `cslib-frontier`'s call-bounded, pull-based,
static-corruption UC port model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`). Party
`0 : Fin 2` is the server (holding per-user password files) and party `1 : Fin 2` is the client
(holding the raw password on `clientSession`).

This is an original library construction adapting the UC aPAKE idealizations of Gentry, MacKenzie,
and Ramzan (EUROCRYPT 2006, locator not verified), Jarecki, Krawczyk, and Xu (EUROCRYPT 2018,
locator not verified), Lyu, Liu, and Han (IACR ePrint 2024/1400, locator not verified), and Vos,
Jarecki, Wood, Yun, Myers, and Sierra (IACR ePrint 2025/1343, locator not verified), together with
the explicit key-confirmation / abort semantics of `OQUAKE+` and `CPaceOQUAKE+` (`#18075`), to this
library's pull-based port model; it is not a literal transcription of a published box. Key
departures from textbook push-based UC boxes:

* *Pull-based discovery and polling (`listFiles`, `listSessions`, `readFile`, `readSession`,
  `poll`).* Parties submit inputs synchronously and poll `poll sid` for `APAKEOutput.key k` or
  `APAKEOutput.abort`; the adversary discovers registered users and active sessions in insertion
  order (updated in place via `upsertAssoc`) without learning passwords or keys.
* *Registration across static corruption sets (`storePwdFile`).* Either honest party may call
  `storePwdFile uid pw` (write-once per `uid`), storing `{ password := pw, compromised :=
  s.serverCorrupt }`. Under `C = {0}` (corrupted server, the primary aPAKE threat model), honest
  client `1` still registers `uid` and the server's file is marked `compromised := true`
  immediately, unlocking `offlineTestPwd`/`impersonate` without exposing `pw`.
* *Environment-gated vs. corruption-gated file compromise (`compromiseFile`, `stealPwdFile`).*
  Backdoor `stealPwdFile uid` is gated strictly on `s.serverCorrupt = true` (a no-op when `0 ∉ C`,
  preventing an unrestricted simulator from silently compromising an honest server). Per-user
  post-registration breach on an honest server is authorized solely by the environment via server
  input `compromiseFile uid`, and stealing/compromising `uid₁` never affects `uid₂ ≠ uid₁`.
* *Explicit key confirmation / abort (`newKey`, `abort`).* `newKey` outputs `APAKEOutput.abort` on
  `interrupted` or unmatched/mismatched `fresh` sessions, and backdoor `abort sid p` lets a
  simulator abort an uncompleted session without burning an online `testPwd` guess. Call budgets
  count oracle/coin calls only, not local Turing-machine runtime.

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------------------+
| fapake (sampleKey : N -> ProbComp Key)  [Server 0, Client 1 : Fin 2]                        |
| Init(kappa, C): latch C; files := []; sessions := [].                                       |
| Party i (i not in C):                                                                       |
|   storePwdFile uid pw (write-once; compromised := serverCorrupt); poll sid;                 |
|   Server 0: compromiseFile uid (env-driven breach); serverSession sid uid (uid registered); |
|   Client 1: clientSession sid uid pw (write-once).                                          |
| Backdoor: listFiles / listSessions / readFile / readSession (metadata, in-place order);     |
|   stealPwdFile uid (iff serverCorrupt); offlineTestPwd uid pwG (iff uid compromised);       |
|   testPwd sid p pwG (<=1 online guess/fresh); abort sid p (deliver abort if pending);       |
|   impersonate sid uid (iff uid compromised & client (1,sid) fresh for uid);                 |
|   newKey sid p chosen? (write-once; compromised->chosen/abort; interrupted->abort;          |
|     fresh+honest matching fresh partner->reuse or sample; fresh else->abort).               |
+---------------------------------------------------------------------------------------------+
```
*The Lean definitions below are authoritative; the box above is a reading aid.*

## Scope

Provides `fapake`, `fapakeUniform`, call budgets, unrestricted-backdoor pre-compromise protection
and cross-user compromise isolation, per-`(p, sid)` single-online-guess conservation, `impersonate`
specification and mutual exclusion with `testPwd`, honest registered key agreement (for arbitrary
`compromised : Bool`), mismatch/interrupted abort, and adaptive backdoor password hiding. **UC
realization of `fapake` by `OQUAKE+` and `CPaceOQUAKE+` is not proved here** (`#18075`).

## Main definitions

`APAKEUserId`, `APAKEFileRecord`, `APAKEOutput`, `APAKESessionRecord`, `APAKESessionView`,
`APAKEInput`, `APAKEBackQ`, `APAKEBackR`, `APAKEState`, `APAKEState.ViewEquiv`, `APAKEProg`,
`fapakeOnInput`, `fapakeOnBackdoor`, `fapake`, `fapakeUniform`, `APAKEState.IsUncompromised`,
`APAKEBackQ.isPasswordTest`, `noCompromiseInput` (all in `Cslib.Crypto.Protocols.UC.APAKE`).

## Main results

* `fapake_isBounded`, `fapake_polyBounded`, `fapakeUniform_polyBounded`: call budgets
  (`PolyBounded 1` for `fapakeUniform`).
* `fapakeOnInput_preserves_serverCorrupt`, `fapakeOnBackdoor_preserves_serverCorrupt`: static
  `serverCorrupt` flag preservation across party inputs and backdoor queries.
* `fapake_offlineTestPwd_requires_compromise`,
  `fapake_unrestricted_backdoor_preserves_uncompromised`, `fapake_compromise_isolation`: when
  `s₀.serverCorrupt = false`, all unrestricted backdoor programs (including `stealPwdFile`) and
  non-compromising executions preserve `IsUncompromised uid` and reject `offlineTestPwd` /
  `impersonate`; `compromiseFile uid₁` isolates `uid₂ ≠ uid₁`.
* `fapake_single_online_testPwd_per_party_session`, `fapake_impersonate_spec`,
  `fapake_testPwd_impersonate_mutex`, `fapake_testPwd_blocks_impersonate`: single online `testPwd`
  attempt per `(p, sid)`, `impersonate` match/mismatch transitions, and symmetric mutual exclusion
  of `testPwd` and `impersonate` on `(1, sid)` across routed execution.
* `fapake_honest_registered_key_agreement`, `fapake_honest_mismatch_aborts`,
  `fapake_interrupted_aborts`: honest agreement (regardless of `compromised : Bool`), wrong-password
  abort, and interrupted-session abort even on matching passwords.
* `fapake_backdoor_hides_password`: adaptive backdoor programs excluding `offlineTestPwd`,
  `testPwd`, and `impersonate` have identical output distribution across `ViewEquiv` states.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC ideal functionalities.
* Background context (locator not verified): C. Gentry, P. MacKenzie, and Z. Ramzan
  (EUROCRYPT 2006); S. Jarecki, H. Krawczyk, and J. Xu (`OPAQUE`, EUROCRYPT 2018); Y. Lyu,
  S. Liu, and S. Han, *Efficient Asymmetric PAKE Compiler from KEM and AE* (IACR ePrint 2024/1400);
  J. Vos, S. Jarecki, C. A. Wood, C. Yun, S. Myers, and Y. Sierra, *A Hybrid Asymmetric
  Password-Authenticated Key Exchange in the Random Oracle Model* (IACR ePrint 2025/1343).
-/

public section

namespace Cslib.Crypto.Protocols.UC.APAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc map_upsertAssoc)

/-- Client user / account identifier in `fapake`. -/
structure APAKEUserId : Type where
  /-- Raw user identifier bitstring. -/
  raw : List Bool
  deriving DecidableEq, Repr

/-- Server-side registered password file for `uid` in `fapake`. -/
structure APAKEFileRecord : Type where
  /-- Registered password associated with the account. -/
  password : List Bool
  /-- Whether this file is compromised (via static server corruption or `compromiseFile`). -/
  compromised : Bool := false
  deriving DecidableEq, Repr

/-- Party outputs of `fapake`, capturing explicit key-confirmation / abort semantics. -/
inductive APAKEOutput (Key : Type) : Type
  /-- Confirmed session key output. -/
  | key (k : Key)
  /-- Explicit authentication failure / key-confirmation abort. -/
  | abort
  deriving DecidableEq, Repr

/-- Per-`(party, sid)` record (`password := none` on server `0`, `some pw` on client `1`). -/
structure APAKESessionRecord (Key : Type) : Type where
  /-- Target user identifier for the session. -/
  uid : APAKEUserId
  /-- Client's session password (`some pw` on client `1`, `none` on server `0`). -/
  password : Option (List Bool)
  /-- Current online interference status (`fresh`, `compromised`, or `interrupted`). -/
  status : PAKEStatus := .fresh
  /-- Final delivered outcome once `newKey` or `abort` completes (`none` while pending). -/
  outcome : Option (APAKEOutput Key) := none
  deriving DecidableEq, Repr

/-- Backdoor-visible summary of a session record (exposes `uid`, `status`, and completion only). -/
structure APAKESessionView : Type where
  /-- Target user identifier for the session. -/
  uid : APAKEUserId
  /-- Current interference status of the session. -/
  status : PAKEStatus
  /-- Whether `newKey` or `abort` has already delivered an outcome for this party. -/
  completed : Bool
  deriving DecidableEq, Repr

/-- Project a session record onto its backdoor-visible view, erasing `password` and `outcome`. -/
@[expose] def APAKESessionRecord.toView {Key : Type} (r : APAKESessionRecord Key) :
    APAKESessionView :=
  { uid := r.uid, status := r.status, completed := r.outcome.isSome }

/-- Party inputs to `fapake` (server `0` vs. client `1`). -/
inductive APAKEInput : Type
  /-- Register a write-once password file for `uid` (accepted from any honest party `i ∉ C`, with
  `compromised := s.serverCorrupt` so client registration works under `C = {0}`). -/
  | storePwdFile (uid : APAKEUserId) (pw : List Bool)
  /-- Environment-authorized per-user file compromise on honest server `0`. -/
  | compromiseFile (uid : APAKEUserId)
  /-- Server `0` starts session `sid` for registered user `uid` using the stored password file. -/
  | serverSession (sid : PAKESessionId) (uid : APAKEUserId)
  /-- Client `1` starts session `sid` for user `uid` with password `pw`. -/
  | clientSession (sid : PAKESessionId) (uid : APAKEUserId) (pw : List Bool)
  /-- Party polls for its confirmed outcome (`key` or `abort`) on session `sid`. -/
  | poll (sid : PAKESessionId)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fapake`. -/
inductive APAKEBackQ (Key : Type) : Type
  /-- Discover all registered user files and their compromise flags in insertion order. -/
  | listFiles
  /-- Discover all active sessions and their metadata-only views in insertion order. -/
  | listSessions
  /-- Inspect whether `uid` has a registered file and whether it is compromised (never password). -/
  | readFile (uid : APAKEUserId)
  /-- Inspect `(uid, status, completed)` for `(p, sid)` without revealing password or key. -/
  | readSession (sid : PAKESessionId) (p : Fin 2)
  /-- Mark `uid`'s password file compromised (allowed ONLY when `s.serverCorrupt = true`). -/
  | stealPwdFile (uid : APAKEUserId)
  /-- Offline dictionary test against `uid`'s password file (succeeds only if compromised). -/
  | offlineTestPwd (uid : APAKEUserId) (pwGuess : List Bool)
  /-- Single online password guess against a `fresh`, uncompleted session `(p, sid)`. -/
  | testPwd (sid : PAKESessionId) (p : Fin 2) (pwGuess : List Bool)
  /-- Server-to-client impersonation against a `fresh` client session `(1, sid)` for `uid`. -/
  | impersonate (sid : PAKESessionId) (uid : APAKEUserId)
  /-- Explicitly abort an uncompleted session `(p, sid)` without burning a `testPwd` guess. -/
  | abort (sid : PAKESessionId) (p : Fin 2)
  /-- Complete `(p, sid)` with explicit key-confirmation / abort semantics (write-once). -/
  | newKey (sid : PAKESessionId) (p : Fin 2) (chosenKey : Option Key)
  deriving DecidableEq, Repr

/-- Whether an `APAKEBackQ` query tests a password (`offlineTestPwd`, `testPwd`, or
`impersonate`). All other backdoor queries are independent of stored passwords. -/
@[expose] def APAKEBackQ.isPasswordTest {Key : Type} : APAKEBackQ Key → Bool
  | .offlineTestPwd _ _ | .testPwd _ _ _ | .impersonate _ _ => true
  | _ => false

/-- Backdoor replies of `fapake`. -/
inductive APAKEBackR : Type
  /-- Insertion-ordered `(uid, compromised)` snapshot of registered files (never passwords). -/
  | fileList (files : List (APAKEUserId × Bool))
  /-- Insertion-ordered metadata snapshot of all active sessions (never passwords or keys). -/
  | sessionList (views : List (PAKESessionKey × APAKESessionView))
  /-- Compromise status of a user's password file (`none` if unregistered). -/
  | fileStatus (compromised : Option Bool)
  /-- Session metadata returned by `readSession` (`none` if absent). -/
  | sessionView (view : Option APAKESessionView)
  /-- Outcome of `offlineTestPwd`, `testPwd`, or `impersonate`. -/
  | testResult (matched : Bool)
  /-- Post-step session view returned by `newKey` or `abort` (never reveals the key). -/
  | keyDelivered (view : Option APAKESessionView)
  deriving DecidableEq, Repr

/-- Private state of `fapake`. Updates modify `files` and `sessions` in place via `upsertAssoc` so
insertion order stays deterministic and no duplicate entries accumulate. -/
structure APAKEState (Key : Type) : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Whether server `0` is statically corrupted (`0 ∈ C`). -/
  serverCorrupt : Bool
  /-- Whether client `1` is statically corrupted (`1 ∈ C`). -/
  clientCorrupt : Bool
  /-- Insertion-ordered per-user password file table updated in place via `upsertAssoc`. -/
  files : List (APAKEUserId × APAKEFileRecord) := []
  /-- Insertion-ordered per-`(party, sid)` session table updated in place via `upsertAssoc`. -/
  sessions : List (PAKESessionKey × APAKESessionRecord Key) := []
  deriving DecidableEq, Repr

/-- Whether party `p` is statically corrupted in `s` (`0` = server, `1` = client). -/
@[expose] def APAKEState.isCorrupt {Key : Type} (s : APAKEState Key) (p : Fin 2) : Bool :=
  if p = 0 then s.serverCorrupt else s.clientCorrupt

/-- Look up the current password file for `uid` in `s`. -/
@[expose] def APAKEState.getFile {Key : Type} (s : APAKEState Key) (uid : APAKEUserId) :
    Option APAKEFileRecord :=
  s.files.lookup uid

/-- Update the password file for `uid` in `s` in place via `upsertAssoc`. -/
@[expose] def APAKEState.setFile {Key : Type} (s : APAKEState Key) (uid : APAKEUserId)
    (file : APAKEFileRecord) : APAKEState Key :=
  { s with files := upsertAssoc uid file s.files }

/-- Look up the current session record of `(p, sid)` in `s`. -/
@[expose] def APAKEState.getRecord {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) : Option (APAKESessionRecord Key) :=
  s.sessions.lookup { party := p, sid := sid }

/-- Update `(p, sid)` in `s` to `r` in place via `upsertAssoc`. -/
@[expose] def APAKEState.setRecord {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) (r : APAKESessionRecord Key) : APAKEState Key :=
  { s with sessions := upsertAssoc { party := p, sid := sid } r s.sessions }

/-- Backdoor-visible metadata snapshot of all registered user files (never passwords). -/
@[expose] def APAKEState.fileViews {Key : Type} (s : APAKEState Key) : List (APAKEUserId × Bool) :=
  s.files.map (fun e => (e.1, e.2.compromised))

/-- Backdoor-visible metadata snapshot of all active sessions (never passwords or keys). -/
@[expose] def APAKEState.sessionViews {Key : Type} (s : APAKEState Key) :
    List (PAKESessionKey × APAKESessionView) :=
  s.sessions.map (fun e => (e.1, e.2.toView))

/-- Backdoor-visible view of `(p, sid)` in `s`. -/
@[expose] def APAKEState.getView {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) : Option APAKESessionView :=
  (s.getRecord p sid).map APAKESessionRecord.toView

/-- File compromise status lookup agrees with `fileViews.lookup`. -/
theorem APAKEState.getFile_map_compromised {Key : Type} (s : APAKEState Key) (uid : APAKEUserId) :
    (s.getFile uid).map APAKEFileRecord.compromised = s.fileViews.lookup uid :=
  (List.lookup_map_snd s.files APAKEFileRecord.compromised uid).symm

/-- `getView` is lookup in `sessionViews`. -/
theorem APAKEState.getView_eq_lookup {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) :
    s.getView p sid = s.sessionViews.lookup { party := p, sid := sid } :=
  (List.lookup_map_snd s.sessions APAKESessionRecord.toView { party := p, sid := sid }).symm

/-- `setFile` updates `fileViews` in place via `upsertAssoc`. -/
@[simp, scoped grind =] theorem APAKEState.fileViews_setFile {Key : Type} (s : APAKEState Key)
    (uid : APAKEUserId) (file : APAKEFileRecord) :
    (s.setFile uid file).fileViews = upsertAssoc uid file.compromised s.fileViews :=
  map_upsertAssoc APAKEFileRecord.compromised uid file s.files

/-- `setRecord` preserves `fileViews`. -/
@[simp, scoped grind =] theorem APAKEState.fileViews_setRecord {Key : Type} (s : APAKEState Key)
    (p : Fin 2) (sid : PAKESessionId) (r : APAKESessionRecord Key) :
    (s.setRecord p sid r).fileViews = s.fileViews := rfl

/-- `setFile` preserves `sessionViews`. -/
@[simp, scoped grind =] theorem APAKEState.sessionViews_setFile {Key : Type} (s : APAKEState Key)
    (uid : APAKEUserId) (file : APAKEFileRecord) :
    (s.setFile uid file).sessionViews = s.sessionViews := rfl

/-- `setRecord` updates `sessionViews` in place via `upsertAssoc`. -/
@[simp, scoped grind =] theorem APAKEState.sessionViews_setRecord {Key : Type} (s : APAKEState Key)
    (p : Fin 2) (sid : PAKESessionId) (r : APAKESessionRecord Key) :
    (s.setRecord p sid r).sessionViews =
      upsertAssoc { party := p, sid := sid } r.toView s.sessionViews :=
  map_upsertAssoc APAKESessionRecord.toView ({ party := p, sid := sid } : PAKESessionKey) r
    s.sessions

/-- `setRecord` preserves `isCorrupt`. -/
@[simp, scoped grind =] theorem APAKEState.isCorrupt_setRecord {Key : Type} (s : APAKEState Key)
    (p q : Fin 2) (sid : PAKESessionId) (r : APAKESessionRecord Key) :
    (s.setRecord p sid r).isCorrupt q = s.isCorrupt q := rfl

/-- `setRecord` preserves file lookups. -/
@[simp, scoped grind =] theorem APAKEState.getFile_setRecord {Key : Type} (s : APAKEState Key)
    (p : Fin 2) (sid : PAKESessionId) (r : APAKESessionRecord Key) (uid : APAKEUserId) :
    (s.setRecord p sid r).getFile uid = s.getFile uid := rfl

/-- Lookup law for `getFile` after `setFile`. -/
@[simp, scoped grind =] theorem APAKEState.getFile_setFile {Key : Type} (s : APAKEState Key)
    (uid uid' : APAKEUserId) (file : APAKEFileRecord) :
    (s.setFile uid file).getFile uid' = if uid' = uid then some file else s.getFile uid' :=
  lookup_upsertAssoc uid uid' file s.files

/-- Lookup law for `getRecord` after `setRecord`. -/
@[simp, scoped grind =] theorem APAKEState.getRecord_setRecord {Key : Type} (s : APAKEState Key)
    (p p' : Fin 2) (sid sid' : PAKESessionId) (r : APAKESessionRecord Key) :
    (s.setRecord p sid r).getRecord p' sid' =
      if p' = p ∧ sid' = sid then some r else s.getRecord p' sid' := by
  simp only [APAKEState.getRecord, APAKEState.setRecord, lookup_upsertAssoc]
  by_cases h : p' = p ∧ sid' = sid
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
  · have hne : ({ party := p', sid := sid' } : PAKESessionKey) ≠ { party := p, sid := sid } := by
      intro heq
      exact h ⟨congrArg PAKESessionKey.party heq, congrArg PAKESessionKey.sid heq⟩
    simp only [hne, h, ↓reduceIte]

/-- Effective password of party `p`'s session record `rec`: server `0` authenticates against the
registered file for `rec.uid`; client `1` uses its session input `rec.password`. -/
@[expose] def APAKEState.sessionPassword {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (rec : APAKESessionRecord Key) : Option (List Bool) :=
  if p = 0 then (s.getFile rec.uid).map APAKEFileRecord.password else rec.password

/-- `setRecord` preserves `sessionPassword`. -/
@[simp, scoped grind =] theorem APAKEState.sessionPassword_setRecord {Key : Type}
    (s : APAKEState Key) (p q : Fin 2) (sid : PAKESessionId) (r rec : APAKESessionRecord Key) :
    (s.setRecord p sid r).sessionPassword q rec = s.sessionPassword q rec := by
  simp only [APAKEState.sessionPassword, APAKEState.getFile_setRecord]

/-- Pre-compromise predicate: `uid`'s password file is either unregistered or uncompromised. -/
@[expose] def APAKEState.IsUncompromised {Key : Type} (s : APAKEState Key) (uid : APAKEUserId) :
    Prop :=
  ∀ file, s.getFile uid = some file → file.compromised = false

/-- Outcome plan for completing a `fresh` session `(p, sid)`:
- `none` means an honest, `fresh`, matching-`(uid, password)` partner exists without a delivered
  key yet (including if that partner was explicitly aborted via `abort`), so `newKey` should sample
  a fresh key from `sampleKey`;
- `some (.key k)` reuses a key already delivered to that matching partner;
- `some .abort` aborts on mismatch, interruption, or partner absence / corruption. -/
@[expose] def APAKEState.freshPartnerOutcome {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) (rec : APAKESessionRecord Key) : Option (APAKEOutput Key) :=
  if s.isCorrupt (partner p) then some .abort
  else
    match s.getRecord (partner p) sid, s.sessionPassword p rec with
    | some prec, some pw =>
      if prec.uid == rec.uid && prec.status == .fresh &&
          s.sessionPassword (partner p) prec == some pw then
        match prec.outcome with
        | some (.key k) => some (.key k)
        | _ => none
      else some .abort
    | _, _ => some .abort

/-- Deterministic party-port transition of `fapake` (party `0` = server, party `1` = client).
`storePwdFile` is accepted from any honest party `i ∉ C` so client registration works under static
server corruption `C = {0}`, storing `compromised := s.serverCorrupt`. `compromiseFile` is accepted
only on honest server `0` so the environment authorizes per-user breaches. -/
@[expose] def fapakeOnInput {Key : Type} (i : Fin 2) (x : APAKEInput) (s : APAKEState Key) :
    Option (APAKEOutput Key) × APAKEState Key :=
  if s.isCorrupt i then (none, s)
  else match x with
    | .storePwdFile uid pw =>
      match s.getFile uid with
      | none => (none, s.setFile uid { password := pw, compromised := s.serverCorrupt })
      | some _ => (none, s)
    | .compromiseFile uid =>
      if i = 0 then
        match s.getFile uid with
        | some file => (none, s.setFile uid { file with compromised := true })
        | none => (none, s)
      else (none, s)
    | .serverSession sid uid =>
      if i = 0 then
        match s.getFile uid, s.getRecord 0 sid with
        | some _, none => (none, s.setRecord 0 sid { uid := uid, password := none })
        | _, _ => (none, s)
      else (none, s)
    | .clientSession sid uid pw =>
      if i = 1 then
        match s.getRecord 1 sid with
        | none => (none, s.setRecord 1 sid { uid := uid, password := some pw })
        | some _ => (none, s)
      else (none, s)
    | .poll sid => ((s.getRecord i sid).bind APAKESessionRecord.outcome, s)

/-- Probabilistic backdoor transition of `fapake`. `stealPwdFile` is gated strictly on
`s.serverCorrupt = true`; `abort` lets a simulator deliver `APAKEOutput.abort` on an uncompleted
session without burning an online `testPwd` guess. -/
@[expose] def fapakeOnBackdoor {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (q : APAKEBackQ Key) (s : APAKEState Key) : ProbComp (APAKEBackR × APAKEState Key) :=
  match q with
  | .listFiles => pure (.fileList s.fileViews, s)
  | .listSessions => pure (.sessionList s.sessionViews, s)
  | .readFile uid => pure (.fileStatus ((s.getFile uid).map APAKEFileRecord.compromised), s)
  | .readSession sid p => pure (.sessionView (s.getView p sid), s)
  | .stealPwdFile uid =>
    pure <| if s.serverCorrupt then
      match s.getFile uid with
      | some file => (.fileStatus (some true), s.setFile uid { file with compromised := true })
      | none => (.fileStatus none, s)
    else (.fileStatus none, s)
  | .offlineTestPwd uid pwGuess =>
    pure (.testResult <| match s.getFile uid with
      | some file => file.compromised && (pwGuess == file.password)
      | none => false, s)
  | .testPwd sid p pwGuess =>
    pure <| match s.getRecord p sid with
      | some rec =>
        if rec.status == .fresh && rec.outcome.isNone then
          match s.sessionPassword p rec with
          | some pw =>
            let ok := pwGuess == pw
            let st : PAKEStatus := if ok then .compromised else .interrupted
            (.testResult ok, s.setRecord p sid { rec with status := st })
          | none => (.testResult false, s)
        else (.testResult false, s)
      | none => (.testResult false, s)
  | .impersonate sid uid =>
    pure <| match s.getFile uid, s.getRecord 1 sid with
      | some file, some rec =>
        if file.compromised && rec.uid == uid && rec.status == .fresh && rec.outcome.isNone then
          let ok := rec.password == some file.password
          let st : PAKEStatus := if ok then .compromised else .interrupted
          (.testResult ok, s.setRecord 1 sid { rec with status := st })
        else (.testResult false, s)
      | _, _ => (.testResult false, s)
  | .abort sid p =>
    pure <| match s.getRecord p sid with
      | some rec =>
        if rec.outcome.isNone then
          let rec' := { rec with outcome := some .abort }
          (.keyDelivered (some rec'.toView), s.setRecord p sid rec')
        else (.keyDelivered (some rec.toView), s)
      | none => (.keyDelivered none, s)
  | .newKey sid p chosenKey? =>
    match s.getRecord p sid with
    | none => pure (.keyDelivered none, s)
    | some rec =>
      if rec.outcome.isSome then pure (.keyDelivered (some rec.toView), s)
      else
        let fixedOut : Option (APAKEOutput Key) :=
          match rec.status with
          | .compromised => some (chosenKey?.elim .abort .key)
          | .interrupted => some .abort
          | .fresh => s.freshPartnerOutcome p sid rec
        match fixedOut with
        | some out =>
          let rec' := { rec with outcome := some out }
          pure (.keyDelivered (some rec'.toView), s.setRecord p sid rec')
        | none => do
          let k ← sampleKey s.secParam
          let rec' := { rec with outcome := some (.key k) }
          return (.keyDelivered (some rec'.toView), s.setRecord p sid rec')

/-- Ideal two-party augmented PAKE functionality `fapake` parameterized by `sampleKey`. -/
@[expose] def fapake {Key : Type} (sampleKey : ℕ → ProbComp Key) :
    IdealFunctionality 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR where
  State := APAKEState Key
  init κ C := pure {
    secParam := κ
    serverCorrupt := decide ((0 : Fin 2) ∈ C)
    clientCorrupt := decide ((1 : Fin 2) ∈ C)
  }
  onInput i x s := pure (fapakeOnInput i x s)
  onBackdoor q s := fapakeOnBackdoor sampleKey q s

/-- Uniform `keyLen κ`-bit key specialization of `fapake` drawing each fresh session key in one
call via `BitString.uniformBits`. -/
abbrev fapakeUniform (keyLen : ℕ → ℕ) :
    IdealFunctionality 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR :=
  fapake (fun κ => BitString.uniformBits (keyLen κ))

/-- Program calling the routed party and network interface of `fapake`. -/
abbrev APAKEProg (Key α : Type) : Type :=
  ProbOracleComp
    (protocolSpec 2 APAKEInput (APAKEOutput Key)
      (RoutedNetQ 2 APAKEInput (APAKEBackQ Key))
      (RoutedNetR (APAKEOutput Key) APAKEBackR)) α

/-- Query predicate excluding environment-authorized `compromiseFile uid` inputs on server port `0`,
while admitting all other party inputs and **all unrestricted** backdoor queries (including
`stealPwdFile`, `offlineTestPwd`, `impersonate`, `testPwd`, `abort`, and `newKey`). -/
@[expose] def noCompromiseInput {Key : Type} (uid : APAKEUserId) :
    (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput (APAKEBackQ Key) → Prop
  | .inl (0, .compromiseFile u) => u ≠ uid
  | .inr (.inl (0, .compromiseFile u)) => u ≠ uid
  | _ => True

/-! ### Call budgets -/

private theorem fapakeOnBackdoor_isQueryBounded {Key : Type} {sampleKey : ℕ → ProbComp Key}
    {B : ℕ} (q : APAKEBackQ Key) (s : APAKEState Key)
    (hB : (sampleKey s.secParam).IsQueryBounded B) :
    (fapakeOnBackdoor sampleKey q s).IsQueryBounded B := by
  cases q with
  | listFiles | listSessions | readFile _ | readSession _ _ | stealPwdFile _ | offlineTestPwd _ _
  | testPwd _ _ _ | impersonate _ _ | abort _ _ => exact .pure _ B
  | newKey sid p chosenKey? =>
    dsimp only [fapakeOnBackdoor]
    cases s.getRecord p sid with
    | none => exact .pure _ B
    | some rec =>
      dsimp only
      split_ifs
      · exact .pure _ B
      · match h :
            (match rec.status with
              | .compromised => some (chosenKey?.elim APAKEOutput.abort APAKEOutput.key)
              | .interrupted => some APAKEOutput.abort
              | .fresh => s.freshPartnerOutcome p sid rec) with
        | some _ => exact .pure _ B
        | none => exact hB.bind_pure

/-- `fapake sampleKey` has per-activation call bound `B` whenever `sampleKey κ'` uses `≤ B` calls
for every `κ'`. -/
theorem fapake_isBounded {Key : Type} {sampleKey : ℕ → ProbComp Key} {B : ℕ}
    (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fapake sampleKey).toProtocol κ C).IsBounded B := by
  refine ⟨OracleComp.IsCostBounded.pure _ B, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ B)
  · exact Machine.isQueryBounded_sample (fapakeOnBackdoor_isQueryBounded bq s (hB s.secParam))

/-- `fapake sampleKey` has constant polynomial call budget `Polynomial.C B` whenever `sampleKey κ'`
uses `≤ B` calls for every `κ'`. -/
theorem fapake_polyBounded {Key : Type} {sampleKey : ℕ → ProbComp Key} {B : ℕ}
    (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) :
    (fapake sampleKey).toProtocol.PolyBounded (Polynomial.C B) := fun κ C => by
  rw [Polynomial.eval_C]
  exact fapake_isBounded hB κ C

/-- `fapakeUniform keyLen` has unconditional polynomial call budget `1` for any key-length schedule
`keyLen`. -/
theorem fapakeUniform_polyBounded (keyLen : ℕ → ℕ) :
    (fapakeUniform keyLen).toProtocol.PolyBounded 1 := fun κ C => by
  rw [Polynomial.eval_one]
  exact fapake_isBounded (fun κ' => BitString.uniformBits_isQueryBounded (keyLen κ')) κ C

/-! ### Step invariants, pre-compromise protection, and compromise isolation -/

private def APAKESessionRecord.testClosed {Key : Type} (r : APAKESessionRecord Key) : Prop :=
  r.status ≠ .fresh ∨ r.outcome.isSome = true

private structure APAKEInvClosure {Key : Type} (allowCompromise : APAKEUserId → Prop)
    (P : APAKEState Key → Prop) : Prop where
  storeFile : ∀ (s : APAKEState Key) (u : APAKEUserId) (pw : List Bool), P s →
    P (s.setFile u { password := pw, compromised := s.serverCorrupt })
  compromiseFile : ∀ (s : APAKEState Key) (u : APAKEUserId) (file : APAKEFileRecord),
    allowCompromise u → P s → P (s.setFile u { file with compromised := true })
  stealFile : ∀ (s : APAKEState Key) (u : APAKEUserId) (file : APAKEFileRecord),
    s.serverCorrupt = true → P s → P (s.setFile u { file with compromised := true })
  openSession : ∀ (s : APAKEState Key) (p : Fin 2) (sid : PAKESessionId)
    (r : APAKESessionRecord Key), s.getRecord p sid = none → P s → P (s.setRecord p sid r)
  closeSession : ∀ (s : APAKEState Key) (p : Fin 2) (sid : PAKESessionId)
    (r : APAKESessionRecord Key), r.testClosed → P s → P (s.setRecord p sid r)

private theorem fapakeOnInput_inv {Key : Type} {allowCompromise : APAKEUserId → Prop}
    {P : APAKEState Key → Prop} (hP : APAKEInvClosure allowCompromise P)
    (i : Fin 2) (x : APAKEInput) (hx : ∀ u, i = 0 → x = .compromiseFile u → allowCompromise u)
    (s : APAKEState Key) (hs : P s) : P (fapakeOnInput i x s).2 := by
  dsimp only [fapakeOnInput]
  cases s.isCorrupt i with
  | true =>
    simp only [↓reduceIte]
    exact hs
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases x with
    | poll _ => exact hs
    | storePwdFile uid pw =>
      dsimp only
      cases s.getFile uid
      · exact hP.storeFile s uid pw hs
      · exact hs
    | compromiseFile uid =>
      dsimp only
      split_ifs with hi
      · cases s.getFile uid with
        | none => exact hs
        | some file => exact hP.compromiseFile s uid file (hx uid hi rfl) hs
      · exact hs
    | serverSession sid uid =>
      dsimp only
      split_ifs
      · cases s.getFile uid with
        | none => exact hs
        | some _ =>
          cases hrec : s.getRecord 0 sid with
          | none => exact hP.openSession s 0 sid _ hrec hs
          | some _ => exact hs
      · exact hs
    | clientSession sid uid pw =>
      dsimp only
      split_ifs
      · cases hrec : s.getRecord 1 sid with
        | none => exact hP.openSession s 1 sid _ hrec hs
        | some _ => exact hs
      · exact hs

private theorem fapakeOnBackdoor_newKey_inv {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {allowCompromise : APAKEUserId → Prop} {P : APAKEState Key → Prop}
    (hP : APAKEInvClosure allowCompromise P) (sid : PAKESessionId) (p : Fin 2)
    (chosenKey? : Option Key) (s : APAKEState Key) (hs : P s) {r : APAKEBackR × APAKEState Key}
    (hr : r ∈ (fapakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s).eval.support) :
    P r.2 := by
  dsimp only [fapakeOnBackdoor] at hr
  cases hrec : s.getRecord p sid with
  | none =>
    supp_cases hr [hrec]
    exact hs
  | some rec =>
    simp only [hrec] at hr
    split_ifs at hr
    · supp_cases hr
      exact hs
    · generalize (match rec.status with
          | .compromised => some (chosenKey?.elim APAKEOutput.abort APAKEOutput.key)
          | .interrupted => some APAKEOutput.abort
          | .fresh => s.freshPartnerOutcome p sid rec) = fo at hr
      cases fo with
      | some _ =>
        supp_cases hr
        exact hP.closeSession s p sid _ (Or.inr rfl) hs
      | none =>
        supp_cases hr with ⟨_, _, rfl⟩
        exact hP.closeSession s p sid _ (Or.inr rfl) hs

private theorem fapakeOnBackdoor_inv {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {allowCompromise : APAKEUserId → Prop} {P : APAKEState Key → Prop}
    (hP : APAKEInvClosure allowCompromise P) (q : APAKEBackQ Key)
    (s : APAKEState Key) (hs : P s) {r : APAKEBackR × APAKEState Key}
    (hr : r ∈ (fapakeOnBackdoor sampleKey q s).eval.support) :
    P r.2 := by
  cases q with
  | listFiles | listSessions | readFile _ | readSession _ _ | offlineTestPwd _ _ =>
    supp_cases hr [fapakeOnBackdoor]
    exact hs
  | stealPwdFile uid =>
    supp_cases hr [fapakeOnBackdoor]
    cases hcor : s.serverCorrupt with
    | false => exact hs
    | true =>
      cases s.getFile uid with
      | none => exact hs
      | some file => exact hP.stealFile s uid file hcor hs
  | testPwd sid p _ =>
    supp_cases hr [fapakeOnBackdoor]
    cases s.getRecord p sid with
    | none => exact hs
    | some rec =>
      dsimp only
      split_ifs
      · cases s.sessionPassword p rec with
        | none => exact hs
        | some _ =>
          dsimp only
          split_ifs <;> exact hP.closeSession s p sid _ (Or.inl PAKEStatus.noConfusion) hs
      · exact hs
  | impersonate sid uid =>
    supp_cases hr [fapakeOnBackdoor]
    cases s.getFile uid with
    | none => exact hs
    | some _ =>
      cases s.getRecord 1 sid with
      | none => exact hs
      | some _ =>
        dsimp only
        split_ifs
        · exact hP.closeSession s 1 sid _ (Or.inl PAKEStatus.noConfusion) hs
        · exact hP.closeSession s 1 sid _ (Or.inl PAKEStatus.noConfusion) hs
        · exact hs
  | abort sid p =>
    supp_cases hr [fapakeOnBackdoor]
    cases s.getRecord p sid with
    | none => exact hs
    | some _ =>
      dsimp only
      split_ifs
      · exact hP.closeSession s p sid _ (Or.inr rfl) hs
      · exact hs
  | newKey sid p chosenKey? =>
    exact fapakeOnBackdoor_newKey_inv sampleKey hP sid p chosenKey? s hs hr

private theorem serverCorrupt_eq_closure {Key : Type} (b : Bool) :
    APAKEInvClosure (fun _ => True) (fun s : APAKEState Key => s.serverCorrupt = b) where
  storeFile _ _ _ h := h
  compromiseFile _ _ _ _ h := h
  stealFile _ _ _ _ h := h
  openSession _ _ _ _ _ h := h
  closeSession _ _ _ _ _ h := h

/-- `fapakeOnInput` preserves the static `serverCorrupt` flag. -/
theorem fapakeOnInput_preserves_serverCorrupt {Key : Type}
    (i : Fin 2) (x : APAKEInput) (s : APAKEState Key) :
    (fapakeOnInput i x s).2.serverCorrupt = s.serverCorrupt :=
  fapakeOnInput_inv (serverCorrupt_eq_closure s.serverCorrupt) i x (fun _ _ _ => trivial) s rfl

/-- `fapakeOnBackdoor` preserves the static `serverCorrupt` flag. -/
theorem fapakeOnBackdoor_preserves_serverCorrupt {Key : Type}
    (sampleKey : ℕ → ProbComp Key) (bq : APAKEBackQ Key) (s : APAKEState Key)
    {r : APAKEBackR} {s' : APAKEState Key}
    (hr : (r, s') ∈ (fapakeOnBackdoor sampleKey bq s).eval.support) :
    s'.serverCorrupt = s.serverCorrupt :=
  fapakeOnBackdoor_inv sampleKey (serverCorrupt_eq_closure s.serverCorrupt) bq s rfl hr

private theorem fapake_runFrom_inv {Key α : Type} (sampleKey : ℕ → ProbComp Key) (κ : ℕ)
    (C : Finset (Fin 2)) (allowCompromise : APAKEUserId → Prop)
    (Q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput (APAKEBackQ Key) → Prop)
    (hQ : ∀ i x u, (Q (.inl (i, x)) ∨ Q (.inr (.inl (i, x)))) → i = 0 →
      x = .compromiseFile u → allowCompromise u)
    {P : APAKEState Key → Prop} (hP : APAKEInvClosure allowCompromise P)
    (prog : APAKEProg Key α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Q) prog)
    {s₀ : APAKEState Key} (hs₀ : P s₀) {a : α} {s' : APAKEState Key}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog s₀)).support) :
    P s' := by
  refine Machine.mem_support_closeEval_runFrom_invariant
    (corruptRouter C ((fapake sampleKey).toProtocol κ C)) Q
    (fun s₁ s₂ => P s₁ → P s₂) (fun _ h => h) (fun h12 h23 h1 => h23 (h12 h1))
    prog hprog s₀ hx ?_ hs₀
  intro q s₁ y hq hy hs₁
  rcases q with ⟨i, inp⟩ | ⟨⟨i, inp⟩ | bq⟩
  · by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure,
        Machine.mem_support_closeEval_pure] at hy
      exact hy ▸ hs₁
    · rw [corruptRouter_handle_inl_of_notMem C _ hi] at hy
      exact Machine.mem_support_closeEval_pure.mp hy ▸
        fapakeOnInput_inv hP i inp (fun u hi0 hx => hQ i inp u (Or.inl hq) hi0 hx) s₁ hs₁
  · by_cases hi : i ∈ C
    · erw [closeEval_corruptRouter_inr_inl_mem C _ hi, PMF.mem_support_map_iff] at hy
      rcases hy with ⟨r, hr, rfl⟩
      exact Machine.mem_support_closeEval_pure.mp hr ▸
        fapakeOnInput_inv hP i inp (fun u hi0 hx => hQ i inp u (Or.inr hq) hi0 hx) s₁ hs₁
    · erw [closeEval_corruptRouter_inr_inl_notMem C _ hi, PMF.mem_support_pure_iff] at hy
      exact hy ▸ hs₁
  · erw [closeEval_corruptRouter_inr_inr, PMF.mem_support_map_iff] at hy
    rcases hy with ⟨r, hr, rfl⟩
    change r ∈ (Machine.closeEval
      (ProbOracleComp.sample (fapakeOnBackdoor sampleKey bq s₁))).support at hr
    rw [Machine.closeEval_sample] at hr
    exact fapakeOnBackdoor_inv sampleKey hP bq s₁ hs₁ hr

private theorem uncompromisedHonestServer_closure {Key : Type} (uid : APAKEUserId) :
    APAKEInvClosure (fun u => u ≠ uid)
      (fun s : APAKEState Key => s.serverCorrupt = false ∧ s.IsUncompromised uid) where
  storeFile s u pw := fun ⟨hnc, hu⟩ => ⟨hnc, fun file hfile => by
    rw [APAKEState.getFile_setFile] at hfile
    split_ifs at hfile
    · exact Option.some.inj hfile ▸ hnc
    · exact hu file hfile⟩
  compromiseFile s u file hne := fun ⟨hnc, hu⟩ => ⟨hnc, fun f hf => by
    simp only [APAKEState.getFile_setFile, hne.symm, ↓reduceIte] at hf
    exact hu f hf⟩
  stealFile _ _ _ hcor := fun ⟨hnc, _⟩ => absurd hcor (by simp [hnc])
  openSession _ _ _ _ _ h := h
  closeSession _ _ _ _ _ h := h

private theorem testClosed_closure {Key : Type} (p : Fin 2) (sid : PAKESessionId) :
    APAKEInvClosure (fun _ => True)
      (fun s : APAKEState Key => ∃ rec, s.getRecord p sid = some rec ∧ rec.testClosed) where
  storeFile _ _ _ h := h
  compromiseFile _ _ _ _ h := h
  stealFile _ _ _ _ h := h
  openSession s p' sid' r hnone := fun ⟨rec, hrec, hcl⟩ => by
    by_cases h : p = p' ∧ sid = sid'
    · rcases h with ⟨rfl, rfl⟩
      exact absurd (hnone.symm.trans hrec) (by simp)
    · exact ⟨rec, by simp only [APAKEState.getRecord_setRecord, h, ↓reduceIte, hrec], hcl⟩
  closeSession s p' sid' r hcl' := fun ⟨rec, hrec, hcl⟩ => by
    by_cases h : p = p' ∧ sid = sid'
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨r, by simp, hcl'⟩
    · exact ⟨rec, by simp only [APAKEState.getRecord_setRecord, h, ↓reduceIte, hrec], hcl⟩

private theorem reject_of_isUncompromised {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {s : APAKEState Key} {uid : APAKEUserId} (hu : s.IsUncompromised uid)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid pwGuess) s = pure (.testResult false, s) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s = pure (.testResult false, s) := by
  cases hf : s.getFile uid with
  | none => simp only [fapakeOnBackdoor, hf, and_self]
  | some file =>
    have hc : file.compromised = false := hu file hf
    constructor
    · simp only [fapakeOnBackdoor, hf, hc, Bool.false_and]
    · cases hrec : s.getRecord 1 sid with
      | none => simp only [fapakeOnBackdoor, hf, hrec]
      | some rec =>
        simp only [fapakeOnBackdoor, hf, hrec, hc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- **Pre-compromise offline testing and impersonation rejection (unrestricted backdoor):**
starting from any honest-server state (`s₀.serverCorrupt = false`) where `uid` is uncompromised,
across every routed execution `prog` satisfying `noCompromiseInput uid` (placing **zero
restrictions** on backdoor queries — including `stealPwdFile uid`), `uid` stays uncompromised and
both `offlineTestPwd uid pwGuess` and `impersonate sid uid` unconditionally return
`pure (.testResult false, s')`. -/
theorem fapake_offlineTestPwd_requires_compromise {Key α : Type}
    (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (C : Finset (Fin 2)) (uid : APAKEUserId)
    (prog : APAKEProg Key α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noCompromiseInput uid)) prog)
    {s₀ : APAKEState Key} (hnc₀ : s₀.serverCorrupt = false) (hu₀ : s₀.IsUncompromised uid)
    {a : α} {s' : APAKEState Key}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog s₀)).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    s'.serverCorrupt = false ∧ s'.IsUncompromised uid ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid pwGuess) s' = pure (.testResult false, s') ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s' = pure (.testResult false, s') := by
  have hQ : ∀ (i : Fin 2) (x : APAKEInput) u,
      (noCompromiseInput (Key := Key) uid (.inl (i, x)) ∨
        noCompromiseInput (Key := Key) uid (.inr (.inl (i, x)))) →
      i = 0 → x = .compromiseFile u → u ≠ uid := by
    rintro _ _ u (hq | hq) rfl rfl <;> exact hq
  obtain ⟨hnc', hu'⟩ := fapake_runFrom_inv sampleKey κ C (fun u => u ≠ uid)
    (noCompromiseInput uid) hQ (uncompromisedHonestServer_closure uid) prog hprog ⟨hnc₀, hu₀⟩ hx
  exact ⟨hnc', hu', reject_of_isUncompromised sampleKey hu' pwGuess sid⟩

/-- **Unrestricted pure-backdoor pre-compromise protection:** on an honest server
(`s₀.serverCorrupt = false`), **every** unrestricted backdoor program `prog` (with zero
`QueriesSatisfy` restriction — freely calling `stealPwdFile uid`, `offlineTestPwd`, `impersonate`,
etc.) preserves `serverCorrupt = false` and `IsUncompromised uid`, and leaves `offlineTestPwd` and
`impersonate` unconditionally rejected. -/
theorem fapake_unrestricted_backdoor_preserves_uncompromised {Key α : Type}
    (sampleKey : ℕ → ProbComp Key) (uid : APAKEUserId)
    (prog : ProbOracleComp (netSpec (APAKEBackQ Key) APAKEBackR) α)
    {s₀ : APAKEState Key} (hnc₀ : s₀.serverCorrupt = false) (hu₀ : s₀.IsUncompromised uid)
    {a : α} {s' : APAKEState Key}
    (hx : (a, s') ∈ (ProbOracleComp.runWith
      (fun q s => (fapakeOnBackdoor sampleKey q s).eval) prog s₀).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    s'.serverCorrupt = false ∧ s'.IsUncompromised uid ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid pwGuess) s' = pure (.testResult false, s') ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s' = pure (.testResult false, s') := by
  have hinv : s'.serverCorrupt = false ∧ s'.IsUncompromised uid := by
    induction prog using ProbOracleComp.induction generalizing s₀ with
    | pure b =>
      rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hx
      exact hx.2 ▸ ⟨hnc₀, hu₀⟩
    | sample_bind n cont ih =>
      rw [ProbOracleComp.runWith_sample_bind, PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨i, _, hi⟩
      exact ih i hnc₀ hu₀ hi
    | query_bind q cont ih =>
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.mem_support_bind_iff] at hx
      rcases hx with ⟨⟨r, s₁⟩, hstep, hcont⟩
      obtain ⟨hnc₁, hu₁⟩ := fapakeOnBackdoor_inv sampleKey (uncompromisedHonestServer_closure uid)
        q s₀ ⟨hnc₀, hu₀⟩ hstep
      exact ih r hnc₁ hu₁ hcont
  exact ⟨hinv.1, hinv.2, reject_of_isUncompromised sampleKey hinv.2 pwGuess sid⟩

/-- **Cross-user compromise isolation (unrestricted backdoor):** on an honest server
(`s₀.serverCorrupt = false`), environment-driven breach `compromiseFile uid₁` for `uid₁ ≠ uid₂`
leaves `uid₂` uncompromised; across any subsequent routed execution `prog` satisfying
`noCompromiseInput uid₂` (with **unrestricted** backdoor queries including `stealPwdFile uid₂`),
both `offlineTestPwd uid₂ pwGuess` and `impersonate sid uid₂` remain unconditionally rejected. -/
theorem fapake_compromise_isolation {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (C : Finset (Fin 2)) {uid₁ uid₂ : APAKEUserId} (hne : uid₁ ≠ uid₂)
    (prog : APAKEProg Key α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noCompromiseInput uid₂)) prog)
    {s₀ : APAKEState Key} (hnc₀ : s₀.serverCorrupt = false) (hu₀ : s₀.IsUncompromised uid₂)
    {a : α} {s₂ : APAKEState Key}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog
        (fapakeOnInput 0 (.compromiseFile uid₁) s₀).2)).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    s₂.serverCorrupt = false ∧ s₂.IsUncompromised uid₂ ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid₂ pwGuess) s₂ = pure (.testResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid₂) s₂ = pure (.testResult false, s₂) := by
  obtain ⟨hnc₁, hu₁⟩ := fapakeOnInput_inv (uncompromisedHonestServer_closure uid₂) 0
    (.compromiseFile uid₁) (fun _ _ hu => APAKEInput.compromiseFile.inj hu ▸ hne) s₀ ⟨hnc₀, hu₀⟩
  exact fapake_offlineTestPwd_requires_compromise sampleKey κ C uid₂ prog hprog hnc₁ hu₁ hx
    pwGuess sid

/-! ### Single online `testPwd`, `impersonate` specification, and mutual exclusion -/

private theorem apake_testClosed_after_testPwd {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s₀ : APAKEState Key) (sid : PAKESessionId) (p : Fin 2) (rec : APAKESessionRecord Key)
    (hrec : s₀.getRecord p sid = some rec) {pw : List Bool}
    (hpw : s₀.sessionPassword p rec = some pw) (pwGuess : List Bool)
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess) s₀).eval.support) :
    ∃ rec₁, s₁.getRecord p sid = some rec₁ ∧ rec₁.testClosed := by
  supp_cases h₁ [fapakeOnBackdoor, hrec]
  split_ifs at h₁ with hguard
  · simp only [hpw, Prod.mk.injEq] at h₁
    rcases h₁ with ⟨_, rfl⟩
    refine ⟨{ rec with status := if pwGuess == pw then .compromised else .interrupted },
      by simp, Or.inl ?_⟩
    dsimp only
    split_ifs <;> exact PAKEStatus.noConfusion
  · simp only [Prod.mk.injEq] at h₁
    rcases h₁ with ⟨_, rfl⟩
    refine ⟨rec, hrec, ?_⟩
    by_cases hst : rec.status = .fresh
    · right
      cases ho : rec.outcome with
      | none => simp [hst, ho] at hguard
      | some _ => rfl
    · exact Or.inl hst

private theorem reject_testPwd_and_impersonate_of_closed {Key : Type}
    (sampleKey : ℕ → ProbComp Key) {s : APAKEState Key} {sid : PAKESessionId} {p : Fin 2}
    {rec : APAKESessionRecord Key} (hrec : s.getRecord p sid = some rec) (hcl : rec.testClosed)
    (pwGuess : List Bool) :
    fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess) s = pure (.testResult false, s) := by
  have hcond := testGuard_eq_false_of_closed hcl
  simp only [fapakeOnBackdoor, hrec, hcond, Bool.false_eq_true, ↓reduceIte]

private theorem reject_impersonate_of_closed {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {s : APAKEState Key} {sid : PAKESessionId} {rec : APAKESessionRecord Key}
    (hrec : s.getRecord 1 sid = some rec) (hcl : rec.testClosed) (uid : APAKEUserId) :
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s = pure (.testResult false, s) := by
  have hcond := testGuard_eq_false_of_closed hcl
  cases hf : s.getFile uid with
  | none => simp only [fapakeOnBackdoor, hf, hrec]
  | some file =>
    simp only [fapakeOnBackdoor, hf, hrec, Bool.and_assoc, hcond, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]

/-- **Per-party-session single online `testPwd` conservation:** once `testPwd` is invoked against
`(p, sid)` with a defined effective password in `s₀`, `(p, sid)` can never be `fresh` and
uncompleted again across any subsequent routed execution `prog`; every later
`testPwd sid p pwGuess₂` returns `pure (.testResult false, s₂)`. -/
theorem fapake_single_online_testPwd_per_party_session {Key α : Type}
    (sampleKey : ℕ → ProbComp Key) (κ : ℕ) (C : Finset (Fin 2)) (prog : APAKEProg Key α)
    (s₀ : APAKEState Key) (sid : PAKESessionId) (p : Fin 2) (rec : APAKESessionRecord Key)
    (hrec : s₀.getRecord p sid = some rec) {pw : List Bool}
    (hpw : s₀.sessionPassword p rec = some pw) (pwGuess₁ : List Bool)
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess₁) s₀).eval.support)
    {a : α} {s₂ : APAKEState Key}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog s₁)).support)
    (pwGuess₂ : List Bool) :
    fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess₂) s₂ = pure (.testResult false, s₂) := by
  have hcl₁ := apake_testClosed_after_testPwd sampleKey s₀ sid p rec hrec hpw pwGuess₁ h₁
  have hprogAll : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun _ => True)) prog :=
    OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _
  obtain ⟨rec₂, hrec₂, hcl₂⟩ :=
    fapake_runFrom_inv sampleKey κ C (fun _ => True) (fun _ => True)
      (fun _ _ _ _ _ _ => trivial) (testClosed_closure p sid) prog hprogAll hcl₁ h₂
  exact reject_testPwd_and_impersonate_of_closed sampleKey hrec₂ hcl₂ pwGuess₂

/-- **`impersonate` specification on a compromised file:** when `uid`'s password file is compromised
(`compromised := true`) and client `(1, sid)` holds a `fresh`, uncompleted record for `uid` with
password `pwClient`, `impersonate sid uid` compromises `(1, sid)` (returning `true`) if
`pwClient = pw`, and interrupts `(1, sid)` (returning `false`) if `pwClient ≠ pw`. -/
theorem fapake_impersonate_spec {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s : APAKEState Key) (sid : PAKESessionId) (uid : APAKEUserId) (pw pwClient : List Bool)
    (hfile : s.getFile uid = some { password := pw, compromised := true })
    (hrec : s.getRecord 1 sid = some { uid := uid, password := some pwClient }) :
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s =
      if pwClient = pw then
        pure (.testResult true, s.setRecord 1 sid
          { uid := uid, password := some pwClient, status := .compromised })
      else
        pure (.testResult false, s.setRecord 1 sid
          { uid := uid, password := some pwClient, status := .interrupted }) := by
  by_cases h : pwClient = pw
  · subst h
    simp only [fapakeOnBackdoor, hfile, hrec, beq_self_eq_true, Option.isNone_none,
      Bool.and_true, ↓reduceIte]
  · have hopt : (some pwClient == some pw) = false :=
      beq_false_of_ne (fun heq => h (Option.some.inj heq))
    simp only [fapakeOnBackdoor, hfile, hrec, beq_self_eq_true, Option.isNone_none,
      Bool.and_true, hopt, Bool.false_eq_true, h, ↓reduceIte]

/-- **Mutual exclusion (`impersonate` blocks `testPwd`) on client `(1, sid)`:**
once `impersonate sid uid` runs against a `fresh`, uncompleted client session `(1, sid)` for a
compromised `uid`, `(1, sid)` is closed across every subsequent routed execution `prog` — every
later `testPwd sid 1 pwGuess` and `impersonate sid uid'` returns `pure (.testResult false, s₂)`.
See `fapake_testPwd_blocks_impersonate` for the symmetric direction. -/
theorem fapake_testPwd_impersonate_mutex {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (C : Finset (Fin 2)) (prog : APAKEProg Key α) (s₀ : APAKEState Key)
    (sid : PAKESessionId) (uid : APAKEUserId) (pw pwClient : List Bool)
    (hfile : s₀.getFile uid = some { password := pw, compromised := true })
    (hrec : s₀.getRecord 1 sid = some { uid := uid, password := some pwClient })
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.impersonate sid uid) s₀).eval.support)
    {a : α} {s₂ : APAKEState Key}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog s₁)).support)
    (pwGuess : List Bool) (uid' : APAKEUserId) :
    fapakeOnBackdoor sampleKey (.testPwd sid 1 pwGuess) s₂ = pure (.testResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid') s₂ = pure (.testResult false, s₂) := by
  have hspec := fapake_impersonate_spec sampleKey s₀ sid uid pw pwClient hfile hrec
  rw [hspec] at h₁
  have hcl₁ : ∃ rec₁, s₁.getRecord 1 sid = some rec₁ ∧ rec₁.testClosed := by
    split_ifs at h₁
    · supp_cases h₁
      exact ⟨{ uid := uid, password := some pwClient, status := .compromised }, by simp,
        Or.inl PAKEStatus.noConfusion⟩
    · supp_cases h₁
      exact ⟨{ uid := uid, password := some pwClient, status := .interrupted }, by simp,
        Or.inl PAKEStatus.noConfusion⟩
  have hprogAll : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun _ => True)) prog :=
    OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _
  obtain ⟨rec₂, hrec₂, hcl₂⟩ :=
    fapake_runFrom_inv sampleKey κ C (fun _ => True) (fun _ => True)
      (fun _ _ _ _ _ _ => trivial) (testClosed_closure 1 sid) prog hprogAll hcl₁ h₂
  exact ⟨reject_testPwd_and_impersonate_of_closed sampleKey hrec₂ hcl₂ pwGuess,
    reject_impersonate_of_closed sampleKey hrec₂ hcl₂ uid'⟩

/-- **Symmetric mutual exclusion (`testPwd` blocks `impersonate`) on client `(1, sid)`:**
once `testPwd sid 1 pwGuess₁` runs against a client session `(1, sid)` with defined password
`rec.password = some pw`, `(1, sid)` is closed across every subsequent routed execution `prog` —
every later `testPwd sid 1 pwGuess₂` and `impersonate sid uid'` returns
`pure (.testResult false, s₂)`. -/
theorem fapake_testPwd_blocks_impersonate {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (κ : ℕ) (C : Finset (Fin 2)) (prog : APAKEProg Key α) (s₀ : APAKEState Key)
    (sid : PAKESessionId) (rec : APAKESessionRecord Key)
    (hrec : s₀.getRecord 1 sid = some rec) {pw : List Bool}
    (hpw : rec.password = some pw) (pwGuess₁ : List Bool)
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.testPwd sid 1 pwGuess₁) s₀).eval.support)
    {a : α} {s₂ : APAKEState Key}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey).toProtocol κ C)).runFrom prog s₁)).support)
    (pwGuess₂ : List Bool) (uid' : APAKEUserId) :
    fapakeOnBackdoor sampleKey (.testPwd sid 1 pwGuess₂) s₂ = pure (.testResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid') s₂ = pure (.testResult false, s₂) := by
  have hspw : s₀.sessionPassword 1 rec = some pw := by
    simpa only [APAKEState.sessionPassword, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using hpw
  have hcl₁ := apake_testClosed_after_testPwd sampleKey s₀ sid 1 rec hrec hspw pwGuess₁ h₁
  have hprogAll : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun _ => True)) prog :=
    OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _
  obtain ⟨rec₂, hrec₂, hcl₂⟩ :=
    fapake_runFrom_inv sampleKey κ C (fun _ => True) (fun _ => True)
      (fun _ _ _ _ _ _ => trivial) (testClosed_closure 1 sid) prog hprogAll hcl₁ h₂
  exact ⟨reject_testPwd_and_impersonate_of_closed sampleKey hrec₂ hcl₂ pwGuess₂,
    reject_impersonate_of_closed sampleKey hrec₂ hcl₂ uid'⟩

/-! ### Honest registered key agreement, mismatch abort, and interrupted abort -/

private def honestRec {Key : Type} (uid : APAKEUserId) (pwClient : List Bool) (q : Fin 2) :
    APAKESessionRecord Key :=
  { uid := uid, password := if q = 0 then none else some pwClient }

private theorem honestRec_status {Key : Type} (uid : APAKEUserId) (pwClient : List Bool)
    (q : Fin 2) : (honestRec (Key := Key) uid pwClient q).status = .fresh := rfl

private theorem honestRec_outcome {Key : Type} (uid : APAKEUserId) (pwClient : List Bool)
    (q : Fin 2) : (honestRec (Key := Key) uid pwClient q).outcome = none := rfl

private theorem honestRec_props {Key : Type} {s : APAKEState Key} {sid : PAKESessionId}
    {uid : APAKEUserId} {pw pwClient : List Bool} {compromised : Bool}
    (hs : s.serverCorrupt = false) (hc : s.clientCorrupt = false)
    (hfile : s.getFile uid = some { password := pw, compromised := compromised })
    (hrec0 : s.getRecord 0 sid = some { uid := uid, password := none })
    (hrec1 : s.getRecord 1 sid = some { uid := uid, password := some pwClient }) :
    (∀ q, s.isCorrupt q = false) ∧
    (∀ q, s.getRecord q sid = some (honestRec uid pwClient q)) ∧
    (∀ q, s.sessionPassword q (honestRec uid pwClient q) =
      some (if q = 0 then pw else pwClient)) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    exacts [hs, hc]
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    exacts [hrec0, hrec1]
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · simp only [honestRec, APAKEState.sessionPassword, hfile, Option.map_some, ↓reduceIte]
    · simp only [honestRec, APAKEState.sessionPassword, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]

private theorem fapake_freshOutcome_match {Key : Type} {s : APAKEState Key} {sid : PAKESessionId}
    {p : Fin 2} {recP recQ : APAKESessionRecord Key} {pw : List Bool}
    (hq : s.isCorrupt (partner p) = false) (hrecQ : s.getRecord (partner p) sid = some recQ)
    (huid : recQ.uid = recP.uid) (hfr : recQ.status = .fresh)
    (hpwP : s.sessionPassword p recP = some pw)
    (hpwQ : s.sessionPassword (partner p) recQ = some pw) :
    s.freshPartnerOutcome p sid recP =
      match recQ.outcome with
      | some (.key k) => some (.key k)
      | _ => none := by
  simp only [APAKEState.freshPartnerOutcome, hq, hrecQ, hpwP, hpwQ, huid, hfr,
    beq_self_eq_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem fapake_freshOutcome_mismatch {Key : Type} {s : APAKEState Key}
    {sid : PAKESessionId} {p : Fin 2} {recP recQ : APAKESessionRecord Key} {pwP pwQ : List Bool}
    (hne : pwQ ≠ pwP) (hq : s.isCorrupt (partner p) = false)
    (hrecQ : s.getRecord (partner p) sid = some recQ)
    (hpwP : s.sessionPassword p recP = some pwP)
    (hpwQ : s.sessionPassword (partner p) recQ = some pwQ) :
    s.freshPartnerOutcome p sid recP = some .abort := by
  have hopt : (some pwQ == some pwP) = false := beq_false_of_ne (fun h => hne (Option.some.inj h))
  simp only [APAKEState.freshPartnerOutcome, hq, hrecQ, hpwP, hpwQ, hopt, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte]

private theorem fapake_freshOutcome_interrupted {Key : Type} {s : APAKEState Key}
    {sid : PAKESessionId} {p : Fin 2} {recP recQ : APAKESessionRecord Key} {pw : List Bool}
    (hq : s.isCorrupt (partner p) = false) (hrecQ : s.getRecord (partner p) sid = some recQ)
    (hint : recQ.status = .interrupted) (hpwP : s.sessionPassword p recP = some pw) :
    s.freshPartnerOutcome p sid recP = some .abort := by
  have hne : (PAKEStatus.interrupted == .fresh) = false := by decide
  simp only [APAKEState.freshPartnerOutcome, hq, hrecQ, hpwP, hint, hne, Bool.and_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem fapake_poll_eq {Key : Type} (s : APAKEState Key) (q : Fin 2) (sid : PAKESessionId)
    (r : APAKESessionRecord Key) (hcor : s.isCorrupt q = false)
    (hgr : s.getRecord q sid = some r) : (fapakeOnInput q (.poll sid) s).1 = r.outcome := by
  simp only [fapakeOnInput, hcor, hgr, Option.bind_some, Bool.false_eq_true, ↓reduceIte]

/-- **Honest registered key agreement (for arbitrary `compromised : Bool`):** when server `0` and
client `1` are both honest, `uid` has a registered file with password `pw` (whether or not
`compromised`), and both parties hold `fresh`, uncompleted sessions for `(sid, uid)` with matching
password `pw`, completing `newKey` in either order `p` then `partner p` delivers the exact same
key drawn from `sampleKey s.secParam`. -/
theorem fapake_honest_registered_key_agreement {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s : APAKEState Key) (sid : PAKESessionId) (uid : APAKEUserId) (pw : List Bool)
    {compromised : Bool} (p : Fin 2)
    (hs : s.serverCorrupt = false) (hc : s.clientCorrupt = false)
    (hfile : s.getFile uid = some { password := pw, compromised := compromised })
    (hrec0 : s.getRecord 0 sid = some { uid := uid, password := none })
    (hrec1 : s.getRecord 1 sid = some { uid := uid, password := some pw })
    (chosen₁ chosen₂ : Option Key) :
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleKey (.newKey sid p chosen₁) s
      let (_, s₂) ← fapakeOnBackdoor sampleKey (.newKey sid (partner p) chosen₂) s₁
      return ((fapakeOnInput p (.poll sid) s₂).1,
        (fapakeOnInput (partner p) (.poll sid) s₂).1)).eval =
    (do
      let k ← sampleKey s.secParam
      return (some (APAKEOutput.key k), some (APAKEOutput.key k))).eval := by
  obtain ⟨hcor, hgr, hpw⟩ := honestRec_props hs hc hfile hrec0 hrec1
  have hpwEq : ∀ q, s.sessionPassword q (honestRec uid pw q) = some pw := fun q => by
    simpa only [ite_self] using hpw q
  have hfo1 : s.freshPartnerOutcome p sid (honestRec uid pw p) = none :=
    fapake_freshOutcome_match (hcor (partner p)) (hgr (partner p)) rfl rfl (hpwEq p)
      (hpwEq (partner p))
  simp only [fapakeOnBackdoor, hgr p, honestRec_status, honestRec_outcome, hfo1, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
  congr 1
  funext k
  let recP' : APAKESessionRecord Key :=
    { uid := (honestRec (Key := Key) uid pw p).uid
      password := (honestRec (Key := Key) uid pw p).password
      status := .fresh, outcome := some (.key k) }
  let recQ' : APAKESessionRecord Key :=
    { uid := (honestRec (Key := Key) uid pw (partner p)).uid
      password := (honestRec (Key := Key) uid pw (partner p)).password
      status := .fresh, outcome := some (.key k) }
  have hfo2 : (s.setRecord p sid recP').freshPartnerOutcome (partner p) sid
      (honestRec uid pw (partner p)) = some (.key k) :=
    fapake_freshOutcome_match (recQ := recP') (pw := pw) (by simp [hcor])
      (by simp [partner_partner]) rfl rfl (by simp [hpwEq])
      (by simpa [recP', partner_partner, APAKEState.sessionPassword] using hpwEq p)
  simp only [APAKEState.getRecord_setRecord, partner_ne, false_and, ↓reduceIte, hgr (partner p),
    honestRec_status, honestRec_outcome, Option.isSome_none, Bool.false_eq_true]
  rw [hfo2]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rw [fapake_poll_eq _ p sid recP' (by simp [hcor])
        (by simp [recP', APAKEState.getRecord_setRecord, ne_partner]),
      fapake_poll_eq _ (partner p) sid recQ' (by simp [hcor]) (by simp [recQ'])]

/-- **Explicit key-confirmation abort on password mismatch (arbitrary `compromised : Bool`):**
when server `0` and client `1` are honest and hold `fresh`, uncompleted sessions for `(sid, uid)`
whose client password `pwClient` differs from the registered password `pw`, both parties
deterministically receive `some APAKEOutput.abort` on `newKey` + `poll`. -/
theorem fapake_honest_mismatch_aborts {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s : APAKEState Key) (sid : PAKESessionId) (uid : APAKEUserId) {pw pwClient : List Bool}
    {compromised : Bool} (hne : pwClient ≠ pw) (p : Fin 2)
    (hs : s.serverCorrupt = false) (hc : s.clientCorrupt = false)
    (hfile : s.getFile uid = some { password := pw, compromised := compromised })
    (hrec0 : s.getRecord 0 sid = some { uid := uid, password := none })
    (hrec1 : s.getRecord 1 sid = some { uid := uid, password := some pwClient })
    (chosen₁ chosen₂ : Option Key) :
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleKey (.newKey sid p chosen₁) s
      let (_, s₂) ← fapakeOnBackdoor sampleKey (.newKey sid (partner p) chosen₂) s₁
      return ((fapakeOnInput p (.poll sid) s₂).1,
        (fapakeOnInput (partner p) (.poll sid) s₂).1)).eval =
    PMF.pure (some (APAKEOutput.abort), some (APAKEOutput.abort)) := by
  obtain ⟨hcor, hgr, hpw⟩ := honestRec_props hs hc hfile hrec0 hrec1
  have hdiff : (if partner p = 0 then pw else pwClient) ≠ (if p = 0 then pw else pwClient) := by
    obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
    · simpa only [partner_zero, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using hne
    · simpa only [partner_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using hne.symm
  have hfo1 : s.freshPartnerOutcome p sid (honestRec uid pwClient p) = some .abort :=
    fapake_freshOutcome_mismatch hdiff (hcor (partner p)) (hgr (partner p))
      (hpw p) (hpw (partner p))
  let recP' : APAKESessionRecord Key :=
    { uid := (honestRec (Key := Key) uid pwClient p).uid
      password := (honestRec (Key := Key) uid pwClient p).password
      status := .fresh, outcome := some .abort }
  let recQ' : APAKESessionRecord Key :=
    { uid := (honestRec (Key := Key) uid pwClient (partner p)).uid
      password := (honestRec (Key := Key) uid pwClient (partner p)).password
      status := .fresh, outcome := some .abort }
  have hfo2 : (s.setRecord p sid recP').freshPartnerOutcome (partner p) sid
      (honestRec uid pwClient (partner p)) = some .abort :=
    fapake_freshOutcome_mismatch (recQ := recP') (by simpa [partner_partner] using hdiff.symm)
      (by simp [hcor]) (by simp [partner_partner]) (by simp [hpw])
      (by simpa [recP', partner_partner, APAKEState.sessionPassword] using hpw p)
  simp only [fapakeOnBackdoor, hgr p, honestRec_status, honestRec_outcome, hfo1, Option.isSome_none,
    Bool.false_eq_true, ↓reduceIte, pure_bind, APAKEState.getRecord_setRecord, partner_ne,
    false_and, hgr (partner p)]
  rw [hfo2]
  simp only [pure_bind, ProbComp.eval_pure]
  rw [fapake_poll_eq _ p sid recP' (by simp [hcor])
        (by simp [recP', APAKEState.getRecord_setRecord, ne_partner]),
      fapake_poll_eq _ (partner p) sid recQ' (by simp [hcor]) (by simp [recQ'])]

private def intRec {Key : Type} (uid : APAKEUserId) (pw : List Bool) (p q : Fin 2) :
    APAKESessionRecord Key :=
  { uid := uid
    password := if q = 0 then none else some pw
    status := if p = q then .interrupted else .fresh }

private theorem intRec_props {Key : Type} {s : APAKEState Key} {sid : PAKESessionId}
    {uid : APAKEUserId} {pw : List Bool} {compromised : Bool} (p : Fin 2)
    (hs : s.serverCorrupt = false) (hc : s.clientCorrupt = false)
    (hfile : s.getFile uid = some { password := pw, compromised := compromised })
    (hrec0 : s.getRecord 0 sid =
      some { uid := uid, password := none, status := if p = 0 then .interrupted else .fresh })
    (hrec1 : s.getRecord 1 sid =
      some { uid := uid, password := some pw, status := if p = 1 then .interrupted else .fresh }) :
    (∀ q, s.isCorrupt q = false) ∧
    (∀ q, s.getRecord q sid = some (intRec uid pw p q)) ∧
    (∀ q, s.sessionPassword q (intRec uid pw p q) = some pw) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    exacts [hs, hc]
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    exacts [hrec0, hrec1]
  · obtain rfl | rfl : q = 0 ∨ q = 1 := by omega
    · simp only [intRec, APAKEState.sessionPassword, hfile, Option.map_some, ↓reduceIte]
    · simp only [intRec, APAKEState.sessionPassword, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]

/-- **Interrupted session aborts even on matching passwords:** when server `0` and client `1` are
honest and hold matching password `pw` on `(sid, uid)`, if party `p` is `interrupted` while
`partner p` is `fresh` (both uncompleted), completing `newKey` in either order `first` then
`partner first` delivers `some APAKEOutput.abort` to both parties. -/
theorem fapake_interrupted_aborts {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s : APAKEState Key) (sid : PAKESessionId) (uid : APAKEUserId) (pw : List Bool)
    {compromised : Bool} (p first : Fin 2)
    (hs : s.serverCorrupt = false) (hc : s.clientCorrupt = false)
    (hfile : s.getFile uid = some { password := pw, compromised := compromised })
    (hrec0 : s.getRecord 0 sid =
      some { uid := uid, password := none, status := if p = 0 then .interrupted else .fresh })
    (hrec1 : s.getRecord 1 sid =
      some { uid := uid, password := some pw, status := if p = 1 then .interrupted else .fresh })
    (chosen₁ chosen₂ : Option Key) :
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleKey (.newKey sid first chosen₁) s
      let (_, s₂) ← fapakeOnBackdoor sampleKey (.newKey sid (partner first) chosen₂) s₁
      return ((fapakeOnInput first (.poll sid) s₂).1,
        (fapakeOnInput (partner first) (.poll sid) s₂).1)).eval =
    PMF.pure (some (APAKEOutput.abort), some (APAKEOutput.abort)) := by
  obtain ⟨hcor, hgr, hpw⟩ := intRec_props p hs hc hfile hrec0 hrec1
  have hstP : (intRec (Key := Key) uid pw p p).status = .interrupted := by simp [intRec]
  have hstQ : (intRec (Key := Key) uid pw p (partner p)).status = .fresh := by
    simp [intRec, ne_partner]
  have hout : ∀ q, (intRec (Key := Key) uid pw p q).outcome = none := fun _ => rfl
  obtain hfirst | hfirst : first = p ∨ first = partner p := by
    fin_cases p <;> fin_cases first <;> simp [partner]
  · subst first
    let recP' : APAKESessionRecord Key :=
      { uid := (intRec (Key := Key) uid pw p p).uid
        password := (intRec (Key := Key) uid pw p p).password
        status := .interrupted, outcome := some .abort }
    let recQ' : APAKESessionRecord Key :=
      { uid := (intRec (Key := Key) uid pw p (partner p)).uid
        password := (intRec (Key := Key) uid pw p (partner p)).password
        status := .fresh, outcome := some .abort }
    have hfo2 : (s.setRecord p sid recP').freshPartnerOutcome (partner p) sid
        (intRec uid pw p (partner p)) = some .abort :=
      fapake_freshOutcome_interrupted (recQ := recP') (pw := pw) (by simp [hcor])
        (by simp [partner_partner]) rfl (by simp [hpw])
    simp only [fapakeOnBackdoor, hgr p, hstP, hout p, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, pure_bind, APAKEState.getRecord_setRecord, partner_ne, false_and,
      hgr (partner p), hstQ, hout (partner p)]
    rw [hfo2]
    simp only [pure_bind, ProbComp.eval_pure]
    rw [fapake_poll_eq _ p sid recP' (by simp [hcor])
          (by simp [recP', APAKEState.getRecord_setRecord, ne_partner]),
        fapake_poll_eq _ (partner p) sid recQ' (by simp [hcor]) (by simp [recQ'])]
  · subst first
    have hfo1 : s.freshPartnerOutcome (partner p) sid (intRec uid pw p (partner p)) = some .abort :=
      fapake_freshOutcome_interrupted (recQ := intRec uid pw p p) (pw := pw)
        (by simpa [partner_partner] using hcor p) (by simpa [partner_partner] using hgr p)
        hstP (hpw (partner p))
    let recQ' : APAKESessionRecord Key :=
      { uid := (intRec (Key := Key) uid pw p (partner p)).uid
        password := (intRec (Key := Key) uid pw p (partner p)).password
        status := .fresh, outcome := some .abort }
    let recP' : APAKESessionRecord Key :=
      { uid := (intRec (Key := Key) uid pw p p).uid
        password := (intRec (Key := Key) uid pw p p).password
        status := .interrupted, outcome := some .abort }
    simp only [fapakeOnBackdoor, hgr (partner p), hstQ, hout (partner p), hfo1, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte, pure_bind, partner_partner, APAKEState.getRecord_setRecord,
      ne_partner, false_and, hgr p, hstP, hout p, ProbComp.eval_pure]
    rw [fapake_poll_eq _ (partner p) sid recQ' (by simp [hcor])
          (by simp [recQ', APAKEState.getRecord_setRecord, partner_ne]),
        fapake_poll_eq _ p sid recP' (by simp [hcor]) (by simp [recP'])]

/-! ### Backdoor password hiding (without `offlineTestPwd`, `testPwd`, or `impersonate`) -/

/-- Equivalence of `APAKEState` up to passwords and session keys: two states agree on `secParam`,
corruption flags, and their insertion-ordered `fileViews` and `sessionViews` snapshots. -/
structure APAKEState.ViewEquiv {Key : Type} (s₁ s₂ : APAKEState Key) : Prop where
  /-- Equal security parameter. -/
  secParam_eq : s₁.secParam = s₂.secParam
  /-- Equal server corruption flag. -/
  serverCorrupt_eq : s₁.serverCorrupt = s₂.serverCorrupt
  /-- Equal client corruption flag. -/
  clientCorrupt_eq : s₁.clientCorrupt = s₂.clientCorrupt
  /-- Identical insertion-ordered file compromise metadata. -/
  fileViews_eq : s₁.fileViews = s₂.fileViews
  /-- Identical insertion-ordered session metadata views. -/
  sessionViews_eq : s₁.sessionViews = s₂.sessionViews

/-- `ViewEquiv` implies equal point file compromise views. -/
theorem APAKEState.ViewEquiv.getFile_map_eq {Key : Type} {s₁ s₂ : APAKEState Key}
    (heq : s₁.ViewEquiv s₂) (uid : APAKEUserId) :
    (s₁.getFile uid).map APAKEFileRecord.compromised =
      (s₂.getFile uid).map APAKEFileRecord.compromised := by
  rw [APAKEState.getFile_map_compromised, APAKEState.getFile_map_compromised, heq.fileViews_eq]

/-- `ViewEquiv` implies equal point session views `getView p sid`. -/
theorem APAKEState.ViewEquiv.getView_eq {Key : Type} {s₁ s₂ : APAKEState Key}
    (heq : s₁.ViewEquiv s₂) (p : Fin 2) (sid : PAKESessionId) :
    s₁.getView p sid = s₂.getView p sid := by
  rw [APAKEState.getView_eq_lookup, APAKEState.getView_eq_lookup, heq.sessionViews_eq]

/-- Registering a password file for `uid` with two different passwords preserves `ViewEquiv`. -/
theorem APAKEState.ViewEquiv.storePwdFile {Key : Type} {s₁ s₂ : APAKEState Key}
    (heq : s₁.ViewEquiv s₂) (i : Fin 2) (uid : APAKEUserId) (pw₁ pw₂ : List Bool) :
    (fapakeOnInput i (.storePwdFile uid pw₁) s₁).2.ViewEquiv
      (fapakeOnInput i (.storePwdFile uid pw₂) s₂).2 := by
  have hcorr : s₁.isCorrupt i = s₂.isCorrupt i := by
    simp only [APAKEState.isCorrupt, heq.serverCorrupt_eq, heq.clientCorrupt_eq]
  dsimp only [fapakeOnInput]
  rw [hcorr]
  split_ifs
  · exact heq
  · have hf := heq.getFile_map_eq uid
    cases h1 : s₁.getFile uid <;> cases h2 : s₂.getFile uid
    · refine ⟨heq.secParam_eq, heq.serverCorrupt_eq, heq.clientCorrupt_eq, ?_, heq.sessionViews_eq⟩
      simp only [APAKEState.fileViews_setFile, heq.serverCorrupt_eq, heq.fileViews_eq]
    · simp [h1, h2] at hf
    · simp [h1, h2] at hf
    · exact heq

/-- Opening a client session for `(sid, uid)` with two different passwords preserves `ViewEquiv`. -/
theorem APAKEState.ViewEquiv.clientSession {Key : Type} {s₁ s₂ : APAKEState Key}
    (heq : s₁.ViewEquiv s₂) (sid : PAKESessionId) (uid : APAKEUserId) (pw₁ pw₂ : List Bool) :
    (fapakeOnInput 1 (.clientSession sid uid pw₁) s₁).2.ViewEquiv
      (fapakeOnInput 1 (.clientSession sid uid pw₂) s₂).2 := by
  have hcorr : s₁.isCorrupt 1 = s₂.isCorrupt 1 := by
    simp only [APAKEState.isCorrupt, heq.serverCorrupt_eq, heq.clientCorrupt_eq]
  dsimp only [fapakeOnInput]
  rw [hcorr]
  cases s₂.isCorrupt 1 with
  | true =>
    simp only [↓reduceIte]
    exact heq
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hv := heq.getView_eq 1 sid
    simp only [APAKEState.getView] at hv
    cases h1 : s₁.getRecord 1 sid <;> cases h2 : s₂.getRecord 1 sid
    · refine ⟨heq.secParam_eq, heq.serverCorrupt_eq, heq.clientCorrupt_eq, heq.fileViews_eq, ?_⟩
      simp only [APAKEState.sessionViews_setRecord, APAKESessionRecord.toView, Option.isSome_none,
        heq.sessionViews_eq]
    · simp [h1, h2] at hv
    · simp [h1, h2] at hv
    · exact heq

private def APAKEState.CompleteStep {Key : Type} (sid : PAKESessionId) (p : Fin 2)
    (s : APAKEState Key) (res : APAKEBackR × APAKEState Key) : Prop :=
  res.1 = .keyDelivered ((s.getView p sid).map (fun v => { v with completed := true })) ∧
  res.2.secParam = s.secParam ∧ res.2.serverCorrupt = s.serverCorrupt ∧
  res.2.clientCorrupt = s.clientCorrupt ∧ res.2.fileViews = s.fileViews ∧
  res.2.sessionViews =
    match s.getView p sid with
    | none => s.sessionViews
    | some v =>
      if v.completed then s.sessionViews
      else upsertAssoc { party := p, sid := sid } { v with completed := true } s.sessionViews

private theorem apake_completeStep_viewEquiv {Key : Type} {sid : PAKESessionId} {p : Fin 2}
    {a₁ a₂ : APAKEState Key} (hEq : a₁.ViewEquiv a₂) {res₁ res₂ : APAKEBackR × APAKEState Key}
    (h₁ : a₁.CompleteStep sid p res₁) (h₂ : a₂.CompleteStep sid p res₂) :
    res₁.1 = res₂.1 ∧ res₁.2.ViewEquiv res₂.2 := by
  obtain ⟨hr₁, hsp₁, hsc₁, hcc₁, hfv₁, hsv₁⟩ := h₁
  obtain ⟨hr₂, hsp₂, hsc₂, hcc₂, hfv₂, hsv₂⟩ := h₂
  exact ⟨by rw [hr₁, hr₂, hEq.getView_eq p sid],
    ⟨hsp₁.trans (hEq.secParam_eq.trans hsp₂.symm),
     hsc₁.trans (hEq.serverCorrupt_eq.trans hsc₂.symm),
     hcc₁.trans (hEq.clientCorrupt_eq.trans hcc₂.symm),
     hfv₁.trans (hEq.fileViews_eq.trans hfv₂.symm),
     by rw [hsv₁, hsv₂, hEq.getView_eq p sid, hEq.sessionViews_eq]⟩⟩

private theorem apake_abort_completeStep {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (p : Fin 2) (s : APAKEState Key) {res : APAKEBackR × APAKEState Key}
    (hres : res ∈ (fapakeOnBackdoor sampleKey (.abort sid p) s).eval.support) :
    s.CompleteStep sid p res := by
  supp_cases hres [fapakeOnBackdoor]
  cases hrec : s.getRecord p sid with
  | none =>
    simp only [APAKEState.CompleteStep, APAKEState.getView, hrec, Option.map_none, and_self]
  | some rec =>
    dsimp only
    cases ho : rec.outcome with
    | none =>
      simp only [APAKEState.CompleteStep, APAKEState.getView, hrec, ho, Option.isNone_none,
        Option.isSome_none, Option.isSome_some, Option.map_some, APAKESessionRecord.toView,
        APAKEState.fileViews_setRecord, APAKEState.sessionViews_setRecord, Bool.false_eq_true,
        ↓reduceIte, and_self]
      simp only [APAKEState.setRecord, and_self]
    | some _ =>
      simp only [APAKEState.CompleteStep, APAKEState.getView, hrec, ho, Option.isNone_some,
        Option.isSome_some, Option.map_some, APAKESessionRecord.toView, Bool.false_eq_true,
        ↓reduceIte, and_self]

private theorem apake_newKey_completeStep {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (sid : PAKESessionId) (p : Fin 2) (chosenKey? : Option Key) (s : APAKEState Key)
    {res : APAKEBackR × APAKEState Key}
    (hres : res ∈ (fapakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s).eval.support) :
    s.CompleteStep sid p res := by
  simp only [fapakeOnBackdoor] at hres
  cases hrec : s.getRecord p sid with
  | none =>
    supp_cases hres [hrec]
    simp only [APAKEState.CompleteStep, APAKEState.getView, hrec, Option.map_none, and_self]
  | some rec =>
    simp only [hrec] at hres
    split_ifs at hres with hdone
    · supp_cases hres
      simp only [APAKEState.CompleteStep, APAKEState.getView, hrec, Option.map_some,
        APAKESessionRecord.toView, hdone, ↓reduceIte, and_self]
    · generalize (match rec.status with
          | .compromised => some (chosenKey?.elim APAKEOutput.abort APAKEOutput.key)
          | .interrupted => some APAKEOutput.abort
          | .fresh => s.freshPartnerOutcome p sid rec) = fo at hres
      cases fo with
      | some _ =>
        supp_cases hres
        simp only [APAKEState.CompleteStep, APAKEState.getView, hrec, Option.map_some,
          APAKESessionRecord.toView, APAKEState.fileViews_setRecord,
          APAKEState.sessionViews_setRecord, Option.isSome_some, hdone, Bool.false_eq_true,
          ↓reduceIte, and_self]
        simp only [APAKEState.setRecord, and_self]
      | none =>
        supp_cases hres with ⟨_, _, rfl⟩
        simp only [APAKEState.CompleteStep, APAKEState.getView, hrec, Option.map_some,
          APAKESessionRecord.toView, APAKEState.fileViews_setRecord,
          APAKEState.sessionViews_setRecord, Option.isSome_some, hdone, Bool.false_eq_true,
          ↓reduceIte, and_self]
        simp only [APAKEState.setRecord, and_self]

private theorem apake_backdoor_step_viewEquiv {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (q : APAKEBackQ Key) (hq : (!q.isPasswordTest) = true)
    {a₁ a₂ : APAKEState Key} (hEq : a₁.ViewEquiv a₂)
    {res₁ res₂ : APAKEBackR × APAKEState Key}
    (h₁ : res₁ ∈ (fapakeOnBackdoor sampleKey q a₁).eval.support)
    (h₂ : res₂ ∈ (fapakeOnBackdoor sampleKey q a₂).eval.support) :
    res₁.1 = res₂.1 ∧ res₁.2.ViewEquiv res₂.2 := by
  cases q with
  | listFiles =>
    supp_cases h₁ [fapakeOnBackdoor]
    supp_cases h₂ [fapakeOnBackdoor]
    exact ⟨by rw [hEq.fileViews_eq], hEq⟩
  | listSessions =>
    supp_cases h₁ [fapakeOnBackdoor]
    supp_cases h₂ [fapakeOnBackdoor]
    exact ⟨by rw [hEq.sessionViews_eq], hEq⟩
  | readFile uid =>
    supp_cases h₁ [fapakeOnBackdoor]
    supp_cases h₂ [fapakeOnBackdoor]
    exact ⟨by rw [hEq.getFile_map_eq uid], hEq⟩
  | readSession sid p =>
    supp_cases h₁ [fapakeOnBackdoor]
    supp_cases h₂ [fapakeOnBackdoor]
    exact ⟨by rw [hEq.getView_eq p sid], hEq⟩
  | stealPwdFile uid =>
    supp_cases h₁ [fapakeOnBackdoor]
    supp_cases h₂ [fapakeOnBackdoor]
    rw [hEq.serverCorrupt_eq]
    cases a₂.serverCorrupt
    · exact ⟨rfl, hEq⟩
    · have hf := hEq.getFile_map_eq uid
      cases hf₁ : a₁.getFile uid <;> cases hf₂ : a₂.getFile uid
      · exact ⟨rfl, hEq⟩
      · simp [hf₁, hf₂] at hf
      · simp [hf₁, hf₂] at hf
      · exact ⟨rfl, ⟨hEq.secParam_eq, hEq.serverCorrupt_eq, hEq.clientCorrupt_eq,
          by simp only [↓reduceIte, APAKEState.fileViews_setFile, hEq.fileViews_eq],
          hEq.sessionViews_eq⟩⟩
  | offlineTestPwd _ _ | testPwd _ _ _ | impersonate _ _ => simp [APAKEBackQ.isPasswordTest] at hq
  | abort sid p =>
    exact apake_completeStep_viewEquiv hEq (apake_abort_completeStep sampleKey sid p a₁ h₁)
      (apake_abort_completeStep sampleKey sid p a₂ h₂)
  | newKey sid p chosenKey? =>
    exact apake_completeStep_viewEquiv hEq
      (apake_newKey_completeStep sampleKey sid p chosenKey? a₁ h₁)
      (apake_newKey_completeStep sampleKey sid p chosenKey? a₂ h₂)

/-- **Backdoor password hiding for `fapake`:** any adaptive probabilistic backdoor program `prog`
excluding `offlineTestPwd`, `testPwd`, and `impersonate` (using any combination of `listFiles`,
`listSessions`, `readFile`, `readSession`, `stealPwdFile`, `abort`, and `newKey`) produces the
exact same `PMF` output distribution on any two `ViewEquiv` states — independent of passwords. -/
theorem fapake_backdoor_hides_password {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (prog : ProbOracleComp (netSpec (APAKEBackQ Key) APAKEBackR) α)
    (hno : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (fun q => !q.isPasswordTest)) prog)
    {s₁ s₂ : APAKEState Key} (heq : s₁.ViewEquiv s₂) :
    (ProbOracleComp.runWith (fun q s => (fapakeOnBackdoor sampleKey q s).eval) prog s₁).map
      Prod.fst =
    (ProbOracleComp.runWith (fun q s => (fapakeOnBackdoor sampleKey q s).eval) prog s₂).map
      Prod.fst :=
  ProbOracleComp.runWith_map_fst_eq_of_rel_of_queries
    (fun q s => (fapakeOnBackdoor sampleKey q s).eval) (fun q => !q.isPasswordTest)
    APAKEState.ViewEquiv
    (fun q hq {_ _} hEq _ h₁ _ h₂ => apake_backdoor_step_viewEquiv sampleKey q hq hEq h₁ h₂)
    prog hno heq

/-! ### Finite non-vacuity and boundary witnesses -/

private abbrev sampleFin4 : ℕ → ProbComp (Fin 4) := fun _ => ProbComp.unifFin 3

private theorem getFile_empty {Key : Type} {κ : ℕ} {sc cc : Bool} {uid : APAKEUserId} :
    ({ secParam := κ, serverCorrupt := sc, clientCorrupt := cc } : APAKEState Key).getFile uid =
      none := rfl

private theorem getRecord_empty {Key : Type} {κ : ℕ} {sc cc : Bool} {p : Fin 2}
    {sid : PAKESessionId} :
    ({ secParam := κ, serverCorrupt := sc, clientCorrupt := cc } : APAKEState Key).getRecord p
      sid = none := rfl

private theorem isCorrupt_empty0 {Key : Type} {κ : ℕ} {sc cc : Bool} :
    ({ secParam := κ, serverCorrupt := sc, clientCorrupt := cc } : APAKEState Key).isCorrupt 0 =
      sc := rfl

private theorem isCorrupt_empty1 {Key : Type} {κ : ℕ} {sc cc : Bool} :
    ({ secParam := κ, serverCorrupt := sc, clientCorrupt := cc } : APAKEState Key).isCorrupt 1 =
      cc := rfl

private theorem getRecord_setFile {Key : Type} (s : APAKEState Key) (uid : APAKEUserId)
    (f : APAKEFileRecord) (p : Fin 2) (sid : PAKESessionId) :
    (s.setFile uid f).getRecord p sid = s.getRecord p sid := rfl

private theorem isCorrupt_setFile {Key : Type} (s : APAKEState Key) (uid : APAKEUserId)
    (f : APAKEFileRecord) (p : Fin 2) :
    (s.setFile uid f).isCorrupt p = s.isCorrupt p := rfl

private theorem serverCorrupt_setFile {Key : Type} (s : APAKEState Key) (uid : APAKEUserId)
    (f : APAKEFileRecord) : (s.setFile uid f).serverCorrupt = s.serverCorrupt := rfl

private theorem serverCorrupt_setRecord {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) (r : APAKESessionRecord Key) :
    (s.setRecord p sid r).serverCorrupt = s.serverCorrupt := rfl

private theorem clientCorrupt_setFile {Key : Type} (s : APAKEState Key) (uid : APAKEUserId)
    (f : APAKEFileRecord) : (s.setFile uid f).clientCorrupt = s.clientCorrupt := rfl

private theorem clientCorrupt_setRecord {Key : Type} (s : APAKEState Key) (p : Fin 2)
    (sid : PAKESessionId) (r : APAKESessionRecord Key) :
    (s.setRecord p sid r).clientCorrupt = s.clientCorrupt := rfl

/-- End-to-end honest registered key agreement witness via `fapakeOnInput` (`storePwdFile`,
`serverSession`, `clientSession`, `poll`) on `Fin 4`. -/
private example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (fapakeOnInput 0 (.storePwdFile uid pw) s₀).2
    let s₂ := (fapakeOnInput 0 (.serverSession sid uid) s₁).2
    let s₃ := (fapakeOnInput 1 (.clientSession sid uid pw) s₂).2
    (do
      let (_, s₄) ← fapakeOnBackdoor sampleFin4 (.newKey sid 0 none) s₃
      let (_, s₅) ← fapakeOnBackdoor sampleFin4 (.newKey sid 1 none) s₄
      return ((fapakeOnInput 0 (.poll sid) s₅).1, (fapakeOnInput 1 (.poll sid) s₅).1)).eval =
    (do
      let k ← ProbComp.unifFin 3
      return (some (APAKEOutput.key k), some (APAKEOutput.key k))).eval := by
  intro uid sid pw s₀ s₁ s₂ s₃
  exact fapake_honest_registered_key_agreement sampleFin4 s₃ sid uid pw (compromised := false) 0
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      serverCorrupt_setFile, serverCorrupt_setRecord, getFile_empty, getRecord_empty,
      getRecord_setFile])
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      clientCorrupt_setFile, clientCorrupt_setRecord, getFile_empty, getRecord_empty,
      getRecord_setFile])
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      getFile_empty, getRecord_empty, getRecord_setFile])
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      getFile_empty, getRecord_empty, getRecord_setFile])
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      getFile_empty, getRecord_empty, getRecord_setFile]) none none

/-- Mismatched-password explicit abort witness via `fapakeOnInput`. -/
private example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (fapakeOnInput 0 (.storePwdFile uid [true]) s₀).2
    let s₂ := (fapakeOnInput 0 (.serverSession sid uid) s₁).2
    let s₃ := (fapakeOnInput 1 (.clientSession sid uid [false]) s₂).2
    (do
      let (_, s₄) ← fapakeOnBackdoor sampleFin4 (.newKey sid 0 none) s₃
      let (_, s₅) ← fapakeOnBackdoor sampleFin4 (.newKey sid 1 none) s₄
      return ((fapakeOnInput 0 (.poll sid) s₅).1, (fapakeOnInput 1 (.poll sid) s₅).1)).eval =
    PMF.pure (some (APAKEOutput.abort), some (APAKEOutput.abort)) := by
  intro uid sid s₀ s₁ s₂ s₃
  exact fapake_honest_mismatch_aborts sampleFin4 s₃ sid uid (compromised := false)
    (by decide : ([false] : List Bool) ≠ [true]) 0
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      serverCorrupt_setFile, serverCorrupt_setRecord, getFile_empty, getRecord_empty,
      getRecord_setFile])
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      clientCorrupt_setFile, clientCorrupt_setRecord, getFile_empty, getRecord_empty,
      getRecord_setFile])
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      getFile_empty, getRecord_empty, getRecord_setFile])
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      getFile_empty, getRecord_empty, getRecord_setFile])
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      getFile_empty, getRecord_empty, getRecord_setFile]) none none

/-- Interrupted-session abort on matching passwords and explicit `abort` backdoor query witness. -/
private example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[true]⟩
    let pw : List Bool := [true, false]
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (fapakeOnInput 0 (.storePwdFile uid pw) s₀).2
    let s₂ := (fapakeOnInput 0 (.serverSession sid uid) s₁).2
    let s₃ := (fapakeOnInput 1 (.clientSession sid uid pw) s₂).2
    let sInt := s₃.setRecord 0 sid { uid := uid, password := none, status := .interrupted }
    (do
      let (_, s₄) ← fapakeOnBackdoor sampleFin4 (.newKey sid 1 none) sInt
      let (_, s₅) ← fapakeOnBackdoor sampleFin4 (.newKey sid 0 none) s₄
      return ((fapakeOnInput 1 (.poll sid) s₅).1, (fapakeOnInput 0 (.poll sid) s₅).1)).eval =
    PMF.pure (some (APAKEOutput.abort), some (APAKEOutput.abort)) ∧
    fapakeOnBackdoor sampleFin4 (.abort sid 0) s₃ =
      pure (.keyDelivered (some { uid := uid, status := .fresh, completed := true }),
        s₃.setRecord 0 sid { uid := uid, password := none, outcome := some .abort }) := by
  intro uid sid pw s₀ s₁ s₂ s₃ sInt
  have hrec0 : s₃.getRecord 0 sid = some { uid := uid, password := none } := by
    simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      getFile_empty, getRecord_empty, getRecord_setFile]
  refine ⟨fapake_interrupted_aborts sampleFin4 sInt sid uid pw (compromised := false) 0 1
    (by simp [sInt, s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1,
      isCorrupt_setFile, serverCorrupt_setFile, serverCorrupt_setRecord, getFile_empty,
      getRecord_empty, getRecord_setFile])
    (by simp [sInt, s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1,
      isCorrupt_setFile, clientCorrupt_setFile, clientCorrupt_setRecord, getFile_empty,
      getRecord_empty, getRecord_setFile])
    (by simp [sInt, s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1,
      isCorrupt_setFile, getFile_empty, getRecord_empty, getRecord_setFile])
    (by simp [sInt])
    (by simp [sInt, s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1,
      isCorrupt_setFile, getFile_empty, getRecord_empty, getRecord_setFile]) none none, ?_⟩
  simp [fapakeOnBackdoor, hrec0, APAKESessionRecord.toView]

/-- Pre-compromise rejection (including no-op `stealPwdFile` on honest server), environment-driven
`compromiseFile uid₁`, post-breach `offlineTestPwd`, and cross-user isolation for `uid₂ ≠ uid₁`
with an active, fresh, password-matching client session for `uid₂` (so `impersonate` rejection
genuinely exercises the file-compromise guard rather than rejecting on an absent session). -/
private example :
    let uid₁ : APAKEUserId := ⟨[true]⟩
    let uid₂ : APAKEUserId := ⟨[false]⟩
    let sid : PAKESessionId := ⟨[]⟩
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (fapakeOnInput 0 (.storePwdFile uid₁ [true]) s₀).2
    let s₂ := (fapakeOnInput 0 (.storePwdFile uid₂ [false]) s₁).2
    let s₃ := (fapakeOnInput 1 (.clientSession sid uid₂ [false]) s₂).2
    let s₄ := (fapakeOnInput 0 (.compromiseFile uid₁) s₃).2
    fapakeOnBackdoor sampleFin4 (.stealPwdFile uid₁) s₃ = pure (.fileStatus none, s₃) ∧
    fapakeOnBackdoor sampleFin4 (.offlineTestPwd uid₁ [true]) s₃ = pure (.testResult false, s₃) ∧
    fapakeOnBackdoor sampleFin4 (.offlineTestPwd uid₁ [true]) s₄ = pure (.testResult true, s₄) ∧
    s₄.getRecord 1 sid = some { uid := uid₂, password := some [false] } ∧
    fapakeOnBackdoor sampleFin4 (.offlineTestPwd uid₂ [false]) s₄ = pure (.testResult false, s₄) ∧
    fapakeOnBackdoor sampleFin4 (.impersonate sid uid₂) s₄ = pure (.testResult false, s₄) := by
  intro uid₁ uid₂ sid s₀ s₁ s₂ s₃ s₄
  have hne : uid₁ ≠ uid₂ := by decide
  have hf₁ : s₃.getFile uid₁ = some { password := [true], compromised := false } := by
    simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      serverCorrupt_setFile, getFile_empty, getRecord_empty, getRecord_setFile, hne, hne.symm]
  have hf₂ : s₃.getFile uid₂ = some { password := [false], compromised := false } := by
    simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      serverCorrupt_setFile, getFile_empty, getRecord_empty, getRecord_setFile, hne.symm]
  have hrec₂ : s₄.getRecord 1 sid = some { uid := uid₂, password := some [false] } := by
    simp [s₄, s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      serverCorrupt_setFile, getFile_empty, getRecord_empty, getRecord_setFile, hne, hne.symm]
  have hrun : ((), s₄) ∈ (Machine.closeEval
      ((corruptRouter ∅ ((fapake sampleFin4).toProtocol 2 ∅)).runFrom (pure ()) s₄)).support := by
    erw [Machine.runFrom_pure, Machine.closeEval_pure]
    simp only [PMF.support_pure]
    rfl
  have hu₂ : s₃.IsUncompromised uid₂ := by
    intro f hf
    rw [hf₂] at hf
    exact Option.some.inj hf ▸ rfl
  obtain ⟨_, _, hoff₂, himp₂⟩ := fapake_compromise_isolation sampleFin4 2 ∅
    hne (pure ()) (OracleComp.QueriesSatisfy.pure ())
    (by simp [s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1, isCorrupt_setFile,
      serverCorrupt_setFile, serverCorrupt_setRecord, getFile_empty, getRecord_empty,
      getRecord_setFile, hne.symm])
    hu₂ hrun [false] sid
  exact ⟨by simp [fapakeOnBackdoor, s₃, s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty0,
      isCorrupt_empty1, isCorrupt_setFile, serverCorrupt_setFile, serverCorrupt_setRecord,
      getFile_empty, getRecord_empty, getRecord_setFile, hne.symm],
    by simp [fapakeOnBackdoor, hf₁],
    by simp [fapakeOnBackdoor, s₄, fapakeOnInput, isCorrupt_empty0, isCorrupt_empty1,
      isCorrupt_setFile, serverCorrupt_setFile, s₃, s₂, s₁, s₀,
      getFile_empty, getRecord_empty, getRecord_setFile, hne, hne.symm],
    hrec₂, hoff₂, himp₂⟩

/-- Static server corruption `C = {0}` witness: honest client `1` registers via `storePwdFile` with
`compromised := true`, enabling `offlineTestPwd` and `impersonate` (and locking `(1, sid)` against
subsequent `testPwd`/`impersonate`). -/
private example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := true, clientCorrupt := false }
    let s₁ := (fapakeOnInput 1 (.storePwdFile uid [true]) s₀).2
    let s₂ := (fapakeOnInput 1 (.clientSession sid uid [true]) s₁).2
    let s₃ := s₂.setRecord 1 sid { uid := uid, password := some [true], status := .compromised }
    fapakeOnBackdoor sampleFin4 (.offlineTestPwd uid [true]) s₁ = pure (.testResult true, s₁) ∧
    fapakeOnBackdoor sampleFin4 (.offlineTestPwd uid [false]) s₁ = pure (.testResult false, s₁) ∧
    fapakeOnBackdoor sampleFin4 (.impersonate sid uid) s₂ = pure (.testResult true, s₃) ∧
    fapakeOnBackdoor sampleFin4 (.testPwd sid 1 [true]) s₃ = pure (.testResult false, s₃) := by
  intro uid sid s₀ s₁ s₂ s₃
  have hf₁ : s₁.getFile uid = some { password := [true], compromised := true } := by
    simp [s₁, s₀, fapakeOnInput, isCorrupt_empty1, getFile_empty]
  have hf : s₂.getFile uid = some { password := [true], compromised := true } := by
    simp [s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty1, isCorrupt_setFile, getFile_empty,
      getRecord_empty, getRecord_setFile]
  have hrec : s₂.getRecord 1 sid = some { uid := uid, password := some [true] } := by
    simp [s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty1, isCorrupt_setFile, getFile_empty,
      getRecord_empty, getRecord_setFile]
  have himp := fapake_impersonate_spec sampleFin4 s₂ sid uid [true] [true] hf hrec
  simp only [↓reduceIte] at himp
  have h₁ : (APAKEBackR.testResult true, s₃) ∈
      (fapakeOnBackdoor sampleFin4 (.impersonate sid uid) s₂).eval.support := by
    rw [himp]
    simp only [ProbComp.eval_pure, PMF.support_pure]
    rfl
  have h₂ : ((), s₃) ∈ (Machine.closeEval
      ((corruptRouter {0} ((fapake sampleFin4).toProtocol 2 {0})).runFrom (pure ()) s₃)).support :=
    by
      erw [Machine.runFrom_pure, Machine.closeEval_pure]
      simp only [PMF.support_pure]
      rfl
  obtain ⟨htp, _⟩ := fapake_testPwd_impersonate_mutex sampleFin4 2 {0} (pure ()) s₂ sid uid
    [true] [true] hf hrec h₁ h₂ [true] uid
  exact ⟨by simp [fapakeOnBackdoor, hf₁], by simp [fapakeOnBackdoor, hf₁], himp, htp⟩

/-- Symmetric mutual exclusion witness under `C = {0}`: a wrong `testPwd` against client `(1, sid)`
closes the session and blocks a subsequent `impersonate sid uid` even though `uid`'s file is
compromised. -/
private example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[true]⟩
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := true, clientCorrupt := false }
    let s₁ := (fapakeOnInput 1 (.storePwdFile uid [true]) s₀).2
    let s₂ := (fapakeOnInput 1 (.clientSession sid uid [true]) s₁).2
    let s₃ := s₂.setRecord 1 sid { uid := uid, password := some [true], status := .interrupted }
    fapakeOnBackdoor sampleFin4 (.testPwd sid 1 [false]) s₂ = pure (.testResult false, s₃) ∧
    fapakeOnBackdoor sampleFin4 (.impersonate sid uid) s₃ = pure (.testResult false, s₃) := by
  intro uid sid s₀ s₁ s₂ s₃
  have hrec : s₂.getRecord 1 sid = some { uid := uid, password := some [true] } := by
    simp [s₂, s₁, s₀, fapakeOnInput, isCorrupt_empty1, isCorrupt_setFile, getFile_empty,
      getRecord_empty, getRecord_setFile]
  have htp : fapakeOnBackdoor sampleFin4 (.testPwd sid 1 [false]) s₂ =
      pure (.testResult false, s₃) := by
    simp [fapakeOnBackdoor, hrec, APAKEState.sessionPassword, s₃]
  have h₁ : (APAKEBackR.testResult false, s₃) ∈
      (fapakeOnBackdoor sampleFin4 (.testPwd sid 1 [false]) s₂).eval.support := by
    rw [htp]
    simp only [ProbComp.eval_pure, PMF.support_pure]
    rfl
  have h₂ : ((), s₃) ∈ (Machine.closeEval
      ((corruptRouter {0} ((fapake sampleFin4).toProtocol 2 {0})).runFrom (pure ()) s₃)).support :=
    by
      erw [Machine.runFrom_pure, Machine.closeEval_pure]
      simp only [PMF.support_pure]
      rfl
  obtain ⟨_, himp⟩ := fapake_testPwd_blocks_impersonate sampleFin4 2 {0} (pure ()) s₂ sid
    { uid := uid, password := some [true] } hrec rfl [false] h₁ h₂ [true] uid
  exact ⟨htp, himp⟩

/-- Multi-step backdoor password-hiding witness for `fapake` exercising `listFiles`,
`listSessions`, `abort`, and `newKey` across differing passwords. -/
private example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[]⟩
    let s₀ : APAKEState (Fin 4) := { secParam := 2, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (fapakeOnInput 1 (.clientSession sid uid [true])
      (fapakeOnInput 0 (.storePwdFile uid [true]) s₀).2).2
    let s₂ := (fapakeOnInput 1 (.clientSession sid uid [false])
      (fapakeOnInput 0 (.storePwdFile uid [false]) s₀).2).2
    let prog : ProbOracleComp (netSpec (APAKEBackQ (Fin 4)) APAKEBackR)
        (APAKEBackR × APAKEBackR × APAKEBackR × APAKEBackR) := do
      let r₁ ← queryNet .listFiles
      let r₂ ← queryNet .listSessions
      let r₃ ← queryNet (.abort sid 1)
      let r₄ ← queryNet (.newKey sid 1 none)
      return (r₁, r₂, r₃, r₄)
    (ProbOracleComp.runWith (fun q s => (fapakeOnBackdoor sampleFin4 q s).eval) prog s₁).map
      Prod.fst =
    (ProbOracleComp.runWith (fun q s => (fapakeOnBackdoor sampleFin4 q s).eval) prog s₂).map
      Prod.fst := by
  intro uid sid s₀ s₁ s₂ prog
  have heq₀ : s₀.ViewEquiv s₀ := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hprog : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) (fun q : APAKEBackQ (Fin 4) => !q.isPasswordTest)) prog := by
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query rfl) fun _ => ?_
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query rfl) fun _ => ?_
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query rfl) fun _ => ?_
    refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query rfl) fun _ => ?_
    exact OracleComp.QueriesSatisfy.pure _
  exact fapake_backdoor_hides_password sampleFin4 prog hprog
    ((heq₀.storePwdFile 0 uid [true] [false]).clientSession sid uid [true] [false])

end Cslib.Crypto.Protocols.UC.APAKE
