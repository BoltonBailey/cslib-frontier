/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.PAKE
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm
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
* *Explicit key confirmation, key domain, and abort (`newKey`, `abort`, `keyDom`).* `newKey`
  outputs `APAKEOutput.abort` on `interrupted` or unmatched/mismatched `fresh` sessions, and checks
  `keyDom s.secParam k` on adversary-chosen keys for `compromised` sessions (aborting out-of-domain
  keys; `fapakeUniform keyLen` enforces `k.length = keyLen κ`). Backdoor `abort sid p` lets a
  simulator abort an uncompleted session without burning an online `testPwd` guess. Call budgets
  count oracle/coin calls only, not local Turing-machine runtime.

## Functionality box (textbook style)

```text
+---------------------------------------------------------------------------------------------+
| fapake (sampleKey : N -> ProbComp Key) (keyDom : N -> Key -> Bool)  [Server 0, Client 1]    |
| Init(kappa, C): latch C; files := []; sessions := [].                                       |
| Party i (i not in C):                                                                       |
|   storePwdFile uid pw (write-once; compromised := serverCorrupt); poll sid;                 |
|   Server 0: compromiseFile uid (env-driven breach); serverSession sid uid (uid registered); |
|   Client 1: clientSession sid uid pw (write-once).                                          |
| Backdoor: listFiles / listSessions / readFile / readSession (metadata, in-place order);     |
|   stealPwdFile uid (iff serverCorrupt); offlineTestPwd uid pwG (iff uid compromised);       |
|   testPwd sid p pwG (<=1 online guess/fresh); abort sid p (deliver abort if pending);       |
|   impersonate sid uid (iff uid compromised & client (1,sid) fresh for uid);                 |
|   newKey sid p chosen? (write-once; compromised->chosen if keyDom kappa k else abort;       |
|     interrupted->abort; fresh+honest matching fresh partner->reuse or sample; else->abort). |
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
`APAKEState.KeysInDomain`, `APAKEBackQ.isPasswordTest`, `noCompromiseInput` (all in
`Cslib.Crypto.Protocols.UC.APAKE`).

## Main results

* `fapake_isBounded`, `fapake_polyBounded`, `fapakeUniform_polyBounded`: call budgets
  (`PolyBounded 1` for `fapakeUniform`).
* `fapake_keys_mem_domain`, `fapakeUniform_keys_length`: reachable-state key-domain preservation
  for `fapake` and exact `k.length = keyLen κ` enforcement for `fapakeUniform`.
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
session without burning an online `testPwd` guess; `keyDom s.secParam k` restricts adversary-chosen
keys delivered via `.newKey` on `.compromised` sessions (aborting out-of-domain keys). -/
@[expose] def fapakeOnBackdoor {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (q : APAKEBackQ Key) (s : APAKEState Key)
    (keyDom : ℕ → Key → Bool := fun _ _ => true) : ProbComp (APAKEBackR × APAKEState Key) :=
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
          | .compromised =>
            some (match chosenKey? with
              | some k => if keyDom s.secParam k then .key k else .abort
              | none => .abort)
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

/-- Ideal two-party augmented PAKE functionality `fapake` parameterized by `sampleKey` and an
optional security-parameter-indexed key-domain predicate `keyDom`. -/
@[expose] def fapake {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool := fun _ _ => true) :
    IdealFunctionality 2 APAKEInput (APAKEOutput Key) (APAKEBackQ Key) APAKEBackR where
  State := APAKEState Key
  init κ C := pure {
    secParam := κ
    serverCorrupt := decide ((0 : Fin 2) ∈ C)
    clientCorrupt := decide ((1 : Fin 2) ∈ C)
  }
  onInput i x s := pure (fapakeOnInput i x s)
  onBackdoor q s := fapakeOnBackdoor sampleKey q s keyDom

/-- Uniform `keyLen κ`-bit key specialization of `fapake` drawing each fresh session key in one
call via `BitString.uniformBits` and enforcing `k.length = keyLen κ` on adversary-chosen keys. -/
abbrev fapakeUniform (keyLen : ℕ → ℕ) :
    IdealFunctionality 2 APAKEInput (APAKEOutput (List Bool)) (APAKEBackQ (List Bool)) APAKEBackR :=
  fapake (fun κ => BitString.uniformBits (keyLen κ)) (fun κ k => decide (k.length = keyLen κ))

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
    {keyDom : ℕ → Key → Bool} {B : ℕ} (q : APAKEBackQ Key) (s : APAKEState Key)
    (hB : (sampleKey s.secParam).IsQueryBounded B) :
    (fapakeOnBackdoor sampleKey q s keyDom).IsQueryBounded B := by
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
              | .compromised =>
                some (match chosenKey? with
                  | some k => if keyDom s.secParam k then APAKEOutput.key k else .abort
                  | none => .abort)
              | .interrupted => some APAKEOutput.abort
              | .fresh => s.freshPartnerOutcome p sid rec) with
        | some _ => exact .pure _ B
        | none => exact hB.bind_pure

/-- `fapake sampleKey keyDom` has per-activation call bound `B` whenever `sampleKey κ'` uses `≤ B`
calls for every `κ'`. -/
theorem fapake_isBounded {Key : Type} {sampleKey : ℕ → ProbComp Key} {keyDom : ℕ → Key → Bool}
    {B : ℕ} (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) (κ : ℕ) (C : Finset (Fin 2)) :
    ((fapake sampleKey keyDom).toProtocol κ C).IsBounded B := by
  refine ⟨OracleComp.IsCostBounded.pure _ B, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq
  · exact Machine.isQueryBounded_sample (OracleComp.IsCostBounded.pure _ B)
  · exact Machine.isQueryBounded_sample (fapakeOnBackdoor_isQueryBounded bq s (hB s.secParam))

/-- `fapake sampleKey keyDom` has constant polynomial call budget `Polynomial.C B` whenever
`sampleKey κ'` uses `≤ B` calls for every `κ'`. -/
theorem fapake_polyBounded {Key : Type} {sampleKey : ℕ → ProbComp Key} {keyDom : ℕ → Key → Bool}
    {B : ℕ} (hB : ∀ κ', (sampleKey κ').IsQueryBounded B) :
    (fapake sampleKey keyDom).toProtocol.PolyBounded (Polynomial.C B) := fun κ C => by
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
  split
  · exact hs
  · cases x with
    | poll _ => exact hs
    | storePwdFile uid pw =>
      dsimp only
      cases s.getFile uid <;> [exact hP.storeFile s uid pw hs; exact hs]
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
          cases hrec : s.getRecord 0 sid <;> [exact hP.openSession s 0 sid _ hrec hs; exact hs]
      · exact hs
    | clientSession sid uid pw =>
      dsimp only
      split_ifs
      · cases hrec : s.getRecord 1 sid <;> [exact hP.openSession s 1 sid _ hrec hs; exact hs]
      · exact hs

private theorem mem_support_fapakeOnBackdoor_newKey {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (sid : PAKESessionId) (p : Fin 2) (chosenKey? : Option Key)
    (s : APAKEState Key) {r : APAKEBackR × APAKEState Key}
    (hr : r ∈ (fapakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s keyDom).eval.support) :
    (s.getRecord p sid = none ∧ r = (.keyDelivered none, s)) ∨
    (∃ rec, s.getRecord p sid = some rec ∧ rec.outcome.isSome = true ∧
      r = (.keyDelivered (some rec.toView), s)) ∨
    (∃ rec out, s.getRecord p sid = some rec ∧ rec.outcome.isSome = false ∧
      r = (.keyDelivered (some { rec with outcome := some out }.toView),
        s.setRecord p sid { rec with outcome := some out })) := by
  dsimp only [fapakeOnBackdoor] at hr
  cases hrec : s.getRecord p sid with
  | none =>
    supp_cases hr [hrec]
    exact Or.inl ⟨rfl, rfl⟩
  | some rec =>
    simp only [hrec] at hr
    split_ifs at hr with hdone
    · supp_cases hr
      exact Or.inr (Or.inl ⟨rec, rfl, hdone, rfl⟩)
    · generalize (match rec.status with
          | .compromised =>
            some (match chosenKey? with
              | some k => if keyDom s.secParam k then APAKEOutput.key k else .abort
              | none => .abort)
          | .interrupted => some APAKEOutput.abort
          | .fresh => s.freshPartnerOutcome p sid rec) = fo at hr
      cases fo with
      | some out =>
        supp_cases hr
        exact Or.inr (Or.inr ⟨rec, out, rfl, Bool.eq_false_iff.mpr hdone, rfl⟩)
      | none =>
        supp_cases hr with ⟨k, _, rfl⟩
        exact Or.inr (Or.inr ⟨rec, .key k, rfl, Bool.eq_false_iff.mpr hdone, rfl⟩)

private theorem fapakeOnBackdoor_inv {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} {allowCompromise : APAKEUserId → Prop} {P : APAKEState Key → Prop}
    (hP : APAKEInvClosure allowCompromise P) (q : APAKEBackQ Key)
    (s : APAKEState Key) (hs : P s) {r : APAKEBackR × APAKEState Key}
    (hr : r ∈ (fapakeOnBackdoor sampleKey q s keyDom).eval.support) :
    P r.2 := by
  cases q with
  | listFiles | listSessions | readFile _ | readSession _ _ | offlineTestPwd _ _ =>
    supp_cases hr [fapakeOnBackdoor]
    exact hs
  | stealPwdFile uid =>
    supp_cases hr [fapakeOnBackdoor]
    cases hcor : s.serverCorrupt with
    | false => exact hs
    | true => cases s.getFile uid with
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
    cases s.getFile uid <;> [exact hs; cases s.getRecord 1 sid]
    · exact hs
    · dsimp only
      split_ifs <;> first
        | exact hP.closeSession s 1 sid _ (Or.inl PAKEStatus.noConfusion) hs
        | exact hs
  | abort sid p =>
    supp_cases hr [fapakeOnBackdoor]
    cases s.getRecord p sid with
    | none => exact hs
    | some _ =>
      dsimp only
      split_ifs <;> [exact hP.closeSession s p sid _ (Or.inr rfl) hs; exact hs]
  | newKey sid p chosenKey? =>
    rcases mem_support_fapakeOnBackdoor_newKey sampleKey sid p chosenKey? s hr with
      ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;>
      first | exact hs | exact hP.closeSession s p sid _ (Or.inr rfl) hs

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
    (sampleKey : ℕ → ProbComp Key) {keyDom : ℕ → Key → Bool} (bq : APAKEBackQ Key)
    (s : APAKEState Key) {r : APAKEBackR} {s' : APAKEState Key}
    (hr : (r, s') ∈ (fapakeOnBackdoor sampleKey bq s keyDom).eval.support) :
    s'.serverCorrupt = s.serverCorrupt :=
  fapakeOnBackdoor_inv sampleKey (serverCorrupt_eq_closure s.serverCorrupt) bq s rfl hr

private theorem fapake_runFrom_inv {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (κ : ℕ) (C : Finset (Fin 2)) (allowCompromise : APAKEUserId → Prop)
    (Q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput (APAKEBackQ Key) → Prop)
    (hQ : ∀ i x u, (Q (.inl (i, x)) ∨ Q (.inr (.inl (i, x)))) → i = 0 →
      x = .compromiseFile u → allowCompromise u)
    {P : APAKEState Key → Prop} (hP : APAKEInvClosure allowCompromise P)
    (prog : APAKEProg Key α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Q) prog)
    {s₀ : APAKEState Key} (hs₀ : P s₀) {a : α} {s' : APAKEState Key}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom prog s₀)).support) :
    P s' :=
  corruptRouter_ideal_invariant_of_mem_support_runFrom (fapake sampleKey keyDom) κ C Q P
    (fun i inp s₁ hq _ hs₁ _ hr => by
      supp_cases hr [fapake, StateT.run]
      exact fapakeOnInput_inv hP i inp (fun u hi0 hx => hQ i inp u (Or.inl hq) hi0 hx) s₁ hs₁)
    (fun i inp s₁ hq _ hs₁ _ hr => by
      supp_cases hr [fapake, StateT.run]
      exact fapakeOnInput_inv hP i inp (fun u hi0 hx => hQ i inp u (Or.inr hq) hi0 hx) s₁ hs₁)
    (fun bq s₁ _ hs₁ _ hr => fapakeOnBackdoor_inv sampleKey hP bq s₁ hs₁ hr)
    prog hprog hs₀ hx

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
    (keyDom : ℕ → Key → Bool) {s : APAKEState Key} {uid : APAKEUserId} (hu : s.IsUncompromised uid)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid pwGuess) s keyDom =
      pure (.testResult false, s) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s keyDom = pure (.testResult false, s) := by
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
    (sampleKey : ℕ → ProbComp Key) {keyDom : ℕ → Key → Bool} (κ : ℕ) (C : Finset (Fin 2))
    (uid : APAKEUserId) (prog : APAKEProg Key α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noCompromiseInput uid)) prog)
    {s₀ : APAKEState Key} (hnc₀ : s₀.serverCorrupt = false) (hu₀ : s₀.IsUncompromised uid)
    {a : α} {s' : APAKEState Key}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom prog s₀)).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    s'.serverCorrupt = false ∧ s'.IsUncompromised uid ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid pwGuess) s' keyDom =
      pure (.testResult false, s') ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s' keyDom = pure (.testResult false, s') := by
  have hQ : ∀ (i : Fin 2) (x : APAKEInput) u,
      (noCompromiseInput (Key := Key) uid (.inl (i, x)) ∨
        noCompromiseInput (Key := Key) uid (.inr (.inl (i, x)))) →
      i = 0 → x = .compromiseFile u → u ≠ uid := by
    rintro _ _ u (hq | hq) rfl rfl <;> exact hq
  obtain ⟨hnc', hu'⟩ := fapake_runFrom_inv sampleKey κ C (fun u => u ≠ uid)
    (noCompromiseInput uid) hQ (uncompromisedHonestServer_closure uid) prog hprog ⟨hnc₀, hu₀⟩ hx
  exact ⟨hnc', hu', reject_of_isUncompromised sampleKey keyDom hu' pwGuess sid⟩

/-- **Unrestricted pure-backdoor pre-compromise protection:** on an honest server
(`s₀.serverCorrupt = false`), **every** unrestricted backdoor program `prog` (with zero
`QueriesSatisfy` restriction — freely calling `stealPwdFile uid`, `offlineTestPwd`, `impersonate`,
etc.) preserves `serverCorrupt = false` and `IsUncompromised uid`, and leaves `offlineTestPwd` and
`impersonate` unconditionally rejected. -/
theorem fapake_unrestricted_backdoor_preserves_uncompromised {Key α : Type}
    (sampleKey : ℕ → ProbComp Key) {keyDom : ℕ → Key → Bool} (uid : APAKEUserId)
    (prog : ProbOracleComp (netSpec (APAKEBackQ Key) APAKEBackR) α)
    {s₀ : APAKEState Key} (hnc₀ : s₀.serverCorrupt = false) (hu₀ : s₀.IsUncompromised uid)
    {a : α} {s' : APAKEState Key}
    (hx : (a, s') ∈ (ProbOracleComp.runWith
      (fun q s => (fapakeOnBackdoor sampleKey q s keyDom).eval) prog s₀).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    s'.serverCorrupt = false ∧ s'.IsUncompromised uid ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid pwGuess) s' keyDom =
      pure (.testResult false, s') ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s' keyDom = pure (.testResult false, s') := by
  have hinv := ProbOracleComp.runWith_invariant
    (fun q s => (fapakeOnBackdoor sampleKey q s keyDom).eval)
    (fun s : APAKEState Key => s.serverCorrupt = false ∧ s.IsUncompromised uid)
    (fun q s hs _ _ hstep =>
      fapakeOnBackdoor_inv sampleKey (uncompromisedHonestServer_closure uid) q s hs hstep)
    prog s₀ ⟨hnc₀, hu₀⟩ a s' hx
  exact ⟨hinv.1, hinv.2, reject_of_isUncompromised sampleKey keyDom hinv.2 pwGuess sid⟩

/-- **Cross-user compromise isolation (unrestricted backdoor):** on an honest server
(`s₀.serverCorrupt = false`), environment-driven breach `compromiseFile uid₁` for `uid₁ ≠ uid₂`
leaves `uid₂` uncompromised; across any subsequent routed execution `prog` satisfying
`noCompromiseInput uid₂` (with **unrestricted** backdoor queries including `stealPwdFile uid₂`),
both `offlineTestPwd uid₂ pwGuess` and `impersonate sid uid₂` remain unconditionally rejected. -/
theorem fapake_compromise_isolation {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (κ : ℕ) (C : Finset (Fin 2)) {uid₁ uid₂ : APAKEUserId}
    (hne : uid₁ ≠ uid₂) (prog : APAKEProg Key α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) (noCompromiseInput uid₂)) prog)
    {s₀ : APAKEState Key} (hnc₀ : s₀.serverCorrupt = false) (hu₀ : s₀.IsUncompromised uid₂)
    {a : α} {s₂ : APAKEState Key}
    (hx : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom prog
        (fapakeOnInput 0 (.compromiseFile uid₁) s₀).2)).support)
    (pwGuess : List Bool) (sid : PAKESessionId) :
    s₂.serverCorrupt = false ∧ s₂.IsUncompromised uid₂ ∧
    fapakeOnBackdoor sampleKey (.offlineTestPwd uid₂ pwGuess) s₂ keyDom =
      pure (.testResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid₂) s₂ keyDom =
      pure (.testResult false, s₂) := by
  obtain ⟨hnc₁, hu₁⟩ := fapakeOnInput_inv (uncompromisedHonestServer_closure uid₂) 0
    (.compromiseFile uid₁) (fun _ _ hu => APAKEInput.compromiseFile.inj hu ▸ hne) s₀ ⟨hnc₀, hu₀⟩
  exact fapake_offlineTestPwd_requires_compromise sampleKey κ C uid₂ prog hprog hnc₁ hu₁ hx
    pwGuess sid

/-! ### Single online `testPwd`, `impersonate` specification, and mutual exclusion -/

private theorem apake_testClosed_after_testPwd {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (s₀ : APAKEState Key) (sid : PAKESessionId) (p : Fin 2)
    (rec : APAKESessionRecord Key) (hrec : s₀.getRecord p sid = some rec) {pw : List Bool}
    (hpw : s₀.sessionPassword p rec = some pw) (pwGuess : List Bool)
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess) s₀ keyDom).eval.support) :
    ∃ rec₁, s₁.getRecord p sid = some rec₁ ∧ rec₁.testClosed := by
  supp_cases h₁ [fapakeOnBackdoor, hrec]
  split_ifs at h₁ with hguard
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (by simpa [hpw] using h₁)
    refine ⟨{ rec with status := if pwGuess == pw then .compromised else .interrupted },
      by simp, Or.inl ?_⟩
    dsimp only
    split_ifs <;> exact PAKEStatus.noConfusion
  · obtain ⟨_, rfl⟩ := Prod.mk.inj h₁
    refine ⟨rec, hrec, ?_⟩
    by_cases hst : rec.status = .fresh
    · cases ho : rec.outcome with
      | none => simp [hst, ho] at hguard
      | some _ => exact Or.inr (by simp [ho])
    · exact Or.inl hst

private theorem reject_testPwd_and_impersonate_of_closed {Key : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool) {s : APAKEState Key}
    {sid : PAKESessionId} {p : Fin 2} {rec : APAKESessionRecord Key}
    (hrec : s.getRecord p sid = some rec) (hcl : rec.testClosed) (pwGuess : List Bool) :
    fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess) s keyDom = pure (.testResult false, s) := by
  have hcond := testGuard_eq_false_of_closed hcl
  simp only [fapakeOnBackdoor, hrec, hcond, Bool.false_eq_true, ↓reduceIte]

private theorem reject_impersonate_of_closed {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool) {s : APAKEState Key} {sid : PAKESessionId}
    {rec : APAKESessionRecord Key} (hrec : s.getRecord 1 sid = some rec) (hcl : rec.testClosed)
    (uid : APAKEUserId) :
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s keyDom = pure (.testResult false, s) := by
  have hcond := testGuard_eq_false_of_closed hcl
  cases hf : s.getFile uid with
  | none => simp only [fapakeOnBackdoor, hf, hrec]
  | some file =>
    simp only [fapakeOnBackdoor, hf, hrec, Bool.and_assoc, hcond, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]

private theorem fapake_testClosed_runFrom {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (κ : ℕ) (C : Finset (Fin 2)) (prog : APAKEProg Key α)
    {p : Fin 2} {sid : PAKESessionId} {s₁ s₂ : APAKEState Key} {a : α}
    (hcl₁ : ∃ rec₁, s₁.getRecord p sid = some rec₁ ∧ rec₁.testClosed)
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom prog s₁)).support) :
    ∃ rec₂, s₂.getRecord p sid = some rec₂ ∧ rec₂.testClosed :=
  fapake_runFrom_inv sampleKey κ C (fun _ => True) (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) (testClosed_closure p sid) prog
    (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) prog) hcl₁ h₂

/-- **Per-party-session single online `testPwd` conservation:** once `testPwd` is invoked against
`(p, sid)` with a defined effective password in `s₀`, `(p, sid)` can never be `fresh` and
uncompleted again across any subsequent routed execution `prog`; every later
`testPwd sid p pwGuess₂` returns `pure (.testResult false, s₂)`. -/
theorem fapake_single_online_testPwd_per_party_session {Key α : Type}
    (sampleKey : ℕ → ProbComp Key) {keyDom : ℕ → Key → Bool} (κ : ℕ) (C : Finset (Fin 2))
    (prog : APAKEProg Key α) (s₀ : APAKEState Key) (sid : PAKESessionId) (p : Fin 2)
    (rec : APAKESessionRecord Key) (hrec : s₀.getRecord p sid = some rec) {pw : List Bool}
    (hpw : s₀.sessionPassword p rec = some pw) (pwGuess₁ : List Bool)
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess₁) s₀ keyDom).eval.support)
    {a : α} {s₂ : APAKEState Key}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom prog s₁)).support)
    (pwGuess₂ : List Bool) :
    fapakeOnBackdoor sampleKey (.testPwd sid p pwGuess₂) s₂ keyDom =
      pure (.testResult false, s₂) := by
  obtain ⟨rec₂, hrec₂, hcl₂⟩ := fapake_testClosed_runFrom sampleKey κ C prog
    (apake_testClosed_after_testPwd sampleKey s₀ sid p rec hrec hpw pwGuess₁ h₁) h₂
  exact reject_testPwd_and_impersonate_of_closed sampleKey keyDom hrec₂ hcl₂ pwGuess₂

/-- **`impersonate` specification on a compromised file:** when `uid`'s password file is compromised
(`compromised := true`) and client `(1, sid)` holds a `fresh`, uncompleted record for `uid` with
password `pwClient`, `impersonate sid uid` compromises `(1, sid)` (returning `true`) if
`pwClient = pw`, and interrupts `(1, sid)` (returning `false`) if `pwClient ≠ pw`. -/
theorem fapake_impersonate_spec {Key : Type} (sampleKey : ℕ → ProbComp Key)
    (s : APAKEState Key) (sid : PAKESessionId) (uid : APAKEUserId) (pw pwClient : List Bool)
    (hfile : s.getFile uid = some { password := pw, compromised := true })
    (hrec : s.getRecord 1 sid = some { uid := uid, password := some pwClient })
    (keyDom : ℕ → Key → Bool := fun _ _ => true) :
    fapakeOnBackdoor sampleKey (.impersonate sid uid) s keyDom =
      if pwClient = pw then
        pure (.testResult true, s.setRecord 1 sid
          { uid := uid, password := some pwClient, status := .compromised })
      else
        pure (.testResult false, s.setRecord 1 sid
          { uid := uid, password := some pwClient, status := .interrupted }) := by
  by_cases h : pwClient = pw
  · subst h
    simp [fapakeOnBackdoor, hfile, hrec]
  · have hopt : (some pwClient == some pw) = false :=
      beq_false_of_ne (fun heq => h (Option.some.inj heq))
    simp [fapakeOnBackdoor, hfile, hrec, hopt, h]

/-- **Mutual exclusion (`impersonate` blocks `testPwd`) on client `(1, sid)`:**
once `impersonate sid uid` runs against a `fresh`, uncompleted client session `(1, sid)` for a
compromised `uid`, `(1, sid)` is closed across every subsequent routed execution `prog` — every
later `testPwd sid 1 pwGuess` and `impersonate sid uid'` returns `pure (.testResult false, s₂)`.
See `fapake_testPwd_blocks_impersonate` for the symmetric direction. -/
theorem fapake_testPwd_impersonate_mutex {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (κ : ℕ) (C : Finset (Fin 2)) (prog : APAKEProg Key α)
    (s₀ : APAKEState Key) (sid : PAKESessionId) (uid : APAKEUserId) (pw pwClient : List Bool)
    (hfile : s₀.getFile uid = some { password := pw, compromised := true })
    (hrec : s₀.getRecord 1 sid = some { uid := uid, password := some pwClient })
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.impersonate sid uid) s₀ keyDom).eval.support)
    {a : α} {s₂ : APAKEState Key}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom prog s₁)).support)
    (pwGuess : List Bool) (uid' : APAKEUserId) :
    fapakeOnBackdoor sampleKey (.testPwd sid 1 pwGuess) s₂ keyDom = pure (.testResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid') s₂ keyDom =
      pure (.testResult false, s₂) := by
  rw [fapake_impersonate_spec sampleKey s₀ sid uid pw pwClient hfile hrec keyDom] at h₁
  have hcl₁ : ∃ rec₁, s₁.getRecord 1 sid = some rec₁ ∧ rec₁.testClosed := by
    split_ifs at h₁
    · supp_cases h₁
      exact ⟨{ uid := uid, password := some pwClient, status := .compromised }, by simp,
        Or.inl PAKEStatus.noConfusion⟩
    · supp_cases h₁
      exact ⟨{ uid := uid, password := some pwClient, status := .interrupted }, by simp,
        Or.inl PAKEStatus.noConfusion⟩
  obtain ⟨rec₂, hrec₂, hcl₂⟩ := fapake_testClosed_runFrom sampleKey κ C prog hcl₁ h₂
  exact ⟨reject_testPwd_and_impersonate_of_closed sampleKey keyDom hrec₂ hcl₂ pwGuess,
    reject_impersonate_of_closed sampleKey keyDom hrec₂ hcl₂ uid'⟩

/-- **Symmetric mutual exclusion (`testPwd` blocks `impersonate`) on client `(1, sid)`:**
once `testPwd sid 1 pwGuess₁` runs against a client session `(1, sid)` with defined password
`rec.password = some pw`, `(1, sid)` is closed across every subsequent routed execution `prog` —
every later `testPwd sid 1 pwGuess₂` and `impersonate sid uid'` returns
`pure (.testResult false, s₂)`. -/
theorem fapake_testPwd_blocks_impersonate {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (κ : ℕ) (C : Finset (Fin 2)) (prog : APAKEProg Key α)
    (s₀ : APAKEState Key) (sid : PAKESessionId) (rec : APAKESessionRecord Key)
    (hrec : s₀.getRecord 1 sid = some rec) {pw : List Bool}
    (hpw : rec.password = some pw) (pwGuess₁ : List Bool)
    {r₁ : APAKEBackR} {s₁ : APAKEState Key}
    (h₁ : (r₁, s₁) ∈ (fapakeOnBackdoor sampleKey (.testPwd sid 1 pwGuess₁) s₀ keyDom).eval.support)
    {a : α} {s₂ : APAKEState Key}
    (h₂ : (a, s₂) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom prog s₁)).support)
    (pwGuess₂ : List Bool) (uid' : APAKEUserId) :
    fapakeOnBackdoor sampleKey (.testPwd sid 1 pwGuess₂) s₂ keyDom = pure (.testResult false, s₂) ∧
    fapakeOnBackdoor sampleKey (.impersonate sid uid') s₂ keyDom =
      pure (.testResult false, s₂) := by
  have hspw : s₀.sessionPassword 1 rec = some pw := by
    simpa only [APAKEState.sessionPassword, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte] using hpw
  obtain ⟨rec₂, hrec₂, hcl₂⟩ := fapake_testClosed_runFrom sampleKey κ C prog
    (apake_testClosed_after_testPwd sampleKey s₀ sid 1 rec hrec hspw pwGuess₁ h₁) h₂
  exact ⟨reject_testPwd_and_impersonate_of_closed sampleKey keyDom hrec₂ hcl₂ pwGuess₂,
    reject_impersonate_of_closed sampleKey keyDom hrec₂ hcl₂ uid'⟩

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
      some (if q = 0 then pw else pwClient)) :=
  ⟨fun q => by fin_cases q <;> assumption, fun q => by fin_cases q <;> assumption,
    fun q => by fin_cases q <;> simp [honestRec, APAKEState.sessionPassword, hfile]⟩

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

private theorem fapake_newKey_pure_of_fixed {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} {s : APAKEState Key} {sid : PAKESessionId} {p : Fin 2}
    {rec : APAKESessionRecord Key} {out : APAKEOutput Key} (chosen? : Option Key)
    (hrec : s.getRecord p sid = some rec) (hout : rec.outcome = none)
    (hfix : (match rec.status with
      | .compromised =>
        some (match chosen? with
          | some k => if keyDom s.secParam k then APAKEOutput.key k else .abort
          | none => .abort)
      | .interrupted => some APAKEOutput.abort
      | .fresh => s.freshPartnerOutcome p sid rec) = some out) :
    fapakeOnBackdoor sampleKey (.newKey sid p chosen?) s keyDom =
      pure (.keyDelivered (some { rec with outcome := some out }.toView),
        s.setRecord p sid { rec with outcome := some out }) := by
  simp only [fapakeOnBackdoor, hrec, hout, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hfix]

private theorem fapake_two_newKey_poll_abort {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} {s : APAKEState Key} {sid : PAKESessionId} {p : Fin 2}
    {rec₁ rec₂ : APAKESessionRecord Key} (chosen₁ chosen₂ : Option Key)
    (hcor : ∀ q, s.isCorrupt q = false)
    (hgr₁ : s.getRecord p sid = some rec₁) (hgr₂ : s.getRecord (partner p) sid = some rec₂)
    (ho₁ : rec₁.outcome = none) (ho₂ : rec₂.outcome = none)
    (hf₁ : (match rec₁.status with
      | .compromised =>
        some (match chosen₁ with
          | some k => if keyDom s.secParam k then APAKEOutput.key k else .abort
          | none => .abort)
      | .interrupted => some APAKEOutput.abort
      | .fresh => s.freshPartnerOutcome p sid rec₁) = some .abort)
    (hf₂ : (match rec₂.status with
      | .compromised =>
        some (match chosen₂ with
          | some k =>
            if keyDom (s.setRecord p sid { rec₁ with outcome := some .abort }).secParam k then
              APAKEOutput.key k
            else .abort
          | none => .abort)
      | .interrupted => some APAKEOutput.abort
      | .fresh => (s.setRecord p sid { rec₁ with outcome := some .abort }).freshPartnerOutcome
          (partner p) sid rec₂) = some .abort) :
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleKey (.newKey sid p chosen₁) s keyDom
      let (_, s₂) ← fapakeOnBackdoor sampleKey (.newKey sid (partner p) chosen₂) s₁ keyDom
      return ((fapakeOnInput p (.poll sid) s₂).1,
        (fapakeOnInput (partner p) (.poll sid) s₂).1)).eval =
    PMF.pure (some (APAKEOutput.abort), some (APAKEOutput.abort)) := by
  rw [fapake_newKey_pure_of_fixed sampleKey chosen₁ hgr₁ ho₁ hf₁, pure_bind]
  dsimp only
  rw [fapake_newKey_pure_of_fixed sampleKey chosen₂
        (by simp [APAKEState.getRecord_setRecord, partner_ne, hgr₂]) ho₂ hf₂,
      pure_bind, ProbComp.eval_pure]
  dsimp only
  rw [fapake_poll_eq _ p sid { rec₁ with outcome := some .abort } (by simp [hcor])
        (by simp [APAKEState.getRecord_setRecord, ne_partner]),
      fapake_poll_eq _ (partner p) sid { rec₂ with outcome := some .abort } (by simp [hcor])
        (by simp)]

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
    (chosen₁ chosen₂ : Option Key) (keyDom : ℕ → Key → Bool := fun _ _ => true) :
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleKey (.newKey sid p chosen₁) s keyDom
      let (_, s₂) ← fapakeOnBackdoor sampleKey (.newKey sid (partner p) chosen₂) s₁ keyDom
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
  have hstep1 : fapakeOnBackdoor sampleKey (.newKey sid p chosen₁) s keyDom =
      (do
        let k ← sampleKey s.secParam
        let recP' : APAKESessionRecord Key :=
          { honestRec (Key := Key) uid pw p with outcome := some (.key k) }
        return (.keyDelivered (some recP'.toView), s.setRecord p sid recP')) := by
    simp only [fapakeOnBackdoor, hgr p, honestRec_status, honestRec_outcome, hfo1,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hstep1]
  simp only [bind_assoc, pure_bind, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg _ (funext fun k => ?_)
  let recP' : APAKESessionRecord Key :=
    { honestRec (Key := Key) uid pw p with outcome := some (.key k) }
  let recQ' : APAKESessionRecord Key :=
    { honestRec (Key := Key) uid pw (partner p) with outcome := some (.key k) }
  have hfo2 : (s.setRecord p sid recP').freshPartnerOutcome (partner p) sid
      (honestRec uid pw (partner p)) = some (.key k) :=
    fapake_freshOutcome_match (recQ := recP') (pw := pw) (by simp [hcor])
      (by simp [partner_partner]) rfl rfl (by simp [hpwEq])
      (by simpa [recP', partner_partner, APAKEState.sessionPassword] using hpwEq p)
  rw [fapake_newKey_pure_of_fixed sampleKey (keyDom := keyDom)
    (rec := honestRec uid pw (partner p)) chosen₂
    (by simp [APAKEState.getRecord_setRecord, partner_ne, hgr]) rfl hfo2]
  simp only [ProbComp.eval_pure, PMF.pure_bind]
  rw [fapake_poll_eq _ p sid recP' (by simp [hcor])
        (by simp [APAKEState.getRecord_setRecord, ne_partner]),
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
    (chosen₁ chosen₂ : Option Key) (keyDom : ℕ → Key → Bool := fun _ _ => true) :
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleKey (.newKey sid p chosen₁) s keyDom
      let (_, s₂) ← fapakeOnBackdoor sampleKey (.newKey sid (partner p) chosen₂) s₁ keyDom
      return ((fapakeOnInput p (.poll sid) s₂).1,
        (fapakeOnInput (partner p) (.poll sid) s₂).1)).eval =
    PMF.pure (some (APAKEOutput.abort), some (APAKEOutput.abort)) := by
  obtain ⟨hcor, hgr, hpw⟩ := honestRec_props hs hc hfile hrec0 hrec1
  have hdiff : (if partner p = 0 then pw else pwClient) ≠ (if p = 0 then pw else pwClient) := by
    fin_cases p <;> simp [partner, hne, hne.symm]
  exact fapake_two_newKey_poll_abort sampleKey (keyDom := keyDom) chosen₁ chosen₂ hcor (hgr p)
    (hgr (partner p)) rfl rfl
    (fapake_freshOutcome_mismatch hdiff (hcor (partner p)) (hgr (partner p))
      (hpw p) (hpw (partner p)))
    (fapake_freshOutcome_mismatch
      (recQ := { honestRec (Key := Key) uid pwClient p with outcome := some .abort })
      (by simpa [partner_partner] using hdiff.symm)
      (by simp [hcor]) (by simp [partner_partner]) (by simp [hpw])
      (by simpa [partner_partner, APAKEState.sessionPassword] using hpw p))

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
  refine ⟨fun q => by fin_cases q <;> assumption, fun q => by fin_cases q <;> assumption,
    fun q => by fin_cases q <;> simp [intRec, APAKEState.sessionPassword, hfile]⟩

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
    (chosen₁ chosen₂ : Option Key) (keyDom : ℕ → Key → Bool := fun _ _ => true) :
    (do
      let (_, s₁) ← fapakeOnBackdoor sampleKey (.newKey sid first chosen₁) s keyDom
      let (_, s₂) ← fapakeOnBackdoor sampleKey (.newKey sid (partner first) chosen₂) s₁ keyDom
      return ((fapakeOnInput first (.poll sid) s₂).1,
        (fapakeOnInput (partner first) (.poll sid) s₂).1)).eval =
    PMF.pure (some (APAKEOutput.abort), some (APAKEOutput.abort)) := by
  obtain ⟨hcor, hgr, hpw⟩ := intRec_props p hs hc hfile hrec0 hrec1
  have hstP : (intRec (Key := Key) uid pw p p).status = .interrupted := by simp [intRec]
  have hstQ : (intRec (Key := Key) uid pw p (partner p)).status = .fresh := by
    simp [intRec, ne_partner]
  obtain hfirst | hfirst : first = p ∨ first = partner p := by
    fin_cases p <;> fin_cases first <;> simp [partner]
  · subst first
    refine fapake_two_newKey_poll_abort sampleKey (keyDom := keyDom) chosen₁ chosen₂ hcor (hgr p)
      (hgr (partner p)) rfl rfl (by simp [hstP]) ?_
    rw [hstQ]
    exact fapake_freshOutcome_interrupted
      (recQ := { intRec (Key := Key) uid pw p p with outcome := some .abort }) (pw := pw)
      (by simp [hcor]) (by simp [partner_partner]) hstP (by simp [hpw])
  · subst first
    refine fapake_two_newKey_poll_abort sampleKey (keyDom := keyDom) chosen₁ chosen₂ hcor
      (hgr (partner p)) (hgr (partner (partner p))) rfl rfl ?_ (by simp [partner_partner, hstP])
    rw [hstQ]
    exact fapake_freshOutcome_interrupted (by simpa [partner_partner] using hcor p)
      (by simpa [partner_partner] using hgr p) hstP (hpw (partner p))

/-! ### Reachable-state key-domain enforcement -/

/-- Key-domain invariant: every session key stored in `s` satisfies `keyDom s.secParam k = true`. -/
@[expose] def APAKEState.KeysInDomain {Key : Type} (keyDom : ℕ → Key → Bool)
    (s : APAKEState Key) : Prop :=
  ∀ p sid rec k, s.getRecord p sid = some rec → rec.outcome = some (.key k) →
    keyDom s.secParam k = true

private theorem keysInDomain_setRecord {Key : Type} {keyDom : ℕ → Key → Bool} {s : APAKEState Key}
    (hs : s.KeysInDomain keyDom) (p : Fin 2) (sid : PAKESessionId) (r : APAKESessionRecord Key)
    (hr : ∀ k, r.outcome = some (.key k) → keyDom s.secParam k = true) :
    (s.setRecord p sid r).KeysInDomain keyDom := by
  intro p' sid' rec k hget hout
  rw [APAKEState.getRecord_setRecord] at hget
  split_ifs at hget with h
  · exact hr k (Option.some.inj hget ▸ hout)
  · exact hs p' sid' rec k hget hout

/-- Every party-input step of `fapakeOnInput` preserves `secParam` and `KeysInDomain keyDom`. -/
theorem fapakeOnInput_preserves_keysInDomain {Key : Type} {keyDom : ℕ → Key → Bool}
    (i : Fin 2) (x : APAKEInput) (s : APAKEState Key) (hs : s.KeysInDomain keyDom) :
    (fapakeOnInput i x s).2.secParam = s.secParam ∧
      (fapakeOnInput i x s).2.KeysInDomain keyDom := by
  dsimp only [fapakeOnInput]
  split
  · exact ⟨rfl, hs⟩
  · cases x with
    | poll _ => exact ⟨rfl, hs⟩
    | storePwdFile uid pw =>
      dsimp only
      cases s.getFile uid <;> exact ⟨rfl, hs⟩
    | compromiseFile uid =>
      dsimp only
      split_ifs
      · cases s.getFile uid <;> exact ⟨rfl, hs⟩
      · exact ⟨rfl, hs⟩
    | serverSession sid uid =>
      dsimp only
      split_ifs
      · cases s.getFile uid
        · exact ⟨rfl, hs⟩
        · cases s.getRecord 0 sid
          · exact ⟨rfl, keysInDomain_setRecord hs 0 sid _ (fun _ h => by cases h)⟩
          · exact ⟨rfl, hs⟩
      · exact ⟨rfl, hs⟩
    | clientSession sid uid pw =>
      dsimp only
      split_ifs
      · cases s.getRecord 1 sid
        · exact ⟨rfl, keysInDomain_setRecord hs 1 sid _ (fun _ h => by cases h)⟩
        · exact ⟨rfl, hs⟩
      · exact ⟨rfl, hs⟩

private theorem freshPartnerOutcome_keysInDomain {Key : Type} {keyDom : ℕ → Key → Bool}
    {s : APAKEState Key} (hs : s.KeysInDomain keyDom) (p : Fin 2) (sid : PAKESessionId)
    (rec : APAKESessionRecord Key) {k : Key}
    (hfo : s.freshPartnerOutcome p sid rec = some (.key k)) :
    keyDom s.secParam k = true := by
  dsimp only [APAKEState.freshPartnerOutcome] at hfo
  split_ifs at hfo <;> try cases hfo
  cases hpr : s.getRecord (partner p) sid with
  | none => simp [hpr] at hfo
  | some prec =>
    cases hpw : s.sessionPassword p rec <;> simp only [hpr, hpw] at hfo
    · cases hfo
    · split_ifs at hfo <;> try cases hfo
      rcases ho : prec.outcome with _ | (k' | _)
      · simp [ho] at hfo
      · simp only [ho, Option.some.injEq, APAKEOutput.key.injEq] at hfo
        exact hfo ▸ hs (partner p) sid prec k' hpr ho
      · simp [ho] at hfo

private theorem fapakeOnBackdoor_newKey_keysInDomain {Key : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (hdom : ∀ κ' k, k ∈ (sampleKey κ').eval.support → keyDom κ' k = true)
    (sid : PAKESessionId) (p : Fin 2) (chosenKey? : Option Key) (s : APAKEState Key)
    (hs : s.KeysInDomain keyDom) {r : APAKEBackR × APAKEState Key}
    (hr : r ∈ (fapakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s keyDom).eval.support) :
    r.2.secParam = s.secParam ∧ r.2.KeysInDomain keyDom := by
  dsimp only [fapakeOnBackdoor] at hr
  rcases hrec : s.getRecord p sid with _ | rec <;> simp only [hrec] at hr
  · supp_cases hr
    exact ⟨rfl, hs⟩
  · split_ifs at hr with hdone
    · supp_cases hr
      exact ⟨rfl, hs⟩
    · cases hst : rec.status <;> simp only [hst] at hr
      · cases hfo : s.freshPartnerOutcome p sid rec <;> simp only [hfo] at hr
        · supp_cases hr with ⟨k, hk, rfl⟩
          exact ⟨rfl, keysInDomain_setRecord hs p sid _
            fun _ hk' => APAKEOutput.key.inj (Option.some.inj hk') ▸ hdom s.secParam k hk⟩
        · supp_cases hr
          exact ⟨rfl, keysInDomain_setRecord hs p sid _
            fun _ hk => freshPartnerOutcome_keysInDomain hs p sid rec (Option.some.inj hk ▸ hfo)⟩
      · supp_cases hr
        refine ⟨rfl, keysInDomain_setRecord hs p sid _ fun k hk => ?_⟩
        cases chosenKey? <;> try cases hk
        dsimp only at hk
        split_ifs at hk with hkd
        · exact APAKEOutput.key.inj (Option.some.inj hk) ▸ hkd
        · cases hk
      · supp_cases hr
        exact ⟨rfl, keysInDomain_setRecord hs p sid _ (fun _ h => by cases h)⟩

/-- Every backdoor transition of `fapakeOnBackdoor` preserves `secParam` and
`KeysInDomain keyDom` whenever fresh keys drawn by `sampleKey` satisfy `keyDom`. -/
theorem fapakeOnBackdoor_preserves_keysInDomain {Key : Type}
    (sampleKey : ℕ → ProbComp Key) (keyDom : ℕ → Key → Bool)
    (hdom : ∀ κ' k, k ∈ (sampleKey κ').eval.support → keyDom κ' k = true)
    (q : APAKEBackQ Key) (s : APAKEState Key) (hs : s.KeysInDomain keyDom)
    {r : APAKEBackR × APAKEState Key}
    (hr : r ∈ (fapakeOnBackdoor sampleKey q s keyDom).eval.support) :
    r.2.secParam = s.secParam ∧ r.2.KeysInDomain keyDom := by
  cases q with
  | newKey sid p chosenKey? =>
    exact fapakeOnBackdoor_newKey_keysInDomain sampleKey keyDom hdom sid p chosenKey? s hs hr
  | abort sid p =>
    supp_cases hr [fapakeOnBackdoor]
    cases s.getRecord p sid <;> try exact ⟨rfl, hs⟩
    dsimp only
    split_ifs <;> first
      | exact ⟨rfl, keysInDomain_setRecord hs p sid _ (fun _ h => by cases h)⟩
      | exact ⟨rfl, hs⟩
  | testPwd sid p _ =>
    supp_cases hr [fapakeOnBackdoor]
    cases hrec : s.getRecord p sid <;> try exact ⟨rfl, hs⟩
    dsimp only
    split_ifs <;> try exact ⟨rfl, hs⟩
    cases s.sessionPassword p _ <;> try exact ⟨rfl, hs⟩
    dsimp only
    split_ifs <;>
      exact ⟨rfl, keysInDomain_setRecord hs p sid _ (fun k hk => hs p sid _ k hrec hk)⟩
  | impersonate sid uid =>
    supp_cases hr [fapakeOnBackdoor]
    cases s.getFile uid <;> try exact ⟨rfl, hs⟩
    cases hrec : s.getRecord 1 sid <;> try exact ⟨rfl, hs⟩
    dsimp only
    split_ifs <;> first
      | exact ⟨rfl, keysInDomain_setRecord hs 1 sid _ (fun k hk => hs 1 sid _ k hrec hk)⟩
      | exact ⟨rfl, hs⟩
  | stealPwdFile uid =>
    supp_cases hr [fapakeOnBackdoor]
    cases s.serverCorrupt <;> try exact ⟨rfl, hs⟩
    cases s.getFile uid <;> exact ⟨rfl, hs⟩
  | _ =>
    supp_cases hr [fapakeOnBackdoor]
    exact ⟨rfl, hs⟩

/-- **Reachable-state key-domain invariant for `fapake`:** whenever `sampleKey κ'` produces only
keys satisfying `keyDom κ'`, every state `s'` reachable from `init κ C` across an arbitrary routed
execution `prog` preserves `s'.secParam = κ` and `s'.KeysInDomain keyDom`, and every non-abort key
returned by `poll` satisfies `keyDom κ k = true`. -/
theorem fapake_keys_mem_domain {Key α : Type} (sampleKey : ℕ → ProbComp Key)
    (keyDom : ℕ → Key → Bool)
    (hdom : ∀ κ' k, k ∈ (sampleKey κ').eval.support → keyDom κ' k = true)
    (κ : ℕ) (C : Finset (Fin 2)) (prog : APAKEProg Key α)
    {s₀ : APAKEState Key} (hs₀ : s₀ ∈ ((fapake sampleKey keyDom).init κ C).eval.support)
    {a : α} {s' : APAKEState Key}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleKey keyDom).toProtocol κ C)).runFrom prog s₀)).support) :
    s'.secParam = κ ∧ s'.KeysInDomain keyDom ∧
      ∀ i sid k, (fapakeOnInput i (.poll sid) s').1 = some (.key k) → keyDom κ k = true := by
  have hinit : s₀.secParam = κ ∧ s₀.KeysInDomain keyDom := by
    supp_cases hs₀ [fapake]
    exact ⟨rfl, fun _ _ _ _ h _ => by cases h⟩
  have hinv := corruptRouter_ideal_invariant_of_mem_support_runFrom (fapake sampleKey keyDom) κ C
    (fun _ => True) (fun s => s.secParam = κ ∧ s.KeysInDomain keyDom)
    (fun i inp s₁ _ _ ⟨hsp, hkd⟩ _ hr => by
      supp_cases hr [fapake, StateT.run]
      have h := fapakeOnInput_preserves_keysInDomain i inp s₁ hkd
      exact ⟨h.1.trans hsp, h.2⟩)
    (fun i inp s₁ _ _ ⟨hsp, hkd⟩ _ hr => by
      supp_cases hr [fapake, StateT.run]
      have h := fapakeOnInput_preserves_keysInDomain i inp s₁ hkd
      exact ⟨h.1.trans hsp, h.2⟩)
    (fun bq s₁ _ ⟨hsp, hkd⟩ _ hr => by
      have h := fapakeOnBackdoor_preserves_keysInDomain sampleKey keyDom hdom bq s₁ hkd hr
      exact ⟨h.1.trans hsp, h.2⟩)
    prog (ProbOracleComp.QueriesSatisfy.of_forall (fun _ => trivial) prog) hinit hx
  refine ⟨hinv.1, hinv.2, fun i sid k hpoll => ?_⟩
  dsimp only [fapakeOnInput] at hpoll
  split_ifs at hpoll
  cases hrec : s'.getRecord i sid with
  | none => simp [hrec] at hpoll
  | some rec =>
    simp only [hrec, Option.bind_some] at hpoll
    exact hinv.1 ▸ hinv.2 i sid rec k hrec hpoll

/-- **Reachable-state key-length invariant for `fapakeUniform`:** across any routed execution `prog`
from `init κ C`, every session key stored in `fapakeUniform keyLen` or returned by `poll` has exact
length `keyLen κ` (for both freshly sampled keys and adversary-chosen compromised keys). -/
theorem fapakeUniform_keys_length {α : Type} (keyLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : APAKEProg (List Bool) α)
    {s₀ : APAKEState (List Bool)} (hs₀ : s₀ ∈ ((fapakeUniform keyLen).init κ C).eval.support)
    {a : α} {s' : APAKEState (List Bool)}
    (hx : (a, s') ∈ (Machine.closeEval
      ((corruptRouter C ((fapakeUniform keyLen).toProtocol κ C)).runFrom prog s₀)).support) :
    (∀ p sid rec k, s'.getRecord p sid = some rec → rec.outcome = some (.key k) →
      k.length = keyLen κ) ∧
    (∀ i sid k, (fapakeOnInput i (.poll sid) s').1 = some (.key k) → k.length = keyLen κ) := by
  obtain ⟨hsp, hkd, hpoll⟩ := fapake_keys_mem_domain
    (fun κ' => BitString.uniformBits (keyLen κ')) (fun κ' k => decide (k.length = keyLen κ'))
    (fun κ' k hk => decide_eq_true (BitString.length_of_mem_support_uniformList
      (by simpa only [BitString.eval_uniformBits] using hk)))
    κ C prog hs₀ hx
  exact ⟨fun p sid rec k hrec hout => of_decide_eq_true (hsp ▸ hkd p sid rec k hrec hout),
    fun i sid k hp => of_decide_eq_true (hpoll i sid k hp)⟩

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
    cases h1 : s₁.getFile uid <;> cases h2 : s₂.getFile uid <;>
      first | exact heq | simp [h1, h2] at hf
    exact ⟨heq.secParam_eq, heq.serverCorrupt_eq, heq.clientCorrupt_eq,
      by simp [heq.serverCorrupt_eq, heq.fileViews_eq], heq.sessionViews_eq⟩

/-- Opening a client session for `(sid, uid)` with two different passwords preserves `ViewEquiv`. -/
theorem APAKEState.ViewEquiv.clientSession {Key : Type} {s₁ s₂ : APAKEState Key}
    (heq : s₁.ViewEquiv s₂) (sid : PAKESessionId) (uid : APAKEUserId) (pw₁ pw₂ : List Bool) :
    (fapakeOnInput 1 (.clientSession sid uid pw₁) s₁).2.ViewEquiv
      (fapakeOnInput 1 (.clientSession sid uid pw₂) s₂).2 := by
  have hcorr : s₁.isCorrupt 1 = s₂.isCorrupt 1 := by
    simp only [APAKEState.isCorrupt, heq.serverCorrupt_eq, heq.clientCorrupt_eq]
  dsimp only [fapakeOnInput]
  rw [hcorr]
  split
  · exact heq
  · simp only [↓reduceIte]
    have hv := heq.getView_eq 1 sid
    simp only [APAKEState.getView] at hv
    cases h1 : s₁.getRecord 1 sid <;> cases h2 : s₂.getRecord 1 sid <;>
      first | exact heq | simp [h1, h2] at hv
    exact ⟨heq.secParam_eq, heq.serverCorrupt_eq, heq.clientCorrupt_eq, heq.fileViews_eq,
      by simp [APAKESessionRecord.toView, heq.sessionViews_eq]⟩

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

private theorem completeStep_setOutcome {Key : Type} {sid : PAKESessionId} {p : Fin 2}
    {s : APAKEState Key} {rec : APAKESessionRecord Key} (hrec : s.getRecord p sid = some rec)
    (hdone : rec.outcome.isSome = false) (out : APAKEOutput Key) :
    let rec' := { rec with outcome := some out }
    s.CompleteStep sid p (.keyDelivered (some rec'.toView), s.setRecord p sid rec') := by
  refine ⟨by simp [APAKEState.getView, hrec, APAKESessionRecord.toView], rfl, rfl, rfl, rfl, ?_⟩
  simp [APAKEState.getView, hrec, APAKESessionRecord.toView, hdone]

private theorem apake_abort_completeStep {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (sid : PAKESessionId) (p : Fin 2) (s : APAKEState Key)
    {res : APAKEBackR × APAKEState Key}
    (hres : res ∈ (fapakeOnBackdoor sampleKey (.abort sid p) s keyDom).eval.support) :
    s.CompleteStep sid p res := by
  supp_cases hres [fapakeOnBackdoor]
  cases hrec : s.getRecord p sid with
  | none => simp [APAKEState.CompleteStep, APAKEState.getView, hrec]
  | some rec =>
    cases ho : rec.outcome with
    | none => simpa [ho] using completeStep_setOutcome hrec (by simp [ho]) .abort
    | some _ => simp [APAKEState.CompleteStep, APAKEState.getView, hrec, ho,
        APAKESessionRecord.toView]

private theorem apake_newKey_completeStep {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (sid : PAKESessionId) (p : Fin 2) (chosenKey? : Option Key)
    (s : APAKEState Key) {res : APAKEBackR × APAKEState Key}
    (hres : res ∈ (fapakeOnBackdoor sampleKey (.newKey sid p chosenKey?) s keyDom).eval.support) :
    s.CompleteStep sid p res := by
  rcases mem_support_fapakeOnBackdoor_newKey sampleKey sid p chosenKey? s hres with
    ⟨hrec, rfl⟩ | ⟨rec, hrec, hdone, rfl⟩ | ⟨rec, out, hrec, hdone, rfl⟩
  · simp [APAKEState.CompleteStep, APAKEState.getView, hrec]
  · simp [APAKEState.CompleteStep, APAKEState.getView, hrec, APAKESessionRecord.toView, hdone]
  · exact completeStep_setOutcome hrec hdone out

private theorem apake_backdoor_step_viewEquiv {Key : Type} (sampleKey : ℕ → ProbComp Key)
    {keyDom : ℕ → Key → Bool} (q : APAKEBackQ Key) (hq : (!q.isPasswordTest) = true)
    {a₁ a₂ : APAKEState Key} (hEq : a₁.ViewEquiv a₂)
    {res₁ res₂ : APAKEBackR × APAKEState Key}
    (h₁ : res₁ ∈ (fapakeOnBackdoor sampleKey q a₁ keyDom).eval.support)
    (h₂ : res₂ ∈ (fapakeOnBackdoor sampleKey q a₂ keyDom).eval.support) :
    res₁.1 = res₂.1 ∧ res₁.2.ViewEquiv res₂.2 := by
  cases q with
  | listFiles | listSessions | readFile _ | readSession _ _ =>
    supp_cases h₁ [fapakeOnBackdoor]
    supp_cases h₂ [fapakeOnBackdoor]
    exact ⟨by simp [hEq.fileViews_eq, hEq.sessionViews_eq, hEq.getFile_map_eq, hEq.getView_eq], hEq⟩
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
          by simp [hEq.fileViews_eq], hEq.sessionViews_eq⟩⟩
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
    {s₁ s₂ : APAKEState Key} (heq : s₁.ViewEquiv s₂)
    (keyDom : ℕ → Key → Bool := fun _ _ => true) :
    (ProbOracleComp.runWith (fun q s => (fapakeOnBackdoor sampleKey q s keyDom).eval) prog s₁).map
      Prod.fst =
    (ProbOracleComp.runWith (fun q s => (fapakeOnBackdoor sampleKey q s keyDom).eval) prog s₂).map
      Prod.fst :=
  ProbOracleComp.runWith_map_fst_eq_of_rel_of_queries
    (fun q s => (fapakeOnBackdoor sampleKey q s keyDom).eval) (fun q => !q.isPasswordTest)
    APAKEState.ViewEquiv
    (fun q hq {_ _} hEq _ h₁ _ h₂ => apake_backdoor_step_viewEquiv sampleKey q hq hEq h₁ h₂)
    prog hno heq

/-! ### Finite non-vacuity and boundary witnesses -/

private abbrev sampleFin4 : ℕ → ProbComp (Fin 4) := fun _ => ProbComp.unifFin 3

private theorem mem_support_fapake_pure (κ : ℕ) (C : Finset (Fin 2)) (s : APAKEState (Fin 4)) :
    ((), s) ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleFin4).toProtocol κ C)).runFrom (pure ()) s)).support := by
  let s' : (corruptRouter C ((fapake sampleFin4).toProtocol κ C)).State := s
  exact show ((), s') ∈ (Machine.closeEval
      ((corruptRouter C ((fapake sampleFin4).toProtocol κ C)).runFrom (pure ()) s')).support by
    rw [Machine.runFrom_pure, Machine.mem_support_closeEval_pure]

private theorem apake_example_setup {Key : Type} (κ : ℕ) (uid : APAKEUserId)
    (sid : PAKESessionId) (pw pwC : List Bool) :
    let s₀ : APAKEState Key := { secParam := κ, serverCorrupt := false, clientCorrupt := false }
    let s₁ := (fapakeOnInput 0 (.storePwdFile uid pw) s₀).2
    let s₂ := (fapakeOnInput 0 (.serverSession sid uid) s₁).2
    let s₃ := (fapakeOnInput 1 (.clientSession sid uid pwC) s₂).2
    s₃.serverCorrupt = false ∧ s₃.clientCorrupt = false ∧
    s₃.getFile uid = some { password := pw, compromised := false } ∧
    s₃.getRecord 0 sid = some { uid := uid, password := none } ∧
    s₃.getRecord 1 sid = some { uid := uid, password := some pwC } := by
  intro s₀ s₁ s₂ s₃
  have hs₁ : s₁ = s₀.setFile uid { password := pw, compromised := false } := rfl
  have hs₂ : s₂ = s₁.setRecord 0 sid { uid := uid, password := none } := by
    have hcor : s₁.isCorrupt 0 = false := rfl
    have hf : s₁.getFile uid = some { password := pw, compromised := false } := by simp [hs₁]
    have hr0 : s₁.getRecord 0 sid = none := rfl
    simp [s₂, fapakeOnInput, hcor, hf, hr0]
  have hs₃ : s₃ = s₂.setRecord 1 sid { uid := uid, password := some pwC } := by
    have hr1 : s₂.getRecord 1 sid = none := by
      simp only [hs₂, APAKEState.getRecord_setRecord, show (1 : Fin 2) ≠ 0 by decide,
        false_and, ↓reduceIte]
      rfl
    have hcor : s₂.isCorrupt 1 = false := by
      rw [hs₂, APAKEState.isCorrupt_setRecord]
      rfl
    simp [s₃, fapakeOnInput, hcor, hr1]
  refine ⟨hs₃ ▸ hs₂ ▸ hs₁ ▸ rfl, hs₃ ▸ hs₂ ▸ hs₁ ▸ rfl, by simp [hs₃, hs₂, hs₁],
    by simp [hs₃, hs₂, show (0 : Fin 2) ≠ 1 by decide], by simp [hs₃]⟩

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
  obtain ⟨hs, hc, hf, h0, h1⟩ := apake_example_setup (Key := Fin 4) 2 uid sid pw pw
  exact fapake_honest_registered_key_agreement sampleFin4 s₃ sid uid pw (compromised := false) 0
    hs hc hf h0 h1 none none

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
  obtain ⟨hs, hc, hf, h0, h1⟩ := apake_example_setup (Key := Fin 4) 2 uid sid [true] [false]
  exact fapake_honest_mismatch_aborts sampleFin4 s₃ sid uid (compromised := false)
    (by decide : ([false] : List Bool) ≠ [true]) 0 hs hc hf h0 h1 none none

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
  obtain ⟨hs, hc, hf, h0, h1⟩ := apake_example_setup (Key := Fin 4) 2 uid sid pw pw
  have h0' : s₃.getRecord 0 sid = some { uid := uid, password := none } := h0
  have h1' : s₃.getRecord 1 sid = some { uid := uid, password := some pw } := h1
  refine ⟨fapake_interrupted_aborts sampleFin4 sInt sid uid pw (compromised := false) 0 1
    hs hc (by simpa [sInt]) (by simp [sInt]) (by simp [sInt, show (1 : Fin 2) ≠ 0 by decide, h1'])
    none none, ?_⟩
  simp [fapakeOnBackdoor, h0', APAKESessionRecord.toView]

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
  have hs₁ : s₁ = s₀.setFile uid₁ { password := [true], compromised := false } := rfl
  have hs₂ : s₂ = s₁.setFile uid₂ { password := [false], compromised := false } := rfl
  have hs₃ : s₃ = s₂.setRecord 1 sid { uid := uid₂, password := some [false] } := rfl
  have hf1 : s₃.getFile uid₁ = some { password := [true], compromised := false } := by
    simp [hs₃, hs₂, hs₁, hne]
  have hf2 : s₃.getFile uid₂ = some { password := [false], compromised := false } := by
    simp [hs₃, hs₂]
  have hs₄ : s₄ = s₃.setFile uid₁ { password := [true], compromised := true } := by
    simp [s₄, fapakeOnInput, hf1, show s₃.isCorrupt 0 = false from rfl]
  have hu₂ : s₃.IsUncompromised uid₂ := fun f hf => Option.some.inj (hf2 ▸ hf) ▸ rfl
  obtain ⟨_, _, hoff₂, himp₂⟩ := fapake_compromise_isolation sampleFin4 2 ∅ hne
    (pure ()) (OracleComp.QueriesSatisfy.pure ()) rfl hu₂ (mem_support_fapake_pure 2 ∅ s₄)
    [false] sid
  exact ⟨rfl, rfl, by simp [fapakeOnBackdoor, hs₄], by
    change s₃.getRecord 1 sid = _
    simp [hs₃], hoff₂, himp₂⟩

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
  have hs2 : s₂ = s₁.setRecord 1 sid { uid := uid, password := some [true] } := rfl
  have hf : s₂.getFile uid = some { password := [true], compromised := true } := rfl
  have hrec : s₂.getRecord 1 sid = some { uid := uid, password := some [true] } := by simp [hs2]
  have himp : fapakeOnBackdoor sampleFin4 (.impersonate sid uid) s₂ =
      pure (.testResult true, s₃) := by
    simpa using fapake_impersonate_spec sampleFin4 s₂ sid uid [true] [true] hf hrec
  obtain ⟨htp, _⟩ := fapake_testPwd_impersonate_mutex sampleFin4 2 {0} (pure ()) s₂ sid uid
    [true] [true] hf hrec (r₁ := .testResult true) (by simp [himp])
    (mem_support_fapake_pure 2 {0} s₃) [true] uid
  exact ⟨rfl, rfl, himp, htp⟩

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
  have hs2 : s₂ = s₁.setRecord 1 sid { uid := uid, password := some [true] } := rfl
  have hrec : s₂.getRecord 1 sid = some { uid := uid, password := some [true] } := by simp [hs2]
  have htp : fapakeOnBackdoor sampleFin4 (.testPwd sid 1 [false]) s₂ =
      pure (.testResult false, s₃) := by
    simp [fapakeOnBackdoor, hrec, APAKEState.sessionPassword, s₃]
  obtain ⟨_, himp⟩ := fapake_testPwd_blocks_impersonate sampleFin4 2 {0} (pure ()) s₂ sid
    { uid := uid, password := some [true] } hrec rfl [false] (r₁ := .testResult false)
    (by simp [htp]) (mem_support_fapake_pure 2 {0} s₃) [true] uid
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
    repeat refine OracleComp.QueriesSatisfy.bind (OracleComp.QueriesSatisfy.query rfl) fun _ => ?_
    exact OracleComp.QueriesSatisfy.pure _
  exact fapake_backdoor_hides_password sampleFin4 prog hprog
    ((heq₀.storePwdFile 0 uid [true] [false]).clientSession sid uid [true] [false])

/-- Positive and negative key-domain witnesses for `fapakeUniform (fun _ => 128)` at `κ = 128`:
under `C = {0}` (after `impersonate`) and `C = ∅` (after matching `testPwd`), an in-domain
128-bit adversary-chosen key is accepted while out-of-domain keys `[]` and
`List.replicate 10000 false` abort. -/
private example :
    let uid : APAKEUserId := ⟨[true]⟩
    let sid : PAKESessionId := ⟨[false]⟩
    let pw : List Bool := [true, false]
    let kGood : List Bool := List.replicate 128 false
    let kLong : List Bool := List.replicate 10000 false
    let F := fapakeUniform (fun _ => 128)
    let sC0 : APAKEState (List Bool) :=
      { secParam := 128, serverCorrupt := true, clientCorrupt := false }
    let sC0₁ := (fapakeOnInput 1 (.clientSession sid uid pw)
      (fapakeOnInput 1 (.storePwdFile uid pw) sC0).2).2
    let sC0Comp := sC0₁.setRecord 1 sid { uid := uid, password := some pw, status := .compromised }
    let sEmpty : APAKEState (List Bool) :=
      { secParam := 128, serverCorrupt := false, clientCorrupt := false }
    let sEmpty₁ := (fapakeOnInput 1 (.clientSession sid uid pw)
      (fapakeOnInput 0 (.storePwdFile uid pw) sEmpty).2).2
    let sEmptyComp :=
      sEmpty₁.setRecord 1 sid { uid := uid, password := some pw, status := .compromised }
    F.onBackdoor (.impersonate sid uid) sC0₁ = pure (.testResult true, sC0Comp) ∧
    (do
      let (_, s') ← F.onBackdoor (.newKey sid 1 (some kGood)) sC0Comp
      return (fapakeOnInput 1 (.poll sid) s').1) = pure (some (.key kGood)) ∧
    (do
      let (_, s') ← F.onBackdoor (.newKey sid 1 (some [])) sC0Comp
      return (fapakeOnInput 1 (.poll sid) s').1) = pure (some .abort) ∧
    (do
      let (_, s') ← F.onBackdoor (.newKey sid 1 (some kLong)) sC0Comp
      return (fapakeOnInput 1 (.poll sid) s').1) = pure (some .abort) ∧
    F.onBackdoor (.testPwd sid 1 pw) sEmpty₁ = pure (.testResult true, sEmptyComp) ∧
    (do
      let (_, s') ← F.onBackdoor (.newKey sid 1 (some [])) sEmptyComp
      return (fapakeOnInput 1 (.poll sid) s').1) = pure (some .abort) := by
  intro uid sid pw kGood kLong F sC0 sC0₁ sC0Comp sEmpty sEmpty₁ sEmptyComp
  have hsC0₁ : sC0₁ = (sC0.setFile uid { password := pw, compromised := true }).setRecord 1 sid
      { uid := uid, password := some pw } := rfl
  have hsEmpty₁ : sEmpty₁ =
      (sEmpty.setFile uid { password := pw, compromised := false }).setRecord 1 sid
        { uid := uid, password := some pw } := rfl
  have hkGood : kGood.length = 128 := List.length_replicate
  have hkLong : kLong.length = 10000 := List.length_replicate
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hsr : ∀ (s : APAKEState (List Bool)) p sid r,
      (s.setRecord p sid r).clientCorrupt = s.clientCorrupt := fun _ _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F, fapakeUniform, fapake, fapakeOnBackdoor, sC0Comp, hsC0₁]
  · simp [F, fapakeUniform, fapake, fapakeOnBackdoor, fapakeOnInput, APAKEState.isCorrupt,
      APAKEState.setFile, hsr, h10, sC0Comp, hsC0₁, sC0, hkGood]
  · simp [F, fapakeUniform, fapake, fapakeOnBackdoor, fapakeOnInput, APAKEState.isCorrupt,
      APAKEState.setFile, hsr, h10, sC0Comp, hsC0₁, sC0]
  · simp [F, fapakeUniform, fapake, fapakeOnBackdoor, fapakeOnInput, APAKEState.isCorrupt,
      APAKEState.setFile, hsr, h10, sC0Comp, hsC0₁, sC0, hkLong]
  · simp [F, fapakeUniform, fapake, fapakeOnBackdoor, APAKEState.sessionPassword, sEmptyComp,
      hsEmpty₁]
  · simp [F, fapakeUniform, fapake, fapakeOnBackdoor, fapakeOnInput, APAKEState.isCorrupt,
      APAKEState.setFile, hsr, h10, sEmptyComp, hsEmpty₁, sEmpty]

end Cslib.Crypto.Protocols.UC.APAKE
