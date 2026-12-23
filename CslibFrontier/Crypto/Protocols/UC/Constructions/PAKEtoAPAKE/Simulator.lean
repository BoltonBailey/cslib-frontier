/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.Protocol

/-!
# Local Programmable-RO Simulator for `PAKE-to-aPAKE`

This module defines the dummy-adversary simulator `pakeToApakeSim` used to prove positive UC
realizations of static-corruption `fapake` variants (`APAKE.lean`; downstream realization proofs
tracked in #18075) by the salted-hash `PAKE-to-aPAKE` compiler (`Protocol.lean`):

* **`pakeToApakeSim` (Local programmable-RO `(fpake, fro)`-hybrid simulator):** Simulates the
  network, `fpakeBundle`, and `froBits` interfaces of `pakeToApakeLocalProtocol` (and
  `pakeToApakeStaticProtocol`) across all four static corruption sets `C ⊆ Fin 2` using at most `7`
  oracle/sample calls per activation (`pakeToApakeSim_polyBounded`).
  - Lazily samples simulated `(salt, rw)` password files when a registered user is first exposed.
  - Synchronizes `pakeOrder` with `fapake.listSessions` so `fpake.listSessions` matches real
    insertion order bit-for-bit across arbitrary server/client interleavings.
  - Under server corruption (`0 ∈ C`), translates adversary `fro` queries on `(uid, salt, pw')`
    into `fapake.offlineTestPwd` (programming `roCache` with `f.rw` on a hit) and translates
    `fpake.testPwd sid 1 f.rw` into `fapake.impersonate sid uid`.
  - Extracts online `fpake.testPwd` guesses from `roCache` into `fapake.testPwd` and enforces
    simultaneous directional key confirmation via `fapake.newKey` / `fapake.abort`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.SimFileRec`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.SimServerRec`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.SimClientRec`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.PAKEtoAPAKESimState`: simulator state records.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSim`: local programmable-RO dummy-adversary
  simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeSim_polyBounded`: constant polynomial call
  budget `Polynomial.C 7` for `pakeToApakeSim`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc)

/-! ### 1. Shared simulator state records and helpers -/

/-- Simulated password file `(salt, rw)` lazily sampled by the simulator for a registered user. -/
structure SimFileRec : Type where
  /-- Simulated registration salt. -/
  salt : List Bool
  /-- Simulated hardened verifier `rw`. -/
  rw : List Bool
  deriving DecidableEq, Repr

/-- Simulated honest server `0` session record tracking `fpake` status, bundle, and confirmation. -/
structure SimServerRec : Type where
  /-- Target user identifier. -/
  uid : APAKEUserId
  /-- Salt copied from `uid`'s simulated password file. -/
  salt : List Bool
  /-- Mirror of `(0, sid)`'s `fpake` interference status. -/
  pakeStatus : PAKEStatus := .fresh
  /-- Mirror of `(0, sid)`'s delivered `fpake` bundle (once `fpake.newKey` ran). -/
  pakeBundle : Option PAKEKeyBundle := none
  /-- Whether `deliverClientConfirm` has already finalized server `0` on `sid`. -/
  confirmed : Bool := false
  deriving DecidableEq, Repr

/-- Simulated honest client `1` session record after `deliverSalt`. -/
structure SimClientRec : Type where
  /-- Target user identifier. -/
  uid : APAKEUserId
  /-- Salt delivered by the adversary via `deliverSalt`. -/
  salt : List Bool
  /-- Mirror of `(1, sid)`'s `fpake` interference status. -/
  pakeStatus : PAKEStatus := .fresh
  /-- Mirror of `(1, sid)`'s delivered `fpake` bundle (once `fpake.newKey` ran). -/
  pakeBundle : Option PAKEKeyBundle := none
  /-- Whether `deliverServerConfirm` has already finalized client `1` on `sid`. -/
  confirmed : Bool := false
  deriving DecidableEq, Repr

/-- State of the local programmable-RO simulator `pakeToApakeSim`. -/
structure PAKEtoAPAKESimState : Type where
  /-- Security parameter captured at initialization. -/
  secParam : ℕ
  /-- Whether server `0` is statically corrupted (`0 ∈ C`). -/
  serverCorrupt : Bool
  /-- Whether client `1` is statically corrupted (`1 ∈ C`). -/
  clientCorrupt : Bool
  /-- Lazily sampled simulated password files indexed by `APAKEUserId`. -/
  files : List (APAKEUserId × SimFileRec) := []
  /-- Simulated programmable local RO cache. -/
  roCache : List (PAKEtoAPAKEHashQuery × List Bool) := []
  /-- Simulated honest server `0` sessions indexed by `PAKESessionId`. -/
  serverSessions : List (PAKESessionId × SimServerRec) := []
  /-- Simulated honest client `1` sessions (post-`deliverSalt`) indexed by `PAKESessionId`. -/
  clientSessions : List (PAKESessionId × SimClientRec) := []
  /-- Insertion-ordered `fpake` session keys mirroring real `fpake.sessions` order. -/
  pakeOrder : List PAKESessionKey := []
  deriving DecidableEq, Repr

/-- Look up the simulated file for `uid`. -/
@[expose] def PAKEtoAPAKESimState.getFile (s : PAKEtoAPAKESimState) (uid : APAKEUserId) :
    Option SimFileRec :=
  s.files.lookup uid

/-- Upsert the simulated file for `uid`. -/
@[expose] def PAKEtoAPAKESimState.setFile (s : PAKEtoAPAKESimState) (uid : APAKEUserId)
    (f : SimFileRec) : PAKEtoAPAKESimState :=
  { s with files := upsertAssoc uid f s.files }

/-- Look up simulated honest server `0` record for `sid`. -/
@[expose] def PAKEtoAPAKESimState.getServer (s : PAKEtoAPAKESimState) (sid : PAKESessionId) :
    Option SimServerRec :=
  s.serverSessions.lookup sid

/-- Upsert simulated honest server `0` record for `sid`. -/
@[expose] def PAKEtoAPAKESimState.setServer (s : PAKEtoAPAKESimState) (sid : PAKESessionId)
    (r : SimServerRec) : PAKEtoAPAKESimState :=
  { s with serverSessions := upsertAssoc sid r s.serverSessions }

/-- Look up simulated honest client `1` record for `sid`. -/
@[expose] def PAKEtoAPAKESimState.getClient (s : PAKEtoAPAKESimState) (sid : PAKESessionId) :
    Option SimClientRec :=
  s.clientSessions.lookup sid

/-- Upsert simulated honest client `1` record for `sid`. -/
@[expose] def PAKEtoAPAKESimState.setClient (s : PAKEtoAPAKESimState) (sid : PAKESessionId)
    (r : SimClientRec) : PAKEtoAPAKESimState :=
  { s with clientSessions := upsertAssoc sid r s.clientSessions }

/-- Append `k` to `pakeOrder` if not already present. -/
@[expose] def PAKEtoAPAKESimState.addPakeKey (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    PAKEtoAPAKESimState :=
  if k ∈ s.pakeOrder then s else { s with pakeOrder := s.pakeOrder ++ [k] }

/-- Flush all server session keys `(0, sid)` appearing in an `fapake.listSessions` snapshot into
`pakeOrder` in order, preserving any existing entries. -/
@[expose] def PAKEtoAPAKESimState.flushServerKeys (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) : PAKEtoAPAKESimState :=
  views.foldl (fun acc e => if e.1.party = 0 then acc.addPakeKey e.1 else acc) s

/-- Simulated `fpake` metadata view of `k : PAKESessionKey` (defaulting newly-flushed untouched
server sessions to `{ status := .fresh, completed := false }`). -/
@[expose] def PAKEtoAPAKESimState.pakeViewOf (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    PAKEPartyView :=
  if k.party = 0 then
    match s.getServer k.sid with
    | some r => { status := r.pakeStatus, completed := r.pakeBundle.isSome }
    | none => { status := .fresh, completed := false }
  else
    match s.getClient k.sid with
    | some r => { status := r.pakeStatus, completed := r.pakeBundle.isSome }
    | none => { status := .fresh, completed := false }

/-- Search an association list of `(PAKEtoAPAKEHashQuery, List Bool)` pairs for a password `pw`
whose query `(uid, salt, pw)` maps to `rwGuess`. -/
@[expose] def findHashPreimage (uid : APAKEUserId) (salt rwGuess : List Bool)
    (entries : List (PAKEtoAPAKEHashQuery × List Bool)) : Option (List Bool) :=
  (entries.find? fun e => e.1.uid == uid && e.1.salt == salt && e.2 == rwGuess).map (·.1.pw)

/-! ### 2. Shared call-bounded simulator primitives -/

/-- Ideal-functionality backdoor specification shared by local and global simulators. -/
abbrev APAKEIdealNetSpec :
    RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)) → Type :=
  netSpec (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
    (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR)

/-- Issue an ideal `fapake` backdoor query through `lift` and extract its `APAKEBackR` payload
(`1` call). -/
@[expose] def queryIdealBackdoor {ι : Type} {Spec : ι → Type}
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (bq : APAKEBackQ (List Bool)) : ProbOracleComp Spec (Option APAKEBackR) := do
  let r ← lift (.inr bq)
  return match r with
    | .inr br => some br
    | .inl _ => none

@[local grind .] private theorem isQueryBounded_pure {ι α : Type} {spec : OracleSpec ι}
    (a : α) (n : ℕ) : OracleComp.IsQueryBounded (pure a : OracleComp spec α) n :=
  OracleComp.IsCostBounded.pure a n

private theorem isQueryBounded_idealQuery (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) :
    OracleComp.IsQueryBounded (ProbOracleComp.query (spec := APAKEIdealNetSpec) q) 1 :=
  OracleComp.IsCostBounded.query (Sum.inr q)

local grind_pattern isQueryBounded_idealQuery =>
  ProbOracleComp.query (spec := APAKEIdealNetSpec) q

private theorem isQueryBounded_sample_uniformBits {ι : Type} {Spec : ι → Type}
    (k : ℕ) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := Spec) (BitString.uniformBits k)) 1 :=
  Machine.isQueryBounded_sample (BitString.uniformBits_isQueryBounded k)

local grind_pattern isQueryBounded_sample_uniformBits =>
  ProbOracleComp.sample (spec := Spec) (BitString.uniformBits k)

private theorem isQueryBounded_sample_keyBundle {ι : Type} {Spec : ι → Type}
    (keyLen kcLen : ℕ → ℕ) (κ : ℕ) :
    OracleComp.IsQueryBounded
      (ProbOracleComp.sample (spec := Spec) (sampleKeyBundle keyLen kcLen κ)) 3 :=
  Machine.isQueryBounded_sample (sampleKeyBundle_isQueryBounded keyLen kcLen κ)

local grind_pattern isQueryBounded_sample_keyBundle =>
  ProbOracleComp.sample (spec := Spec) (sampleKeyBundle keyLen kcLen κ)

private theorem isQueryBounded_bind_sub {ι α β : Type} {spec : OracleSpec ι}
    {m : OracleComp spec α} {f : α → OracleComp spec β} {k n : ℕ}
    (hm : OracleComp.IsQueryBounded m k) (hk : k ≤ n)
    (hf : ∀ x, OracleComp.IsQueryBounded (f x) (n - k)) :
    OracleComp.IsQueryBounded (m >>= f) n :=
  (hm.bind hf).mono (by omega)

local grind_pattern isQueryBounded_bind_sub =>
  OracleComp.IsQueryBounded (m >>= f) n, OracleComp.IsQueryBounded m k

private theorem queryIdealBackdoor_isQueryBounded {ι : Type} {Spec : ι → Type}
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (hlift : ∀ q, OracleComp.IsQueryBounded (lift q) 1)
    (bq : APAKEBackQ (List Bool)) :
    OracleComp.IsQueryBounded (queryIdealBackdoor lift bq) 1 := by
  unfold queryIdealBackdoor
  grind

local grind_pattern queryIdealBackdoor_isQueryBounded => queryIdealBackdoor lift bq

/-- Lazily ensure `s.getFile uid` is populated whenever `uid` is registered in `fapake` (`≤ 3`
calls: `readFile`, `salt` draw, `rw` draw). -/
@[expose] def simEnsureFile {ι : Type} {Spec : ι → Type}
    (saltLen outLen : ℕ → ℕ)
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (uid : APAKEUserId) (s : PAKEtoAPAKESimState) :
    ProbOracleComp Spec (Option SimFileRec × PAKEtoAPAKESimState) :=
  match s.getFile uid with
  | some f => pure (some f, s)
  | none => do
    let br ← queryIdealBackdoor lift (.readFile uid)
    match br with
    | some (.fileStatus (some _)) =>
      let salt ← ProbOracleComp.sample (BitString.uniformBits (saltLen s.secParam))
      let rw ← ProbOracleComp.sample (BitString.uniformBits (outLen s.secParam))
      let f : SimFileRec := { salt := salt, rw := rw }
      return (some f, s.setFile uid f)
    | _ => return (none, s)

private theorem simEnsureFile_isQueryBounded {ι : Type} {Spec : ι → Type}
    (saltLen outLen : ℕ → ℕ)
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (hlift : ∀ q, OracleComp.IsQueryBounded (lift q) 1)
    (uid : APAKEUserId) (s : PAKEtoAPAKESimState) :
    OracleComp.IsQueryBounded (simEnsureFile saltLen outLen lift uid s) 3 := by
  unfold simEnsureFile
  grind (gen := 14)

local grind_pattern simEnsureFile_isQueryBounded => simEnsureFile saltLen outLen lift uid s

/-- Flush newly started honest server sessions `(0, sid)` from `fapake.listSessions` into
`s.pakeOrder` (`1` call). -/
@[expose] def simSyncServerOrder {ι : Type} {Spec : ι → Type}
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (s : PAKEtoAPAKESimState) : ProbOracleComp Spec PAKEtoAPAKESimState := do
  let br ← queryIdealBackdoor lift .listSessions
  return match br with
    | some (.sessionList views) => s.flushServerKeys views
    | _ => s

private theorem simSyncServerOrder_isQueryBounded {ι : Type} {Spec : ι → Type}
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (hlift : ∀ q, OracleComp.IsQueryBounded (lift q) 1)
    (s : PAKEtoAPAKESimState) :
    OracleComp.IsQueryBounded (simSyncServerOrder lift s) 1 := by
  unfold simSyncServerOrder
  grind

local grind_pattern simSyncServerOrder_isQueryBounded => simSyncServerOrder lift s

/-- Lazily ensure honest server session `(0, sid)` is materialized in `s.serverSessions` whenever
`0 ∉ C` and `fapake` has an active server session on `sid` (`≤ 4` calls). Calling `listSessions`
also flushes all server keys `(0, sid')` into `s.pakeOrder` in exact `fapake.sessions` insertion
order. -/
@[expose] def simEnsureServer {ι : Type} {Spec : ι → Type}
    (saltLen outLen : ℕ → ℕ)
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (sid : PAKESessionId) (s : PAKEtoAPAKESimState) :
    ProbOracleComp Spec (Option SimServerRec × PAKEtoAPAKESimState) :=
  if s.serverCorrupt then pure (none, s)
  else match s.getServer sid with
    | some r => pure (some r, s)
    | none => do
      let br ← queryIdealBackdoor lift .listSessions
      match br with
      | some (.sessionList views) =>
        let s₀ := s.flushServerKeys views
        match views.lookup { party := 0, sid := sid } with
        | some view =>
          let (mf, s₁) ← simEnsureFile saltLen outLen lift view.uid s₀
          let salt := match mf with | some f => f.salt | none => []
          let r : SimServerRec := { uid := view.uid, salt := salt }
          return (some r, s₁.setServer sid r)
        | none => return (none, s₀)
      | _ => return (none, s)

private theorem simEnsureServer_isQueryBounded {ι : Type} {Spec : ι → Type}
    (saltLen outLen : ℕ → ℕ)
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (hlift : ∀ q, OracleComp.IsQueryBounded (lift q) 1)
    (sid : PAKESessionId) (s : PAKEtoAPAKESimState) :
    OracleComp.IsQueryBounded (simEnsureServer saltLen outLen lift sid s) 4 := by
  unfold simEnsureServer
  grind (gen := 14)

local grind_pattern simEnsureServer_isQueryBounded => simEnsureServer saltLen outLen lift sid s

/-- Shared outer-network handler for `PAKEtoAPAKENetQ` (`≤ 5` calls per activation). -/
@[expose] def simHandleOuterNet {ι : Type} {Spec : ι → Type}
    (saltLen outLen : ℕ → ℕ)
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (nq : PAKEtoAPAKENetQ) (s : PAKEtoAPAKESimState) :
    ProbOracleComp Spec (PAKEtoAPAKENetR × PAKEtoAPAKESimState) :=
  match nq with
  | .readPwdFile uid =>
    if s.serverCorrupt then do
      let (mf, s₁) ← simEnsureFile saltLen outLen lift uid s
      return (.pwdFile (mf.map fun f => (f.salt, f.rw)), s₁)
    else pure (.pwdFile none, s)
  | .readServerSalt sid =>
    if s.serverCorrupt then pure (.serverSalt none, s)
    else do
      let (msv, s₁) ← simEnsureServer saltLen outLen lift sid s
      return (.serverSalt (msv.map fun r => (r.uid, r.salt)), s₁)
  | .deliverSalt sid salt =>
    if s.clientCorrupt then pure (.ack false, s)
    else match s.getClient sid with
      | some _ => pure (.ack false, s)
      | none => do
        let br ← queryIdealBackdoor lift .listSessions
        match br with
        | some (.sessionList views) =>
          let s₁ := s.flushServerKeys views
          match views.lookup { party := 1, sid := sid } with
          | some view =>
            let r : SimClientRec := { uid := view.uid, salt := salt }
            let s₂ := (s₁.setClient sid r).addPakeKey { party := 1, sid := sid }
            return (.ack true, s₂)
          | none => return (.ack false, s₁)
        | _ => return (.ack false, s)
  | .readServerConfirm sid =>
    if s.serverCorrupt then pure (.confirmTag none, s)
    else do
      let (msv, s₁) ← simEnsureServer saltLen outLen lift sid s
      return (.confirmTag (msv.bind fun r => r.pakeBundle.map PAKEKeyBundle.kcS), s₁)
  | .readClientConfirm sid =>
    if s.clientCorrupt then pure (.confirmTag none, s)
    else
      pure (.confirmTag ((s.getClient sid).bind fun r => r.pakeBundle.map PAKEKeyBundle.kcC), s)
  | .deliverServerConfirm sid tagS =>
    if s.clientCorrupt then pure (.ack false, s)
    else match s.getClient sid with
      | none => pure (.ack false, s)
      | some cl =>
        if cl.confirmed then pure (.ack false, s)
        else match cl.pakeBundle with
          | none => pure (.ack false, s)
          | some b₁ =>
            let sMarked := s.setClient sid { cl with confirmed := true }
            match cl.pakeStatus with
            | .compromised => do
              let _ ← queryIdealBackdoor lift
                (if tagS = b₁.kcS then .newKey sid 1 (some b₁.key) else .abort sid 1)
              return (.ack true, sMarked)
            | .interrupted => do
              let _ ← queryIdealBackdoor lift (.abort sid 1)
              return (.ack true, sMarked)
            | .fresh => do
              let (msv, s₁) ← simEnsureServer saltLen outLen lift sid sMarked
              let accept : Bool := match msv with
                | some sv =>
                  match sv.pakeBundle with
                  | some b₀ =>
                    decide (sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧ sv.salt = cl.salt ∧
                      tagS = b₀.kcS)
                  | none => false
                | none => false
              let _ ← queryIdealBackdoor lift (if accept then .newKey sid 1 none else .abort sid 1)
              return (.ack true, s₁)
  | .deliverClientConfirm sid tagC =>
    if s.serverCorrupt then pure (.ack false, s)
    else do
      let (msv, s₁) ← simEnsureServer saltLen outLen lift sid s
      match msv with
      | none => return (.ack false, s₁)
      | some sv =>
        if sv.confirmed then return (.ack false, s₁)
        else match sv.pakeBundle with
          | none => return (.ack false, s₁)
          | some b₀ =>
            let sMarked := s₁.setServer sid { sv with confirmed := true }
            match sv.pakeStatus with
            | .compromised => do
              let _ ← queryIdealBackdoor lift
                (if tagC = b₀.kcC then .newKey sid 0 (some b₀.key) else .abort sid 0)
              return (.ack true, sMarked)
            | .interrupted => do
              let _ ← queryIdealBackdoor lift (.abort sid 0)
              return (.ack true, sMarked)
            | .fresh =>
              let accept : Bool :=
                if sMarked.clientCorrupt then false
                else match sMarked.getClient sid with
                  | some cl =>
                    match cl.pakeBundle with
                    | some b₁ =>
                      decide (cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧ cl.salt = sv.salt ∧
                        tagC = b₁.kcC)
                    | none => false
                  | none => false
              do
                let _ ← queryIdealBackdoor lift
                  (if accept then .newKey sid 0 none else .abort sid 0)
                return (.ack true, sMarked)

/-- `simHandleOuterNet` issues at most `5` oracle/sample calls when `lift` costs `1`. -/
private theorem simHandleOuterNet_isQueryBounded {ι : Type} {Spec : ι → Type}
    (saltLen outLen : ℕ → ℕ)
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (hlift : ∀ q, OracleComp.IsQueryBounded (lift q) 1)
    (nq : PAKEtoAPAKENetQ) (s : PAKEtoAPAKESimState) :
    OracleComp.IsQueryBounded (simHandleOuterNet saltLen outLen lift nq s) 5 := by
  cases nq <;> dsimp only [simHandleOuterNet] <;> grind (gen := 14)

local grind_pattern simHandleOuterNet_isQueryBounded => simHandleOuterNet saltLen outLen lift nq s

/-- Shared `fpakeBundle` backdoor handler parameterized by the ideal query lifting `lift` and
online password-guess extractor `extractGuess`. Uses at most `7` calls when `extractGuess` uses
at most `1` call. -/
@[expose] def simHandlePakeBackdoor {ι : Type} {Spec : ι → Type}
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (extractGuess : APAKEUserId → List Bool → List Bool → PAKEtoAPAKESimState →
      ProbOracleComp Spec (Option (List Bool)))
    (bq : PAKEBackQ PAKEKeyBundle) (s : PAKEtoAPAKESimState) :
    ProbOracleComp Spec (PAKEBackR × PAKEtoAPAKESimState) :=
  match bq with
  | .listSessions => do
    let s₁ ← simSyncServerOrder lift s
    return (.sessionList (s₁.pakeOrder.map fun k => (k, s₁.pakeViewOf k)), s₁)
  | .readSession sid p =>
    if p = 0 then do
      let (msv, s₁) ← simEnsureServer saltLen outLen lift sid s
      return (.sessionView (msv.map fun r =>
        { status := r.pakeStatus, completed := r.pakeBundle.isSome }), s₁)
    else
      pure (.sessionView ((s.getClient sid).map fun r =>
        { status := r.pakeStatus, completed := r.pakeBundle.isSome }), s)
  | .testPwd sid p rwGuess =>
    if p = 0 then do
      let (msv, s₁) ← simEnsureServer saltLen outLen lift sid s
      match msv with
      | none => return (.testResult false, s₁)
      | some sv =>
        if sv.pakeStatus == .fresh && sv.pakeBundle.isNone then
          let mpw ← extractGuess sv.uid sv.salt rwGuess s₁
          match mpw with
          | some pwGuess =>
            let br ← queryIdealBackdoor lift (.testPwd sid 0 pwGuess)
            let ok := match br with | some (.testResult b) => b | _ => false
            let st : PAKEStatus := if ok then .compromised else .interrupted
            return (.testResult ok, s₁.setServer sid { sv with pakeStatus := st })
          | none =>
            return (.testResult false, s₁.setServer sid { sv with pakeStatus := .interrupted })
        else return (.testResult false, s₁)
    else
      match s.getClient sid with
      | none => pure (.testResult false, s)
      | some cl =>
        if cl.pakeStatus == .fresh && cl.pakeBundle.isNone then
          let runClientTestPwd (s' : PAKEtoAPAKESimState) := do
            let mpw ← extractGuess cl.uid cl.salt rwGuess s'
            match mpw with
            | some pwGuess =>
              let br ← queryIdealBackdoor lift (.testPwd sid 1 pwGuess)
              let ok := match br with | some (.testResult b) => b | _ => false
              let st : PAKEStatus := if ok then .compromised else .interrupted
              return (.testResult ok, s'.setClient sid { cl with pakeStatus := st })
            | none =>
              return (.testResult false, s'.setClient sid { cl with pakeStatus := .interrupted })
          if s.serverCorrupt then do
            let (mf, s₁) ← simEnsureFile saltLen outLen lift cl.uid s
            match mf with
            | some f =>
              if f.salt == cl.salt && f.rw == rwGuess then
                let br ← queryIdealBackdoor lift (.impersonate sid cl.uid)
                let ok := match br with | some (.testResult b) => b | _ => false
                let st : PAKEStatus := if ok then .compromised else .interrupted
                return (.testResult ok, s₁.setClient sid { cl with pakeStatus := st })
              else runClientTestPwd s₁
            | none => runClientTestPwd s₁
          else runClientTestPwd s
        else pure (.testResult false, s)
  | .newKey sid p chosen? =>
    if p = 0 then do
      let (msv, s₁) ← simEnsureServer saltLen outLen lift sid s
      match msv with
      | none => return (.keyDelivered none, s₁)
      | some sv =>
        if sv.pakeBundle.isSome then
          return (.keyDelivered (some { status := sv.pakeStatus, completed := true }), s₁)
        else
          let b ← match sv.pakeStatus, chosen? with
            | .compromised, some c => pure c
            | _, _ => ProbOracleComp.sample (sampleKeyBundle keyLen kcLen s₁.secParam)
          let sv' := { sv with pakeBundle := some b }
          return (.keyDelivered (some { status := sv'.pakeStatus, completed := true }),
            s₁.setServer sid sv')
    else
      match s.getClient sid with
      | none => pure (.keyDelivered none, s)
      | some cl =>
        if cl.pakeBundle.isSome then
          pure (.keyDelivered (some { status := cl.pakeStatus, completed := true }), s)
        else do
          let b ← match cl.pakeStatus, chosen? with
            | .compromised, some c => pure c
            | _, _ => ProbOracleComp.sample (sampleKeyBundle keyLen kcLen s.secParam)
          let cl' := { cl with pakeBundle := some b }
          return (.keyDelivered (some { status := cl'.pakeStatus, completed := true }),
            s.setClient sid cl')

/-- `simHandlePakeBackdoor` issues at most `7` oracle/sample calls when `lift` and
`extractGuess` each cost `1`. -/
private theorem simHandlePakeBackdoor_isQueryBounded {ι : Type} {Spec : ι → Type}
    (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (lift : (q : RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool))) →
      ProbOracleComp Spec (APAKEIdealNetSpec q))
    (hlift : ∀ q, OracleComp.IsQueryBounded (lift q) 1)
    (extractGuess : APAKEUserId → List Bool → List Bool → PAKEtoAPAKESimState →
      ProbOracleComp Spec (Option (List Bool)))
    (hextract : ∀ uid salt rw s, OracleComp.IsQueryBounded (extractGuess uid salt rw s) 1)
    (bq : PAKEBackQ PAKEKeyBundle) (s : PAKEtoAPAKESimState) :
    OracleComp.IsQueryBounded
      (simHandlePakeBackdoor saltLen outLen keyLen kcLen lift extractGuess bq s) 7 := by
  cases bq <;> dsimp only [simHandlePakeBackdoor] <;> grind (gen := 18)

local grind_pattern simHandlePakeBackdoor_isQueryBounded =>
  simHandlePakeBackdoor saltLen outLen keyLen kcLen lift extractGuess bq s

/-! ### 3. Local programmable-RO dummy-adversary simulator (`pakeToApakeSim`) -/

/-- Simulated local random-oracle evaluation with lazy programming on `0 ∈ C` (`≤ 5` calls). -/
@[expose] def simEvalLocalRO (saltLen outLen : ℕ → ℕ)
    (hq : PAKEtoAPAKEHashQuery) (s : PAKEtoAPAKESimState) :
    ProbOracleComp APAKEIdealNetSpec (List Bool × PAKEtoAPAKESimState) :=
  match s.roCache.lookup hq with
  | some v => pure (v, s)
  | none =>
    if s.serverCorrupt then do
      let (mf, s₁) ← simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) hq.uid s
      match mf with
      | some f =>
        if f.salt = hq.salt then
          let br ← queryIdealBackdoor (fun q => ProbOracleComp.query q)
            (.offlineTestPwd hq.uid hq.pw)
          match br with
          | some (.testResult true) =>
            return (f.rw, { s₁ with roCache := (hq, f.rw) :: s₁.roCache })
          | _ =>
            let v ← ProbOracleComp.sample (BitString.uniformBits (outLen s₁.secParam))
            return (v, { s₁ with roCache := (hq, v) :: s₁.roCache })
        else
          let v ← ProbOracleComp.sample (BitString.uniformBits (outLen s₁.secParam))
          return (v, { s₁ with roCache := (hq, v) :: s₁.roCache })
      | none =>
        let v ← ProbOracleComp.sample (BitString.uniformBits (outLen s₁.secParam))
        return (v, { s₁ with roCache := (hq, v) :: s₁.roCache })
    else do
      let v ← ProbOracleComp.sample (BitString.uniformBits (outLen s.secParam))
      return (v, { s with roCache := (hq, v) :: s.roCache })

private theorem simEvalLocalRO_isQueryBounded (saltLen outLen : ℕ → ℕ)
    (hq : PAKEtoAPAKEHashQuery) (s : PAKEtoAPAKESimState) :
    OracleComp.IsQueryBounded (simEvalLocalRO saltLen outLen hq s) 5 := by
  unfold simEvalLocalRO
  grind (gen := 16)

local grind_pattern simEvalLocalRO_isQueryBounded => simEvalLocalRO saltLen outLen hq s

/-- Dummy-adversary simulator for the local programmable-RO `(fpake, fro)`-hybrid `PAKE-to-aPAKE`
compiler across all four static corruption sets `C ⊆ Fin 2`. -/
@[expose] def pakeToApakeSim (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    Adversary 2
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
      (RoutedNetQ 2 APAKEInput (APAKEBackQ (List Bool)))
      (RoutedNetR (APAKEOutput (List Bool)) APAKEBackR) :=
  fun κ C =>
    { State := PAKEtoAPAKESimState
      init := pure {
        secParam := κ
        serverCorrupt := decide ((0 : Fin 2) ∈ C)
        clientCorrupt := decide ((1 : Fin 2) ∈ C)
      }
      handle q s :=
        match q with
        | .inl _ => pure (.inl none, s)
        | .inr (.outer nq) => do
          let (nr, s') ← simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q) nq s
          return (.inr (.inl nr), s')
        | .inr (.sub j sq) =>
          match j, sq with
          | 0, .inl _ => pure (.inr (.inr ⟨0, .inl none⟩), s)
          | 0, .inr bq => do
            let (br, s') ← simHandlePakeBackdoor saltLen outLen keyLen kcLen
              (fun q => ProbOracleComp.query q)
              (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache))
              bq s
            return (.inr (.inr ⟨0, .inr br⟩), s')
          | 1, .inl (i, hq) =>
            if i ∈ C then do
              let (v, s') ← simEvalLocalRO saltLen outLen hq s
              return (.inr (.inr ⟨1, .inl (some v)⟩), s')
            else pure (.inr (.inr ⟨1, .inl none⟩), s)
          | 1, .inr hq => do
            let (v, s') ← simEvalLocalRO saltLen outLen hq s
            return (.inr (.inr ⟨1, .inr v⟩), s') }

/-- `pakeToApakeSim` has constant polynomial call budget `Polynomial.C 7`. -/
theorem pakeToApakeSim_polyBounded (saltLen outLen keyLen kcLen : ℕ → ℕ) :
    (pakeToApakeSim saltLen outLen keyLen kcLen).PolyBounded (Polynomial.C 7) := by
  intro κ C
  rw [Polynomial.eval_C]
  refine ⟨OracleComp.IsCostBounded.pure _ 7, fun q s => ?_⟩
  rcases q with ⟨_, _⟩ | (nq | ⟨j, sq⟩)
  · exact OracleComp.IsCostBounded.pure _ 7
  · dsimp only [pakeToApakeSim, StateT.run]
    grind
  · fin_cases j <;> rcases sq with ⟨_, _⟩ | _ <;> dsimp only [pakeToApakeSim, StateT.run] <;> grind

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

end
