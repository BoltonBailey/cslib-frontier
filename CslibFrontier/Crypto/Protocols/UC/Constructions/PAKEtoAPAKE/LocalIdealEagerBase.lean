/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Eager-File Ideal Game Definitions and Subroutine Simulation Lemmas (Hop 1 Base)

This module defines the eager ideal game (`EagerIdealState`, `eagerIdealInit`, `idealEagerStep`)
for local programmable-RO `PAKE-to-aPAKE` (`allowEnvCompromise = false`) together with the
ideal-world invariant (`IdealLocalInv`), the probabilistic lazy-to-eager relation (`eagerRelate`),
and the core file/server/RO subroutine simulation lemmas (`bind_simEnsureFile_step`,
`bind_simEnsureServer_step`, `simEvalLocalRO_bind`).

`LocalIdealEagerSteps.lean` proves the per-operation Hop 1 step simulations and
`LocalIdealEager.lean` assembles `eval_idealLocal_eq_idealEager`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.EagerIdealState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eagerIdealInit`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealEagerStep`: state, initial state, and single-step
  `PMF` handler of the eager ideal game.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.IdealLocalInv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eagerRelate`: ideal invariant and lazy-to-eager relation.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalInit_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalInv_setRecord_existing`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalInv_setServer_same`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalInv_setClient_same`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.idealLocalInv_flushServerKeys`: invariant initialization
  and preservation under session and flush updates.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.bind_simEnsureFile_step`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.bind_simEnsureServer_step`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.simEvalLocalRO_bind`: Hop 1 subroutine simulation lemmas
  for `simEnsureFile`, `simEnsureServer`, and `simEvalLocalRO`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc map_fst_upsertAssoc_of_mem
  nodup_map_fst_upsertAssoc)

/-! ### 1. Eager ideal game state and handler -/

/-- State of the eager ideal game (Hop 1): password files `(pw, { salt, rw })` are sampled eagerly
at `storePwdFile`, and honest server sessions / `pakeOrder` are populated eagerly at
`serverSession`. -/
structure EagerIdealState : Type where
  /-- Registered user passwords and simulated `(salt, rw)` records. -/
  files : APAKEUserId → Option (List Bool × SimFileRec)
  /-- Adversary-queried simulated local RO cache (matching `s.roCache` bit-for-bit). -/
  roCache : List (PAKEtoAPAKEHashQuery × List Bool)
  /-- Ideal `fapake` session table as a lookup function. -/
  fSessions : PAKESessionKey → Option (APAKESessionRecord (List Bool))
  /-- Eagerly materialized honest server `0` simulator sessions. -/
  simServers : PAKESessionId → Option SimServerRec
  /-- Honest client `1` simulator sessions (post-`deliverSalt`). -/
  simClients : PAKESessionId → Option SimClientRec
  /-- Eagerly flushed `fpake` session-key insertion order. -/
  pakeOrder : List PAKESessionKey

/-- Initial state of the eager ideal game. -/
@[expose] def eagerIdealInit : EagerIdealState :=
  { files := fun _ => none
    roCache := []
    fSessions := fun _ => none
    simServers := fun _ => none
    simClients := fun _ => none
    pakeOrder := [] }

/-- Effective password of `(p, rec)` in `EagerIdealState`. -/
@[expose] def EagerIdealState.sessionPassword (e : EagerIdealState) (p : Fin 2)
    (rec : APAKESessionRecord (List Bool)) : Option (List Bool) :=
  if p = 0 then (e.files rec.uid).map Prod.fst else rec.password

/-- Outcome plan for completing a `fresh` session `(p, sid)` in `EagerIdealState`. -/
@[expose] def EagerIdealState.freshPartnerOutcome (C : Finset (Fin 2)) (e : EagerIdealState)
    (p : Fin 2) (sid : PAKESessionId) (rec : APAKESessionRecord (List Bool)) :
    Option (APAKEOutput (List Bool)) :=
  if partner p ∈ C then some .abort
  else
    match e.fSessions (PAKESessionKey.mk (partner p) sid), e.sessionPassword p rec with
    | some prec, some pw =>
      if prec.uid == rec.uid && prec.status == .fresh &&
          e.sessionPassword (partner p) prec == some pw then
        match prec.outcome with
        | some (.key k) => some (.key k)
        | _ => none
      else some .abort
    | _, _ => some .abort

/-- Simulated `fpake` metadata view of `k : PAKESessionKey` in `EagerIdealState`. -/
@[expose] def EagerIdealState.pakeViewOf (e : EagerIdealState) (k : PAKESessionKey) :
    PAKEPartyView :=
  if k.party = 0 then
    match e.simServers k.sid with
    | some r => { status := r.pakeStatus, completed := r.pakeBundle.isSome }
    | none => { status := .fresh, completed := false }
  else
    match e.simClients k.sid with
    | some r => { status := r.pakeStatus, completed := r.pakeBundle.isSome }
    | none => { status := .fresh, completed := false }

/-- Apply `fapake.abort sid p` to `e.fSessions`. -/
@[expose] def EagerIdealState.applyAbort (e : EagerIdealState) (sid : PAKESessionId) (p : Fin 2) :
    EagerIdealState :=
  match e.fSessions (PAKESessionKey.mk p sid) with
  | some rec =>
    if rec.outcome.isNone then
      { e with fSessions := (Function.update e.fSessions (PAKESessionKey.mk p sid)
          (some { rec with outcome := some .abort })) }
    else e
  | none => e

/-- Apply `fapake.newKey sid p chosen?` to `e.fSessions`. -/
@[expose] noncomputable def EagerIdealState.applyNewKey (keyLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (e : EagerIdealState) (sid : PAKESessionId) (p : Fin 2)
    (chosen? : Option (List Bool)) : PMF EagerIdealState :=
  match e.fSessions (PAKESessionKey.mk p sid) with
  | none => PMF.pure e
  | some rec =>
    if rec.outcome.isSome then PMF.pure e
    else
      let fixedOut : Option (APAKEOutput (List Bool)) :=
        match rec.status with
        | .compromised => some (chosen?.elim .abort .key)
        | .interrupted => some .abort
        | .fresh => e.freshPartnerOutcome C p sid rec
      match fixedOut with
      | some out =>
        PMF.pure { e with fSessions := (Function.update e.fSessions (PAKESessionKey.mk p sid)
          (some { rec with outcome := some out })) }
      | none =>
        (BitString.uniformList (keyLen κ)).map fun k =>
          { e with fSessions := (Function.update e.fSessions (PAKESessionKey.mk p sid)
              (some { rec with outcome := some (.key k) })) }

/-- Apply `fapake.testPwd sid p pwGuess` to `e.fSessions`, returning `(matched, e')`. -/
@[expose] def EagerIdealState.applyTestPwd (e : EagerIdealState) (sid : PAKESessionId) (p : Fin 2)
    (pwGuess : List Bool) : Bool × EagerIdealState :=
  match e.fSessions (PAKESessionKey.mk p sid) with
  | some rec =>
    if rec.status == .fresh && rec.outcome.isNone then
      match e.sessionPassword p rec with
      | some pw =>
        let ok := pwGuess == pw
        let st : PAKEStatus := if ok then .compromised else .interrupted
        (ok, { e with fSessions := (Function.update e.fSessions (PAKESessionKey.mk p sid)
          (some { rec with status := st })) })
      | none => (false, e)
    else (false, e)
  | none => (false, e)

/-- Apply `fapake.impersonate sid uid` to `e.fSessions` (under `0 ∈ C`), returning `(ok, e')`. -/
@[expose] def EagerIdealState.applyImpersonate (C : Finset (Fin 2)) (e : EagerIdealState)
    (sid : PAKESessionId) (uid : APAKEUserId) : Bool × EagerIdealState :=
  match e.files uid, e.fSessions (PAKESessionKey.mk 1 sid) with
  | some (pwReg, _), some rec =>
    if decide ((0 : Fin 2) ∈ C) && rec.uid == uid && rec.status == .fresh && rec.outcome.isNone then
      let ok := rec.password == some pwReg
      let st : PAKEStatus := if ok then .compromised else .interrupted
      (ok, { e with fSessions := (Function.update e.fSessions (PAKESessionKey.mk 1 sid)
        (some { rec with status := st })) })
    else (false, e)
  | _, _ => (false, e)

/-- Eager local-RO evaluation matching `simEvalLocalRO` without lazy `simEnsureFile` draws. -/
@[expose] noncomputable def evalEagerRO (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (e : EagerIdealState) : PMF (List Bool × EagerIdealState) :=
  match e.roCache.lookup hq with
  | some v => PMF.pure (v, e)
  | none =>
    let programmed? : Option (List Bool) :=
      if (0 : Fin 2) ∈ C then
        match e.files hq.uid with
        | some (pwReg, sf) =>
          if sf.salt = hq.salt ∧ hq.pw = pwReg then some sf.rw else none
        | none => none
      else none
    match programmed? with
    | some rw => PMF.pure (rw, { e with roCache := (hq, rw) :: e.roCache })
    | none =>
      (BitString.uniformList (outLen κ)).map fun v =>
        (v, { e with roCache := (hq, v) :: e.roCache })

/-- Single-step `PMF` handler of the eager ideal game (Hop 1). -/
@[expose] noncomputable def idealEagerStep (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (e : EagerIdealState) : PMF (PAKEtoAPAKELocalExecSpec q × EagerIdealState) :=
  match q with
  | .inl (i, x) =>
    if i ∈ C then PMF.pure (none, e)
    else match x with
      | .storePwdFile uid pw =>
        match e.files uid with
        | some _ => PMF.pure (none, e)
        | none =>
          (BitString.uniformList (saltLen κ)).bind fun salt =>
            (BitString.uniformList (outLen κ)).map fun rw =>
              (none, { e with files := (Function.update e.files uid
                (some (pw, { salt := salt, rw := rw }))) })
      | .compromiseFile _ => PMF.pure (none, e)
      | .serverSession sid uid =>
        if i = 0 then
          match e.files uid, e.fSessions (PAKESessionKey.mk 0 sid) with
          | some (_, sf), none =>
            let k : PAKESessionKey := PAKESessionKey.mk 0 sid
            let e' : EagerIdealState :=
              { e with
                fSessions := Function.update e.fSessions k (some { uid := uid, password := none })
                simServers := Function.update e.simServers sid
                  (some { uid := uid, salt := sf.salt })
                pakeOrder := if k ∈ e.pakeOrder then e.pakeOrder else e.pakeOrder ++ [k] }
            PMF.pure (none, e')
          | _, _ => PMF.pure (none, e)
        else PMF.pure (none, e)
      | .clientSession sid uid pw =>
        if i = 1 then
          match e.fSessions (PAKESessionKey.mk 1 sid) with
          | none =>
            PMF.pure (none,
              { e with fSessions := (Function.update e.fSessions (PAKESessionKey.mk 1 sid)
                  (some { uid := uid, password := some pw })) })
          | some _ => PMF.pure (none, e)
        else PMF.pure (none, e)
      | .poll sid =>
        PMF.pure ((e.fSessions (PAKESessionKey.mk i sid)).bind APAKESessionRecord.outcome, e)
  | .inr (.inl _) => PMF.pure (.inl none, e)
  | .inr (.inr (.outer nq)) =>
    match nq with
    | .readPwdFile uid =>
      if (0 : Fin 2) ∈ C then
        PMF.pure (.inr (.inl (.pwdFile ((e.files uid).map fun x => (x.2.salt, x.2.rw)))), e)
      else PMF.pure (.inr (.inl (.pwdFile none)), e)
    | .readServerSalt sid =>
      if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.serverSalt none)), e)
      else PMF.pure (.inr (.inl (.serverSalt ((e.simServers sid).map fun r => (r.uid, r.salt)))), e)
    | .deliverSalt sid salt =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), e)
      else match e.simClients sid with
        | some _ => PMF.pure (.inr (.inl (.ack false)), e)
        | none =>
          match e.fSessions (PAKESessionKey.mk 1 sid) with
          | some rec =>
            let r : SimClientRec := { uid := rec.uid, salt := salt }
            let k : PAKESessionKey := PAKESessionKey.mk 1 sid
            let e' : EagerIdealState :=
              { e with
                simClients := Function.update e.simClients sid (some r)
                pakeOrder := if k ∈ e.pakeOrder then e.pakeOrder else e.pakeOrder ++ [k] }
            PMF.pure (.inr (.inl (.ack true)), e')
          | none => PMF.pure (.inr (.inl (.ack false)), e)
    | .readServerConfirm sid =>
      if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), e)
      else PMF.pure
        (.inr (.inl (.confirmTag ((e.simServers sid).bind fun r =>
          r.pakeBundle.map PAKEKeyBundle.kcS))), e)
    | .readClientConfirm sid =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), e)
      else PMF.pure
        (.inr (.inl (.confirmTag ((e.simClients sid).bind fun r =>
          r.pakeBundle.map PAKEKeyBundle.kcC))), e)
    | .deliverServerConfirm sid tagS =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), e)
      else match e.simClients sid with
        | none => PMF.pure (.inr (.inl (.ack false)), e)
        | some cl =>
          if cl.confirmed then PMF.pure (.inr (.inl (.ack false)), e)
          else match cl.pakeBundle with
            | none => PMF.pure (.inr (.inl (.ack false)), e)
            | some b₁ =>
              let eMarked := { e with simClients := (Function.update e.simClients sid
                (some { cl with confirmed := true })) }
              match cl.pakeStatus with
              | .compromised =>
                if tagS = b₁.kcS then
                  (eMarked.applyNewKey keyLen κ C sid 1 (some b₁.key)).map fun e' =>
                    (.inr (.inl (.ack true)), e')
                else PMF.pure (.inr (.inl (.ack true)), eMarked.applyAbort sid 1)
              | .interrupted =>
                PMF.pure (.inr (.inl (.ack true)), eMarked.applyAbort sid 1)
              | .fresh =>
                let accept : Bool :=
                  if (0 : Fin 2) ∈ C then false
                  else match eMarked.simServers sid with
                    | some sv =>
                      match sv.pakeBundle with
                      | some b₀ =>
                        decide (sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧ sv.salt = cl.salt ∧
                          tagS = b₀.kcS)
                      | none => false
                    | none => false
                if accept then
                  (eMarked.applyNewKey keyLen κ C sid 1 none).map fun e' =>
                    (.inr (.inl (.ack true)), e')
                else PMF.pure (.inr (.inl (.ack true)), eMarked.applyAbort sid 1)
    | .deliverClientConfirm sid tagC =>
      if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), e)
      else match e.simServers sid with
        | none => PMF.pure (.inr (.inl (.ack false)), e)
        | some sv =>
          if sv.confirmed then PMF.pure (.inr (.inl (.ack false)), e)
          else match sv.pakeBundle with
            | none => PMF.pure (.inr (.inl (.ack false)), e)
            | some b₀ =>
              let eMarked := { e with simServers := (Function.update e.simServers sid
                (some { sv with confirmed := true })) }
              match sv.pakeStatus with
              | .compromised =>
                if tagC = b₀.kcC then
                  (eMarked.applyNewKey keyLen κ C sid 0 (some b₀.key)).map fun e' =>
                    (.inr (.inl (.ack true)), e')
                else PMF.pure (.inr (.inl (.ack true)), eMarked.applyAbort sid 0)
              | .interrupted =>
                PMF.pure (.inr (.inl (.ack true)), eMarked.applyAbort sid 0)
              | .fresh =>
                let accept : Bool :=
                  if (1 : Fin 2) ∈ C then false
                  else match eMarked.simClients sid with
                    | some cl =>
                      match cl.pakeBundle with
                      | some b₁ =>
                        decide (cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧ cl.salt = sv.salt ∧
                          tagC = b₁.kcC)
                      | none => false
                    | none => false
                if accept then
                  (eMarked.applyNewKey keyLen κ C sid 0 none).map fun e' =>
                    (.inr (.inl (.ack true)), e')
                else PMF.pure (.inr (.inl (.ack true)), eMarked.applyAbort sid 0)
  | .inr (.inr (.sub j sq)) =>
    match j, sq with
    | 0, .inl _ => PMF.pure (.inr (.inr ⟨0, .inl none⟩), e)
    | 0, .inr bq =>
      match bq with
      | .listSessions =>
        PMF.pure (.inr (.inr ⟨0, .inr (.sessionList (e.pakeOrder.map fun k =>
          (k, e.pakeViewOf k)))⟩), e)
      | .readSession sid p =>
        let view? :=
          if p = 0 then
            if (0 : Fin 2) ∈ C then none
            else (e.simServers sid).map fun r =>
              { status := r.pakeStatus, completed := r.pakeBundle.isSome }
          else
            (e.simClients sid).map fun r =>
              { status := r.pakeStatus, completed := r.pakeBundle.isSome }
        PMF.pure (.inr (.inr ⟨0, .inr (.sessionView view?)⟩), e)
      | .testPwd sid p rwGuess =>
        if p = 0 then
          if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), e)
          else match e.simServers sid with
            | none => PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), e)
            | some sv =>
              if sv.pakeStatus == .fresh && sv.pakeBundle.isNone then
                match findHashPreimage sv.uid sv.salt rwGuess e.roCache with
                | some pwGuess =>
                  let (ok, e₁) := e.applyTestPwd sid 0 pwGuess
                  let st : PAKEStatus := if ok then .compromised else .interrupted
                  PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
                    { e₁ with simServers :=
                        (Function.update e₁.simServers sid (some { sv with pakeStatus := st })) })
                | none =>
                  PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩),
                    { e with simServers :=
                        (Function.update e.simServers sid
                          (some { sv with pakeStatus := .interrupted })) })
              else PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), e)
        else
          match e.simClients sid with
          | none => PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), e)
          | some cl =>
            if cl.pakeStatus == .fresh && cl.pakeBundle.isNone then
              let useImpersonate : Bool :=
                if (0 : Fin 2) ∈ C then
                  match e.files cl.uid with
                  | some (_, sf) => sf.salt == cl.salt && sf.rw == rwGuess
                  | none => false
                else false
              if useImpersonate then
                let (ok, e₁) := e.applyImpersonate C sid cl.uid
                let st : PAKEStatus := if ok then .compromised else .interrupted
                PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
                  { e₁ with simClients :=
                      (Function.update e₁.simClients sid (some { cl with pakeStatus := st })) })
              else
                match findHashPreimage cl.uid cl.salt rwGuess e.roCache with
                | some pwGuess =>
                  let (ok, e₁) := e.applyTestPwd sid 1 pwGuess
                  let st : PAKEStatus := if ok then .compromised else .interrupted
                  PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
                    { e₁ with simClients :=
                        (Function.update e₁.simClients sid (some { cl with pakeStatus := st })) })
                | none =>
                  PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩),
                    { e with simClients :=
                        (Function.update e.simClients sid
                          (some { cl with pakeStatus := .interrupted })) })
            else PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), e)
      | .newKey sid p chosen? =>
        if p = 0 then
          if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), e)
          else match e.simServers sid with
            | none => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), e)
            | some sv =>
              if sv.pakeBundle.isSome then
                PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
                  (some { status := sv.pakeStatus, completed := true }))⟩), e)
              else
                let drawB : PMF PAKEKeyBundle := match sv.pakeStatus, chosen? with
                  | .compromised, some c => PMF.pure c
                  | _, _ => (sampleKeyBundle keyLen kcLen κ).eval
                drawB.map fun b =>
                  (.inr (.inr ⟨0, .inr (.keyDelivered
                    (some { status := sv.pakeStatus, completed := true }))⟩),
                   { e with simServers :=
                      (Function.update e.simServers sid (some { sv with pakeBundle := some b })) })
        else
          match e.simClients sid with
          | none => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), e)
          | some cl =>
            if cl.pakeBundle.isSome then
              PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
                (some { status := cl.pakeStatus, completed := true }))⟩), e)
            else
              let drawB : PMF PAKEKeyBundle := match cl.pakeStatus, chosen? with
                | .compromised, some c => PMF.pure c
                | _, _ => (sampleKeyBundle keyLen kcLen κ).eval
              drawB.map fun b =>
                (.inr (.inr ⟨0, .inr (.keyDelivered
                  (some { status := cl.pakeStatus, completed := true }))⟩),
                 { e with simClients :=
                    (Function.update e.simClients sid (some { cl with pakeBundle := some b })) })
    | 1, .inl (i, hq) =>
      if i ∈ C then
        (evalEagerRO outLen κ C hq e).map fun (v, e') => (.inr (.inr ⟨1, .inl (some v)⟩), e')
      else PMF.pure (.inr (.inr ⟨1, .inl none⟩), e)
    | 1, .inr hq =>
      (evalEagerRO outLen κ C hq e).map fun (v, e') => (.inr (.inr ⟨1, .inr v⟩), e')

/-! ### 2. List/order helpers and `sampleMissingFiles` commutation -/

/-- Express `(s.flushServerKeys views).pakeOrder` as a left fold over `views.map Prod.fst`. -/
theorem foldl_flushServerKeys_pakeOrder_eq (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    (s.flushServerKeys views).pakeOrder =
      (views.map Prod.fst).foldl
        (fun acc k => if k.party = 0 then if k ∈ acc then acc else acc ++ [k] else acc)
        s.pakeOrder := by
  unfold PAKEtoAPAKESimState.flushServerKeys
  induction views generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [ih]
    dsimp only [PAKEtoAPAKESimState.addPakeKey]
    split_ifs <;> rfl

/-- `flushServerKeys` agrees on `pakeOrder` whenever two simulator states share the same initial
`pakeOrder`. -/
theorem flushServerKeys_pakeOrder_of_eq {s s' : PAKEtoAPAKESimState}
    (views : List (PAKESessionKey × APAKESessionView)) (h : s'.pakeOrder = s.pakeOrder) :
    (s'.flushServerKeys views).pakeOrder = (s.flushServerKeys views).pakeOrder := by
  rw [foldl_flushServerKeys_pakeOrder_eq, foldl_flushServerKeys_pakeOrder_eq, h]

private theorem addPakeKey_eq_with_pakeOrder (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    s.addPakeKey k = { s with pakeOrder := (s.addPakeKey k).pakeOrder } := by
  dsimp only [PAKEtoAPAKESimState.addPakeKey]
  split_ifs <;> rfl

/-- `addPakeKey` preserves `secParam`. -/
@[simp] theorem addPakeKey_secParam (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    (s.addPakeKey k).secParam = s.secParam := by
  rw [addPakeKey_eq_with_pakeOrder s k]

/-- `addPakeKey` preserves `serverCorrupt`. -/
@[simp] theorem addPakeKey_serverCorrupt (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    (s.addPakeKey k).serverCorrupt = s.serverCorrupt := by
  rw [addPakeKey_eq_with_pakeOrder s k]

/-- `addPakeKey` preserves `clientCorrupt`. -/
@[simp] theorem addPakeKey_clientCorrupt (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    (s.addPakeKey k).clientCorrupt = s.clientCorrupt := by
  rw [addPakeKey_eq_with_pakeOrder s k]

/-- `addPakeKey` preserves `files`. -/
@[simp] theorem addPakeKey_files (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    (s.addPakeKey k).files = s.files := by
  rw [addPakeKey_eq_with_pakeOrder s k]

/-- `addPakeKey` preserves `roCache`. -/
@[simp] theorem addPakeKey_roCache (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    (s.addPakeKey k).roCache = s.roCache := by
  rw [addPakeKey_eq_with_pakeOrder s k]

/-- `addPakeKey` preserves `serverSessions`. -/
@[simp] theorem addPakeKey_serverSessions (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    (s.addPakeKey k).serverSessions = s.serverSessions := by
  rw [addPakeKey_eq_with_pakeOrder s k]

/-- `addPakeKey` preserves `clientSessions`. -/
@[simp] theorem addPakeKey_clientSessions (s : PAKEtoAPAKESimState) (k : PAKESessionKey) :
    (s.addPakeKey k).clientSessions = s.clientSessions := by
  rw [addPakeKey_eq_with_pakeOrder s k]

private theorem flushServerKeys_eq_with_pakeOrder (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    s.flushServerKeys views = { s with pakeOrder := (s.flushServerKeys views).pakeOrder } := by
  unfold PAKEtoAPAKESimState.flushServerKeys
  induction views generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact (ih _).trans (by rw [addPakeKey_eq_with_pakeOrder])
    · exact ih s

/-- `flushServerKeys` preserves `secParam`. -/
@[simp] theorem flushServerKeys_secParam (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    (s.flushServerKeys views).secParam = s.secParam := by
  rw [flushServerKeys_eq_with_pakeOrder s views]

/-- `flushServerKeys` preserves `serverCorrupt`. -/
@[simp] theorem flushServerKeys_serverCorrupt (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    (s.flushServerKeys views).serverCorrupt = s.serverCorrupt := by
  rw [flushServerKeys_eq_with_pakeOrder s views]

/-- `flushServerKeys` preserves `clientCorrupt`. -/
@[simp] theorem flushServerKeys_clientCorrupt (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    (s.flushServerKeys views).clientCorrupt = s.clientCorrupt := by
  rw [flushServerKeys_eq_with_pakeOrder s views]

/-- `flushServerKeys` preserves `files`. -/
@[simp] theorem flushServerKeys_files (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    (s.flushServerKeys views).files = s.files := by
  rw [flushServerKeys_eq_with_pakeOrder s views]

/-- `flushServerKeys` preserves `roCache`. -/
@[simp] theorem flushServerKeys_roCache (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    (s.flushServerKeys views).roCache = s.roCache := by
  rw [flushServerKeys_eq_with_pakeOrder s views]

/-- `flushServerKeys` preserves `serverSessions`. -/
@[simp] theorem flushServerKeys_serverSessions (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    (s.flushServerKeys views).serverSessions = s.serverSessions := by
  rw [flushServerKeys_eq_with_pakeOrder s views]

/-- `flushServerKeys` preserves `clientSessions`. -/
@[simp] theorem flushServerKeys_clientSessions (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    (s.flushServerKeys views).clientSessions = s.clientSessions := by
  rw [flushServerKeys_eq_with_pakeOrder s views]

private theorem flushServerKeys_pakeOrder_of_subset (s s' : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView))
    (hsub : ∀ k ∈ (s.flushServerKeys views).pakeOrder, k ∈ s'.pakeOrder) :
    (s'.flushServerKeys views).pakeOrder = s'.pakeOrder := by
  let step := fun (a : List PAKESessionKey) (x : PAKESessionKey) =>
    if x.party = 0 then if x ∈ a then a else a ++ [x] else a
  have hmem (l acc : List PAKESessionKey) (k : PAKESessionKey)
      (hk : k ∈ acc ∨ (k ∈ l ∧ k.party = 0)) : k ∈ l.foldl step acc := by
    induction l generalizing acc with
    | nil => simpa using hk
    | cons hd tl ih =>
      apply ih
      rcases hk with h | ⟨h, hp⟩
      · left
        dsimp only [step]
        split_ifs <;> simp [h]
      · rcases List.mem_cons.mp h with rfl | htl
        · left
          dsimp only [step]
          split_ifs <;> simp_all
        · exact Or.inr ⟨htl, hp⟩
  have hnoop (l acc : List PAKESessionKey) (hall : ∀ k ∈ l, k.party = 0 → k ∈ acc) :
      l.foldl step acc = acc := by
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.foldl_cons]
      rw [show step acc hd = acc by
        dsimp only [step]
        split_ifs with h0 hm <;> first | rfl | exact absurd (hall hd List.mem_cons_self h0) hm]
      exact ih fun k hk => hall k (List.mem_cons_of_mem _ hk)
  rw [foldl_flushServerKeys_pakeOrder_eq]
  exact hnoop _ _ fun k hk hp =>
    hsub k (foldl_flushServerKeys_pakeOrder_eq s views ▸ hmem _ _ k (Or.inr ⟨hk, hp⟩))

/-- Flushing the same `views` list twice does not alter `pakeOrder`. -/
theorem flushServerKeys_idempotent (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) :
    ((s.flushServerKeys views).flushServerKeys views).pakeOrder =
      (s.flushServerKeys views).pakeOrder :=
  flushServerKeys_pakeOrder_of_subset s (s.flushServerKeys views) views fun _ => id

/-- Adding a client key after flushing `views` stays invariant under re-flushing `views`. -/
theorem flushServerKeys_addClient (s : PAKEtoAPAKESimState)
    (views : List (PAKESessionKey × APAKESessionView)) (sid : PAKESessionId) :
    (((s.flushServerKeys views).addPakeKey (PAKESessionKey.mk 1 sid)).flushServerKeys
        views).pakeOrder =
      ((s.flushServerKeys views).addPakeKey (PAKESessionKey.mk 1 sid)).pakeOrder := by
  refine flushServerKeys_pakeOrder_of_subset s _ views fun k hk => ?_
  dsimp only [PAKEtoAPAKESimState.addPakeKey]
  split_ifs <;> simp [hk]

/-- Sample independent `(salt, rw)` pairs for each `uid` in `missing`, populating `base`. -/
@[expose] noncomputable def sampleMissingFiles (saltLen outLen : ℕ → ℕ) (κ : ℕ)
    (f : APAKEState (List Bool))
    (base : APAKEUserId → Option (List Bool × SimFileRec)) :
    List APAKEUserId → PMF (APAKEUserId → Option (List Bool × SimFileRec))
  | [] => PMF.pure base
  | uid :: rest =>
    (BitString.uniformList (saltLen κ)).bind fun salt =>
      (BitString.uniformList (outLen κ)).bind fun rw =>
        let pw := (f.getFile uid).elim [] APAKEFileRecord.password
        sampleMissingFiles saltLen outLen κ f
          (Function.update base uid (some (pw, { salt := salt, rw := rw }))) rest

/-- `sampleMissingFiles` depends on `f` only through `f.getFile` on keys in `l`. -/
theorem sampleMissingFiles_congr_f (saltLen outLen : ℕ → ℕ) (κ : ℕ)
    {f₁ f₂ : APAKEState (List Bool)} {l : List APAKEUserId}
    (hf : ∀ uid ∈ l, f₁.getFile uid = f₂.getFile uid)
    (base : APAKEUserId → Option (List Bool × SimFileRec)) :
    sampleMissingFiles saltLen outLen κ f₁ base l =
      sampleMissingFiles saltLen outLen κ f₂ base l := by
  induction l generalizing base with
  | nil => rfl
  | cons uid rest ih =>
    simp only [sampleMissingFiles, hf uid List.mem_cons_self]
    exact congrArg (PMF.bind _) <| funext fun _ => congrArg (PMF.bind _) <| funext fun _ =>
      ih (fun u hu => hf u (List.mem_cons_of_mem _ hu)) _

/-- Appending a single user to `sampleMissingFiles` samples that user's `(salt, rw)` last. -/
theorem sampleMissingFiles_append_singleton (saltLen outLen : ℕ → ℕ) (κ : ℕ)
    (f : APAKEState (List Bool)) (base : APAKEUserId → Option (List Bool × SimFileRec))
    (l : List APAKEUserId) (uid : APAKEUserId) :
    sampleMissingFiles saltLen outLen κ f base (l ++ [uid]) =
      (sampleMissingFiles saltLen outLen κ f base l).bind fun fn =>
        (BitString.uniformList (saltLen κ)).bind fun salt =>
          (BitString.uniformList (outLen κ)).map fun rw =>
            let pw := (f.getFile uid).elim [] APAKEFileRecord.password
            Function.update fn uid (some (pw, { salt := salt, rw := rw })) := by
  induction l generalizing base with
  | nil =>
    simp only [List.nil_append, sampleMissingFiles, PMF.pure_bind, PMF.map]
    rfl
  | cons hd tl ih =>
    simp only [List.cons_append, sampleMissingFiles, PMF.bind_bind, ih]

/-! ### 3. Ideal-world invariant and probabilistic relation `eagerRelate` -/

/-- Structural invariant of `(s, f)` under `idealLocalStep false`. -/
structure IdealLocalInv (κ : ℕ) (C : Finset (Fin 2))
    (st : PAKEtoAPAKESimState × APAKEState (List Bool)) : Prop where
  /-- Simulator security parameter equals `κ`. -/
  simSecParam : st.1.secParam = κ
  /-- Simulator server corruption flag matches `0 ∈ C`. -/
  simServerCorrupt : st.1.serverCorrupt = decide ((0 : Fin 2) ∈ C)
  /-- Simulator client corruption flag matches `1 ∈ C`. -/
  simClientCorrupt : st.1.clientCorrupt = decide ((1 : Fin 2) ∈ C)
  /-- Functionality security parameter equals `κ`. -/
  fSecParam : st.2.secParam = κ
  /-- Functionality server corruption flag matches `0 ∈ C`. -/
  fServerCorrupt : st.2.serverCorrupt = decide ((0 : Fin 2) ∈ C)
  /-- Functionality client corruption flag matches `1 ∈ C`. -/
  fClientCorrupt : st.2.clientCorrupt = decide ((1 : Fin 2) ∈ C)
  /-- Password-file user IDs in `f.files` are duplicate-free. -/
  filesNodup : (st.2.files.map Prod.fst).Nodup
  /-- Every stored file's `compromised` flag matches `0 ∈ C`. -/
  filesCompromised : ∀ uid fr, st.2.getFile uid = some fr →
    fr.compromised = decide ((0 : Fin 2) ∈ C)
  /-- Every simulator-materialized file exists in `f.files`. -/
  simFileRegistered : ∀ uid sf, st.1.getFile uid = some sf → (st.2.getFile uid).isSome = true
  /-- Session keys in `f.sessions` are duplicate-free. -/
  sessionsNodup : (st.2.sessions.map Prod.fst).Nodup
  /-- Every `fapake` server session implies honest server `0 ∉ C` and a registered file. -/
  fServerValid : ∀ sid rec, st.2.getRecord 0 sid = some rec →
    (0 : Fin 2) ∉ C ∧ (st.2.getFile rec.uid).isSome = true
  /-- Every `fapake` client session implies honest client `1 ∉ C`. -/
  fClientValid : ∀ sid rec, st.2.getRecord 1 sid = some rec → (1 : Fin 2) ∉ C
  /-- Every simulator server session tracks an honest `fapake` server session and file salt. -/
  simServerValid : ∀ sid sv, st.1.getServer sid = some sv →
    (0 : Fin 2) ∉ C ∧
    ∃ rec, st.2.getRecord 0 sid = some rec ∧ rec.uid = sv.uid ∧
    ∃ sf, st.1.getFile sv.uid = some sf ∧ sv.salt = sf.salt
  /-- Every simulator client session tracks an honest `fapake` client session. -/
  simClientValid : ∀ sid cl, st.1.getClient sid = some cl →
    (1 : Fin 2) ∉ C ∧
    ∃ rec, st.2.getRecord 1 sid = some rec ∧ rec.uid = cl.uid

/-- Under `IdealLocalInv`, `s.serverCorrupt = true` iff `0 ∈ C`. -/
theorem IdealLocalInv.serverCorrupt_iff {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) :
    s.serverCorrupt = true ↔ (0 : Fin 2) ∈ C := by
  rw [hinv.simServerCorrupt, decide_eq_true_eq]

/-- Under `IdealLocalInv`, `s.clientCorrupt = true` iff `1 ∈ C`. -/
theorem IdealLocalInv.clientCorrupt_iff {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) :
    s.clientCorrupt = true ↔ (1 : Fin 2) ∈ C := by
  rw [hinv.simClientCorrupt, decide_eq_true_eq]

/-- Under `IdealLocalInv`, `f.isCorrupt i` agrees with `decide (i ∈ C)` for both parties. -/
theorem IdealLocalInv.isCorrupt_eq_decide {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (i : Fin 2) :
    f.isCorrupt i = decide (i ∈ C) := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · exact hinv.fServerCorrupt
  · exact hinv.fClientCorrupt

/-- Under `IdealLocalInv`, any honest party `i ∉ C` satisfies `f.isCorrupt i = false`. -/
theorem IdealLocalInv.isCorrupt_eq_false {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) {i : Fin 2} (hiC : i ∉ C) :
    f.isCorrupt i = false := by
  rw [hinv.isCorrupt_eq_decide i, decide_eq_false hiC]

@[local simp] private theorem simGetFile_setFile (s : PAKEtoAPAKESimState)
    (uid uid' : APAKEUserId) (sf : SimFileRec) :
    (s.setFile uid sf).getFile uid' = if uid' = uid then some sf else s.getFile uid' :=
  lookup_upsertAssoc uid uid' sf s.files

@[local simp] private theorem simGetServer_setServer (s : PAKEtoAPAKESimState)
    (sid sid' : PAKESessionId) (sv : SimServerRec) :
    (s.setServer sid sv).getServer sid' = if sid' = sid then some sv else s.getServer sid' :=
  lookup_upsertAssoc sid sid' sv s.serverSessions

@[local simp] private theorem simGetClient_setClient (s : PAKEtoAPAKESimState)
    (sid sid' : PAKESessionId) (cl : SimClientRec) :
    (s.setClient sid cl).getClient sid' = if sid' = sid then some cl else s.getClient sid' :=
  lookup_upsertAssoc sid sid' cl s.clientSessions

/-- The initial ideal state satisfies `IdealLocalInv`. -/
theorem idealLocalInit_inv (κ : ℕ) (C : Finset (Fin 2)) :
    IdealLocalInv κ C (idealLocalInit κ C) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, .nil, fun _ _ => nofun, fun _ _ => nofun, .nil,
    fun _ _ => nofun, fun _ _ => nofun, fun _ _ => nofun, fun _ _ => nofun⟩

/-- Updating an existing session record's `status` or `outcome` preserves `IdealLocalInv`. -/
theorem idealLocalInv_setRecord_existing {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hi : IdealLocalInv κ C (s, f)) {p : Fin 2} {sid : PAKESessionId}
    {rec rec' : APAKESessionRecord (List Bool)}
    (hrec : f.getRecord p sid = some rec) (huid : rec'.uid = rec.uid) :
    IdealLocalInv κ C (s, f.setRecord p sid rec') := by
  have hget : ∀ q sid' r', (f.setRecord p sid rec').getRecord q sid' = some r' →
      ∃ r, f.getRecord q sid' = some r ∧ r'.uid = r.uid := fun q sid' r' hr' => by
    rw [APAKEState.getRecord_setRecord] at hr'
    split_ifs at hr' with h
    · rcases h with ⟨rfl, rfl⟩
      cases hr'
      exact ⟨rec, hrec, huid⟩
    · exact ⟨r', hr', rfl⟩
  have hex : ∀ q sid' r, f.getRecord q sid' = some r →
      ∃ r', (f.setRecord p sid rec').getRecord q sid' = some r' ∧ r'.uid = r.uid :=
    fun q sid' r hr => by
      by_cases h : q = p ∧ sid' = sid
      · rcases h with ⟨rfl, rfl⟩
        cases hrec.symm.trans hr
        exact ⟨rec', by simp, huid⟩
      · exact ⟨r, by simp [APAKEState.getRecord_setRecord, h, hr], rfl⟩
  refine { hi with
    sessionsNodup := nodup_map_fst_upsertAssoc _ _ _ hi.sessionsNodup
    fServerValid := fun sid' r' hr' => by
      obtain ⟨r, hr, hru⟩ := hget 0 sid' r' hr'
      simpa [hru] using hi.fServerValid sid' r hr
    fClientValid := fun sid' r' hr' => by
      obtain ⟨r, hr, _⟩ := hget 1 sid' r' hr'
      exact hi.fClientValid sid' r hr
    simServerValid := fun sid' sv' hsv' => by
      obtain ⟨h0, r₀, hr₀, ruid, sf, hsf, hsalt⟩ := hi.simServerValid sid' sv' hsv'
      obtain ⟨r', hr', hru⟩ := hex 0 sid' r₀ hr₀
      exact ⟨h0, r', hr', hru.trans ruid, sf, hsf, hsalt⟩
    simClientValid := fun sid' cl' hcl' => by
      obtain ⟨h1, r₁, hr₁, ruid⟩ := hi.simClientValid sid' cl' hcl'
      obtain ⟨r', hr', hru⟩ := hex 1 sid' r₁ hr₁
      exact ⟨h1, r', hr', hru.trans ruid⟩ }

/-- Updating an existing `s.serverSessions` record with same `uid` and `salt` preserves
`IdealLocalInv`. -/
theorem idealLocalInv_setServer_same {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hi : IdealLocalInv κ C (s, f)) {sid : PAKESessionId} {sv sv' : SimServerRec}
    (hsv : s.getServer sid = some sv) (huid : sv'.uid = sv.uid) (hsalt : sv'.salt = sv.salt) :
    IdealLocalInv κ C (s.setServer sid sv', f) :=
  { hi with
    simServerValid := fun sid' r' hr' => by
      rw [simGetServer_setServer] at hr'
      split_ifs at hr' with hsid
      · subst hsid
        cases hr'
        obtain ⟨h0, rec, hr, ruid, sf, hsf, hs⟩ := hi.simServerValid sid' sv hsv
        exact ⟨h0, rec, hr, ruid.trans huid.symm, sf, huid.symm ▸ hsf, hsalt.trans hs⟩
      · exact hi.simServerValid sid' r' hr' }

/-- Updating an existing `s.clientSessions` record with same `uid` preserves `IdealLocalInv`. -/
theorem idealLocalInv_setClient_same {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hi : IdealLocalInv κ C (s, f)) {sid : PAKESessionId} {cl cl' : SimClientRec}
    (hcl : s.getClient sid = some cl) (huid : cl'.uid = cl.uid) :
    IdealLocalInv κ C (s.setClient sid cl', f) :=
  { hi with
    simClientValid := fun sid' r' hr' => by
      rw [simGetClient_setClient] at hr'
      split_ifs at hr' with hsid
      · subst hsid
        cases hr'
        obtain ⟨h1, rec, hr, ruid⟩ := hi.simClientValid sid' cl hcl
        exact ⟨h1, rec, hr, ruid.trans huid.symm⟩
      · exact hi.simClientValid sid' r' hr' }

/-- Flushing `f.sessionViews` preserves `IdealLocalInv`. -/
theorem idealLocalInv_flushServerKeys {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hi : IdealLocalInv κ C (s, f)) :
    IdealLocalInv κ C (s.flushServerKeys f.sessionViews, f) := by
  rw [flushServerKeys_eq_with_pakeOrder]
  exact { hi with }

/-- Base file map determined by files already materialized in `s.files`. -/
@[expose] def baseFileFn (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) :
    APAKEUserId → Option (List Bool × SimFileRec) :=
  fun uid =>
    match f.getFile uid, s.getFile uid with
    | some fr, some sf => some (fr.password, sf)
    | _, _ => none

/-- Deterministic projection of `(s, f)` and a sampled full file table `fileFn` to
`EagerIdealState`. -/
@[expose] def buildEagerState (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool))
    (fileFn : APAKEUserId → Option (List Bool × SimFileRec)) : EagerIdealState :=
  { files := fileFn
    roCache := s.roCache
    fSessions := fun k => f.getRecord k.party k.sid
    simServers := fun sid =>
      match s.getServer sid with
      | some r => some r
      | none =>
        match f.getRecord 0 sid with
        | some rec =>
          let salt := (fileFn rec.uid).elim [] (fun x => x.2.salt)
          some { uid := rec.uid, salt := salt }
        | none => none
    simClients := fun sid => s.getClient sid
    pakeOrder := (s.flushServerKeys f.sessionViews).pakeOrder }

/-- Probabilistic relation lifting an ideal `(s, f)` state to `EagerIdealState` by sampling
independent `(salt, rw)` pairs for every registered user not yet materialized in `s.files`. -/
@[expose] noncomputable def eagerRelate (saltLen outLen : ℕ → ℕ) (κ : ℕ)
    (st : PAKEtoAPAKESimState × APAKEState (List Bool)) : PMF EagerIdealState :=
  let (s, f) := st
  let missing := (f.files.map Prod.fst).filter fun uid => (s.getFile uid).isNone
  (sampleMissingFiles saltLen outLen κ f (baseFileFn s f) missing).map (buildEagerState s f)

/-- `buildEagerState s' f fn` depends on `s'` only through `roCache`, `serverSessions`,
`clientSessions`, and `(s'.flushServerKeys f.sessionViews).pakeOrder`. -/
private theorem buildEagerState_congr {s s' : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (fn : APAKEUserId → Option (List Bool × SimFileRec))
    (hro : s'.roCache = s.roCache) (hsrv : s'.serverSessions = s.serverSessions)
    (hcl : s'.clientSessions = s.clientSessions)
    (hord : (s'.flushServerKeys f.sessionViews).pakeOrder =
      (s.flushServerKeys f.sessionViews).pakeOrder) :
    buildEagerState s' f fn = buildEagerState s f fn := by
  dsimp only [buildEagerState]
  simp only [hro, hord, PAKEtoAPAKESimState.getServer, PAKEtoAPAKESimState.getClient, hsrv, hcl]

/-- Support characterization of `fn uid` sampled by `sampleMissingFiles` relative to `f.getFile` and
`s.getFile`. -/
theorem buildEagerState_files_iff {κ : ℕ}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {saltLen outLen : ℕ → ℕ}
    {fn : APAKEUserId → Option (List Bool × SimFileRec)}
    (hmem : fn ∈ (sampleMissingFiles saltLen outLen κ f (baseFileFn s f)
      ((f.files.map Prod.fst).filter fun uid => (s.getFile uid).isNone)).support)
    (uid : APAKEUserId) :
    (match f.getFile uid with
      | none => fn uid = none
      | some fr => ∃ sf, fn uid = some (fr.password, sf) ∧
          (∀ sf₀, s.getFile uid = some sf₀ → sf = sf₀)) := by
  have hsupp : ∀ (base : APAKEUserId → Option (List Bool × SimFileRec)) (l : List APAKEUserId)
      {g}, g ∈ (sampleMissingFiles saltLen outLen κ f base l).support →
      (∀ u, u ∉ l → g u = base u) ∧
      (∀ u, u ∈ l → ∃ sf, g u = some ((f.getFile u).elim [] APAKEFileRecord.password, sf)) := by
    intro base l
    induction l generalizing base with
    | nil =>
      intro g hg
      supp_cases hg [sampleMissingFiles]
      exact ⟨fun _ _ => rfl, fun _ => nofun⟩
    | cons hd tl ih =>
      intro g hg
      simp only [sampleMissingFiles] at hg
      supp_cases hg with ⟨salt, _, rw_val, _, htl⟩
      obtain ⟨hnot, hin⟩ := ih _ htl
      refine ⟨fun u hu => by
        rw [hnot u fun h => hu (.tail _ h),
          Function.update_of_ne fun (h : u = hd) => hu (h ▸ List.mem_cons_self)],
        fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hmemtl
      · by_cases hhd : u ∈ tl
        · exact hin u hhd
        · exact ⟨⟨salt, rw_val⟩, by rw [hnot u hhd, Function.update_self]⟩
      · exact hin u hmemtl
  obtain ⟨hnot, hin⟩ := hsupp _ _ hmem
  have hmem_f : uid ∈ f.files.map Prod.fst ↔ (f.getFile uid).isSome = true := by
    simp only [APAKEState.getFile, List.mem_map, List.lookup_isSome_iff, beq_iff_eq]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩
  cases hf : f.getFile uid with
  | none => simp [hnot uid (by simp [hmem_f, hf]), baseFileFn, hf]
  | some fr =>
    cases hs : s.getFile uid with
    | some sf =>
      refine ⟨sf, by simp [hnot uid (by simp [hs]), baseFileFn, hf, hs],
        fun _ h => Option.some.inj h⟩
    | none =>
      obtain ⟨sf, hfn⟩ := hin uid (by simp [hmem_f, hf, hs])
      exact ⟨sf, by simpa [hf] using hfn, fun _ => nofun⟩

/-- `buildEagerState` preserves `sessionPassword` on the support of `sampleMissingFiles`. -/
theorem buildEagerState_sessionPassword_eq {κ : ℕ}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {saltLen outLen : ℕ → ℕ}
    {fn : APAKEUserId → Option (List Bool × SimFileRec)}
    (hmem : fn ∈ (sampleMissingFiles saltLen outLen κ f (baseFileFn s f)
      ((f.files.map Prod.fst).filter fun uid => (s.getFile uid).isNone)).support)
    (p : Fin 2) (rec : APAKESessionRecord (List Bool)) :
    (buildEagerState s f fn).sessionPassword p rec = f.sessionPassword p rec := by
  dsimp only [EagerIdealState.sessionPassword, APAKEState.sessionPassword, buildEagerState]
  split_ifs
  · have h := buildEagerState_files_iff hmem rec.uid
    cases hf : f.getFile rec.uid with
    | none => simp_all
    | some fr =>
      obtain ⟨sf, hfn, _⟩ := hf ▸ h
      simp [hfn]
  · rfl

/-- `buildEagerState` preserves `freshPartnerOutcome` on the support of `sampleMissingFiles`. -/
theorem buildEagerState_freshPartnerOutcome_eq {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) {saltLen outLen : ℕ → ℕ}
    {fn : APAKEUserId → Option (List Bool × SimFileRec)}
    (hmem : fn ∈ (sampleMissingFiles saltLen outLen κ f (baseFileFn s f)
      ((f.files.map Prod.fst).filter fun uid => (s.getFile uid).isNone)).support)
    (p : Fin 2) (sid : PAKESessionId) (rec : APAKESessionRecord (List Bool)) :
    (buildEagerState s f fn).freshPartnerOutcome C p sid rec = f.freshPartnerOutcome p sid rec := by
  dsimp only [EagerIdealState.freshPartnerOutcome, APAKEState.freshPartnerOutcome]
  rw [hinv.isCorrupt_eq_decide (partner p)]
  by_cases hpc : partner p ∈ C
  · simp [hpc]
  · simp only [hpc, decide_false, Bool.false_eq_true, ↓reduceIte,
      buildEagerState_sessionPassword_eq hmem]
    dsimp only [buildEagerState]
    cases f.getRecord (partner p) sid with
    | none => rfl
    | some prec =>
      cases f.sessionPassword p rec with
      | none => rfl
      | some pw =>
        dsimp only
        cases prec.outcome with
        | none => rfl
        | some o => cases o <;> rfl

/-- Updating `(p, sid)` in `f` updates `fun k => f.getRecord k.party k.sid` via
`Function.update`. -/
theorem getRecord_setRecord_eq_update (f : APAKEState (List Bool)) (p : Fin 2)
    (sid : PAKESessionId) (rec : APAKESessionRecord (List Bool)) :
    (fun k : PAKESessionKey => (f.setRecord p sid rec).getRecord k.party k.sid) =
      Function.update (fun k : PAKESessionKey => f.getRecord k.party k.sid)
        (PAKESessionKey.mk p sid) (some rec) := by
  funext ⟨p', sid'⟩
  simp only [APAKEState.getRecord_setRecord, Function.update_apply, PAKESessionKey.mk.injEq]

/-- Updating an existing session record while preserving `uid` updates `buildEagerState` in
`fSessions` only. -/
theorem buildEagerState_setRecord_eq
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {fn : APAKEUserId → Option (List Bool × SimFileRec)}
    {p : Fin 2} {sid : PAKESessionId} {rec rec' : APAKESessionRecord (List Bool)}
    (hrec : f.getRecord p sid = some rec) (huid : rec'.uid = rec.uid) :
    buildEagerState s (f.setRecord p sid rec') fn =
      { buildEagerState s f fn with
        fSessions := Function.update (buildEagerState s f fn).fSessions
          (PAKESessionKey.mk p sid) (some rec') } := by
  dsimp only [buildEagerState]
  congr 1
  · exact getRecord_setRecord_eq_update f p sid rec'
  · funext sid'
    cases s.getServer sid' with
    | some _ => rfl
    | none =>
      rw [APAKEState.getRecord_setRecord]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simp [hrec, huid]
      · rfl
  · rw [foldl_flushServerKeys_pakeOrder_eq, foldl_flushServerKeys_pakeOrder_eq]
    obtain ⟨e, he, hk⟩ := List.lookup_isSome_iff.mp (by simp [hrec] : (f.getRecord p sid).isSome)
    have hkeys : (f.setRecord p sid rec').sessionViews.map Prod.fst =
        f.sessionViews.map Prod.fst := by
      simp only [APAKEState.sessionViews, List.map_map, Function.comp_def, APAKEState.setRecord]
      exact map_fst_upsertAssoc_of_mem _ _ _ (List.mem_map.mpr ⟨e, he, (beq_iff_eq.mp hk).symm⟩)
    rw [hkeys]

private theorem eagerRelate_map_of_files_eq {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    {s s' : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    {g : EagerIdealState → EagerIdealState} (hfiles : s'.files = s.files)
    (hbuild : ∀ fn, buildEagerState s' f fn = g (buildEagerState s f fn)) :
    eagerRelate saltLen outLen κ (s', f) = (eagerRelate saltLen outLen κ (s, f)).map g := by
  have hbase : baseFileFn s' f = baseFileFn s f :=
    funext fun u => by simp [baseFileFn, PAKEtoAPAKESimState.getFile, hfiles]
  simp only [eagerRelate, PAKEtoAPAKESimState.getFile, hfiles, hbase, pmf_norm]
  exact congrArg (PMF.map · _) (funext hbuild)

/-- Updating `s.serverSessions` at `sid` commutes with `eagerRelate`. -/
theorem eagerRelate_setServer {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool))
    (sid : PAKESessionId) (sv : SimServerRec) :
    eagerRelate saltLen outLen κ (s.setServer sid sv, f) =
      (eagerRelate saltLen outLen κ (s, f)).map fun e =>
        { e with simServers := Function.update e.simServers sid (some sv) } := by
  refine eagerRelate_map_of_files_eq rfl fun fn => ?_
  simp only [buildEagerState,
    flushServerKeys_pakeOrder_of_eq (s' := s.setServer sid sv) (s := s) f.sessionViews rfl]
  congr 1
  funext sid'
  simp only [simGetServer_setServer, Function.update_apply]
  split_ifs <;> rfl

/-- Updating `s.clientSessions` at `sid` commutes with `eagerRelate`. -/
theorem eagerRelate_setClient {saltLen outLen : ℕ → ℕ} {κ : ℕ}
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool))
    (sid : PAKESessionId) (cl : SimClientRec) :
    eagerRelate saltLen outLen κ (s.setClient sid cl, f) =
      (eagerRelate saltLen outLen κ (s, f)).map fun e =>
        { e with simClients := Function.update e.simClients sid (some cl) } := by
  refine eagerRelate_map_of_files_eq rfl fun fn => ?_
  simp only [buildEagerState,
    flushServerKeys_pakeOrder_of_eq (s' := s.setClient sid cl) (s := s) f.sessionViews rfl]
  congr 1
  funext sid'
  simp [Function.update_apply]

/-- Hop 1 step simulation for a deterministic lazy step `PMF.pure (r, st')`. -/
theorem eagerRelate_pure_step {α : Type} {saltLen outLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {st' : PAKEtoAPAKESimState × APAKEState (List Bool)} {r : α}
    {rhs : PMF (α × EagerIdealState)}
    (hinv' : IdealLocalInv κ C st')
    (hrel : (eagerRelate saltLen outLen κ st').map (r, ·) = rhs) :
    (∀ a st₁, (a, st₁) ∈ (PMF.pure (r, st')).support → IdealLocalInv κ C st₁) ∧
    (PMF.pure (r, st')).bind (fun (a, st₁) => (eagerRelate saltLen outLen κ st₁).map (a, ·)) =
      rhs := by
  refine ⟨fun _ _ hm => ?_, by simpa only [PMF.pure_bind] using hrel⟩
  supp_cases hm
  exact hinv'

/-- Hop 1 step simulation for an unchanged-state no-op `PMF.pure (r, (s, f))` whose eager
counterpart returns `PMF.pure (r, buildEagerState s f fn)` on every supported `fn`. -/
theorem eagerRelate_pure_noop {α : Type} {saltLen outLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)} {r : α}
    {rhs : EagerIdealState → PMF (α × EagerIdealState)}
    (hinv : IdealLocalInv κ C (s, f))
    (hrhs : ∀ fn ∈ (sampleMissingFiles saltLen outLen κ f (baseFileFn s f)
        ((f.files.map Prod.fst).filter fun u => (s.getFile u).isNone)).support,
      rhs (buildEagerState s f fn) = PMF.pure (r, buildEagerState s f fn)) :
    (∀ a st₁, (a, st₁) ∈ (PMF.pure (r, (s, f))).support → IdealLocalInv κ C st₁) ∧
    (PMF.pure (r, (s, f))).bind (fun (a, st₁) => (eagerRelate saltLen outLen κ st₁).map (a, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind rhs := by
  refine eagerRelate_pure_step hinv ?_
  simp only [eagerRelate, pmf_norm]
  exact PMF.bind_congr_on_support _ _ _ fun fn hfn => (hrhs fn hfn).symm

/-! ### 4. Subroutine simulation lemmas -/

/-- Evaluating `queryIdealBackdoor` under `fapakeRoutedKernel` directly runs `fapakeOnBackdoor`. -/
theorem eval_queryIdealBackdoor_runWith (keyLen : ℕ → ℕ) (C : Finset (Fin 2))
    (bq : APAKEBackQ (List Bool)) (f : APAKEState (List Bool)) :
    ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
      (queryIdealBackdoor (fun q => ProbOracleComp.query q) bq) f =
      (fapakeOnBackdoor (fun k => BitString.uniformBits (keyLen k)) bq f).eval.map
        fun (br, f') => (some br, f') := by
  simp only [queryIdealBackdoor, fapakeRoutedKernel, runWith_norm, pmf_norm]
  rfl

/-- Support and invariant preservation for `simEnsureFile`. -/
theorem simEnsureFile_support {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (uid : APAKEUserId)
    {mf : Option SimFileRec} {s' : PAKEtoAPAKESimState} {f' : APAKEState (List Bool)}
    (hx : ((mf, s'), f') ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
      (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s) f).support) :
    f' = f ∧ IdealLocalInv κ C (s', f) ∧
    s'.roCache = s.roCache ∧ s'.serverSessions = s.serverSessions ∧
    s'.clientSessions = s.clientSessions ∧ s'.pakeOrder = s.pakeOrder ∧
    (∀ sf, mf = some sf → s'.getFile uid = some sf) ∧
    (mf.isSome = (f.getFile uid).isSome) := by
  unfold simEnsureFile at hx
  cases hsf : s.getFile uid with
  | some sf =>
    simp only [hsf, runWith_norm] at hx
    supp_cases hx
    exact ⟨rfl, hinv, rfl, rfl, rfl, rfl, fun _ h => Option.some.inj h ▸ hsf,
      by simp [hinv.simFileRegistered uid sf hsf]⟩
  | none =>
    simp only [hsf, eval_queryIdealBackdoor_runWith, fapakeOnBackdoor, runWith_norm, pmf_norm] at hx
    cases hfu : f.getFile uid with
    | none =>
      simp only [hfu, Option.map_none, runWith_norm] at hx
      supp_cases hx
      exact ⟨rfl, hinv, rfl, rfl, rfl, rfl, fun _ => nofun, rfl⟩
    | some fr =>
      simp only [hfu, Option.map_some, BitString.eval_uniformBits, runWith_norm] at hx
      supp_cases hx
      refine ⟨rfl, { hinv with
        simFileRegistered := fun u sf' hu => by
          rw [simGetFile_setFile] at hu
          split_ifs at hu with heq
          · subst heq
            simp [hfu]
          · exact hinv.simFileRegistered u sf' hu
        simServerValid := fun sid sv hsv => by
          obtain ⟨h0, rec, hr, ruid, sf₀, hsf₀, hsalt⟩ := hinv.simServerValid sid sv hsv
          have hne : sv.uid ≠ uid := fun h => by
            cases hsf₀.symm.trans (h ▸ hsf)
          exact ⟨h0, rec, hr, ruid, sf₀, by simpa [hne] using hsf₀, hsalt⟩ },
        rfl, rfl, rfl, rfl, fun _ h => by simp [← Option.some.inj h], by simp⟩

/-- `simEnsureFile` preserves the `eagerRelate` distribution by commuting lazy file sampling with
`sampleMissingFiles`. -/
private theorem simEnsureFile_bind_eagerRelate {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (uid : APAKEUserId) :
    (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s) f).bind
        (fun ((_, s'), f') => eagerRelate saltLen outLen κ (s', f')) =
      eagerRelate saltLen outLen κ (s, f) := by
  unfold simEnsureFile
  cases hsf : s.getFile uid with
  | some sf => simp only [runWith_norm, pmf_norm]
  | none =>
    simp only [eval_queryIdealBackdoor_runWith, fapakeOnBackdoor, runWith_norm, pmf_norm]
    cases hfu : f.getFile uid with
    | none => simp only [Option.map_none, runWith_norm, pmf_norm]
    | some fr =>
      have hpull (base : APAKEUserId → Option (List Bool × SimFileRec)) {l : List APAKEUserId}
          (hn : l.Nodup) (hmem : uid ∈ l) :
          sampleMissingFiles saltLen outLen κ f base l =
            (BitString.uniformList (saltLen κ)).bind fun salt =>
              (BitString.uniformList (outLen κ)).bind fun rw =>
                sampleMissingFiles saltLen outLen κ f
                  (Function.update base uid (some (fr.password, ⟨salt, rw⟩)))
                  (l.filter (· != uid)) := by
        induction l generalizing base with
        | nil => simp at hmem
        | cons hd tl ih =>
          obtain ⟨hnot, hntl⟩ := List.nodup_cons.mp hn
          rcases List.mem_cons.mp hmem with rfl | htl
          · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
              (List.filter_eq_self (p := (· != uid))).mpr fun a ha =>
                bne_iff_ne.mpr fun h => hnot (h ▸ ha), sampleMissingFiles, hfu]
            rfl
          · have hne : hd ≠ uid := fun h => hnot (h ▸ htl)
            simp only [List.filter_cons, bne_iff_ne.mpr hne, ↓reduceIte, sampleMissingFiles]
            simp_rw [ih _ hntl htl, Function.update_comm hne]
            pmf_swap
      have hmem : uid ∈ (f.files.map Prod.fst).filter fun u => (s.getFile u).isNone := by
        obtain ⟨l₁, l₂, hl, _⟩ := List.lookup_eq_some_iff.mp hfu
        exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨(uid, fr), by simp [hl], rfl⟩, by simp [hsf]⟩
      rw [hinv.simSecParam]
      simp only [Option.map_some, BitString.eval_uniformBits, runWith_norm, pmf_norm, eagerRelate]
      rw [hpull (baseFileFn s f) (hinv.filesNodup.filter _) hmem]
      simp_rw [PMF.map_bind]
      refine congrArg (PMF.bind _) <| funext fun salt =>
        congrArg (PMF.bind _) <| funext fun rw_val => ?_
      have hfilt : ((f.files.map Prod.fst).filter fun u =>
            ((s.setFile uid ⟨salt, rw_val⟩).getFile u).isNone) =
          ((f.files.map Prod.fst).filter fun u => (s.getFile u).isNone).filter (· != uid) := by
        rw [List.filter_filter]
        exact List.filter_congr fun u _ => by by_cases hu : u = uid <;> simp [hu]
      have hbase : baseFileFn (s.setFile uid ⟨salt, rw_val⟩) f =
          Function.update (baseFileFn s f) uid (some (fr.password, ⟨salt, rw_val⟩)) :=
        funext fun u => by by_cases hu : u = uid <;> simp [baseFileFn, hu, hfu]
      rw [hfilt, hbase]
      exact congrArg (PMF.map · _) (funext fun fn =>
        buildEagerState_congr fn rfl rfl rfl (flushServerKeys_pakeOrder_of_eq f.sessionViews rfl))

/-- Support and invariant preservation for `simEnsureServer`. -/
theorem simEnsureServer_support {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (sid : PAKESessionId)
    {msv : Option SimServerRec} {s' : PAKEtoAPAKESimState} {f' : APAKEState (List Bool)}
    (hx : ((msv, s'), f') ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
      (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s) f).support) :
    f' = f ∧ IdealLocalInv κ C (s', f) ∧
    (msv.isSome = (decide ((0 : Fin 2) ∉ C) && (f.getRecord 0 sid).isSome)) ∧
    (∀ r, msv = some r → s'.getServer sid = some r) := by
  unfold simEnsureServer at hx
  rw [hinv.simServerCorrupt] at hx
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, decide_true, ↓reduceIte, runWith_norm] at hx
    supp_cases hx
    exact ⟨rfl, hinv, by simp [h0], fun _ => nofun⟩
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] at hx
    cases hsv : s.getServer sid with
    | some r =>
      simp only [hsv, runWith_norm] at hx
      supp_cases hx
      obtain ⟨_, rec, hrec, _⟩ := hinv.simServerValid sid r hsv
      exact ⟨rfl, hinv, by simp [h0, hrec], fun _ h => Option.some.inj h ▸ hsv⟩
    | none =>
      simp only [hsv, eval_queryIdealBackdoor_runWith, fapakeOnBackdoor, runWith_norm, pmf_norm,
        ← APAKEState.getView_eq_lookup] at hx
      have hinv0 := idealLocalInv_flushServerKeys hinv
      cases hrec : f.getRecord 0 sid with
      | none =>
        simp only [APAKEState.getView, hrec, Option.map_none, runWith_norm] at hx
        supp_cases hx
        exact ⟨rfl, hinv0, by simp [h0], fun _ => nofun⟩
      | some rec =>
        simp only [APAKEState.getView, hrec, Option.map_some, APAKESessionRecord.toView,
          runWith_norm] at hx
        supp_cases hx with ⟨⟨⟨mf, s₁⟩, f'⟩, hm1, ⟨rfl, rfl⟩, rfl⟩
        obtain ⟨hf1, hinv1, _, _, _, _, hget, hsome⟩ := simEnsureFile_support hinv0 rec.uid hm1
        subst f'
        rcases Option.isSome_iff_exists.mp (hsome.trans (hinv.fServerValid sid rec hrec).2)
          with ⟨sf, rfl⟩
        refine ⟨rfl, { hinv1 with
          simServerValid := fun sid' sv' hsv' => by
            rw [simGetServer_setServer] at hsv'
            split_ifs at hsv' with hsid
            · subst hsid
              cases hsv'
              exact ⟨h0, rec, hrec, rfl, sf, hget sf rfl, rfl⟩
            · exact hinv1.simServerValid sid' sv' hsv' },
          by simp [h0], fun _ hr => by simp [← Option.some.inj hr]⟩

/-- On every supported output of `simEnsureFile`, the returned file option agrees with
`(fn uid).map Prod.snd` on every supported `fn`. -/
theorem buildEagerState_files_of_ensureFile {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s s₁ : PAKEtoAPAKESimState} {f f₁ : APAKEState (List Bool)}
    {uid : APAKEUserId} {mf : Option SimFileRec}
    (hinv : IdealLocalInv κ C (s, f))
    (hm1 : ((mf, s₁), f₁) ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
      (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s) f).support)
    {fn : APAKEUserId → Option (List Bool × SimFileRec)}
    (hfn : fn ∈ (sampleMissingFiles saltLen outLen κ f₁ (baseFileFn s₁ f₁)
      ((f₁.files.map Prod.fst).filter fun u => (s₁.getFile u).isNone)).support) :
    (fn uid).map Prod.snd = mf := by
  obtain ⟨hf1, _, _, _, _, _, hmf_get, hmf_some⟩ := simEnsureFile_support hinv uid hm1
  subst f₁
  have h := buildEagerState_files_iff hfn uid
  cases mf with
  | none =>
    have hfu : f.getFile uid = none := Option.not_isSome_iff_eq_none.mp (by simp [hmf_some.symm])
    simp [hfu ▸ h]
  | some sf =>
    rcases Option.isSome_iff_exists.mp hmf_some.symm with ⟨fr, hfu⟩
    obtain ⟨sf', hfn_eq, heq⟩ := hfu ▸ h
    simp [heq sf (hmf_get sf rfl) ▸ hfn_eq]

/-- Lowering an outer-network query in `idealLocalStep` unwraps `simHandleOuterNet` directly. -/
theorem idealLocalStep_outer_eq (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) :
    idealLocalStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq))) (s, f) =
      (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simHandleOuterNet saltLen outLen (fun q => ProbOracleComp.query q) nq s) f).map
        fun ((r, s'), f') => (.inr (.inl r), (s', f')) := by
  simp only [idealLocalStep, pakeToApakeSim, StateT.run, runWith_norm, pmf_norm]
  rfl

/-- Lowering a `fpake` backdoor query in `idealLocalStep` unwraps `simHandlePakeBackdoor`
directly. -/
theorem idealLocalStep_pakeBackdoor_eq (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (bq : PAKEBackQ PAKEKeyBundle)
    (s : PAKEtoAPAKESimState) (f : APAKEState (List Bool)) :
    idealLocalStep false saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub 0 (.inr bq)))) (s, f) =
      (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simHandlePakeBackdoor saltLen outLen keyLen kcLen (fun q => ProbOracleComp.query q)
          (fun uid salt rwGuess st => pure (findHashPreimage uid salt rwGuess st.roCache)) bq s)
        f).map fun ((r, s'), f') => (.inr (.inr ⟨0, .inr r⟩), (s', f')) := by
  simp only [idealLocalStep, pakeToApakeSim, StateT.run, runWith_norm, pmf_norm]
  rfl

private theorem bind_eagerRelate_step {α γ : Type} {saltLen outLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {st : PAKEtoAPAKESimState × APAKEState (List Bool)}
    {pre : PMF ((α × PAKEtoAPAKESimState) × APAKEState (List Bool))}
    {step : (α × PAKEtoAPAKESimState) × APAKEState (List Bool) →
      PMF (γ × (PAKEtoAPAKESimState × APAKEState (List Bool)))}
    {rhs : EagerIdealState → PMF (γ × EagerIdealState)}
    (hpre : pre.bind (fun ((_, s₁), f₁) => eagerRelate saltLen outLen κ (s₁, f₁)) =
      eagerRelate saltLen outLen κ st)
    (hinner : ∀ a s₁ f₁, ((a, s₁), f₁) ∈ pre.support →
      (∀ r st', (r, st') ∈ (step ((a, s₁), f₁)).support → IdealLocalInv κ C st') ∧
      (step ((a, s₁), f₁)).bind (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
        (eagerRelate saltLen outLen κ (s₁, f₁)).bind rhs) :
    (∀ r st', (r, st') ∈ (pre.bind step).support → IdealLocalInv κ C st') ∧
    (pre.bind step).bind (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ st).bind rhs := by
  refine ⟨fun r st' hm => ?_, ?_⟩
  · rw [PMF.mem_support_bind_iff] at hm
    rcases hm with ⟨⟨⟨a, s₁⟩, f₁⟩, hm1, hm2⟩
    exact (hinner a s₁ f₁ hm1).1 r st' hm2
  · rw [PMF.bind_bind]
    refine (PMF.bind_congr_on_support _ _
      (fun ((_, s₁), f₁) => (eagerRelate saltLen outLen κ (s₁, f₁)).bind rhs)
      fun ⟨⟨a, s₁⟩, f₁⟩ hm1 => (hinner a s₁ f₁ hm1).2).trans ?_
    rw [← PMF.bind_bind, hpre]

/-- Compose `simEnsureFile` with any continuation `prog` whose Hop 1 simulation against `rhs`
holds on every supported output of `simEnsureFile`. -/
theorem bind_simEnsureFile_step {β γ : Type} {saltLen outLen keyLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (uid : APAKEUserId) (wrap : β → γ)
    (prog : Option SimFileRec × PAKEtoAPAKESimState →
      ProbOracleComp APAKEIdealNetSpec (β × PAKEtoAPAKESimState))
    (rhs : EagerIdealState → PMF (γ × EagerIdealState))
    (hinner : ∀ mf s₁ f₁,
      ((mf, s₁), f₁) ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s) f).support →
      (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (prog (mf, s₁)) f₁).map fun ((r, s'), f') => (wrap r, (s', f'))).support →
        IdealLocalInv κ C st') ∧
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (prog (mf, s₁)) f₁).map fun ((r, s'), f') => (wrap r, (s', f'))).bind
        (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
        (eagerRelate saltLen outLen κ (s₁, f₁)).bind rhs) :
    (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        ((simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s) >>= prog) f).map
          fun ((r, s'), f') => (wrap r, (s', f'))).support →
      IdealLocalInv κ C st') ∧
    ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        ((simEnsureFile saltLen outLen (fun q => ProbOracleComp.query q) uid s) >>= prog) f).map
          fun ((r, s'), f') => (wrap r, (s', f'))).bind
      (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind rhs := by
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  exact bind_eagerRelate_step (simEnsureFile_bind_eagerRelate hinv uid) hinner

/-- On every supported output of `simEnsureServer`, the returned server option agrees with
`if 0 ∈ C then none else (buildEagerState s₁ f₁ fn).simServers sid`. -/
theorem buildEagerState_simServers_of_ensureServer {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {s s₁ : PAKEtoAPAKESimState} {f f₁ : APAKEState (List Bool)}
    {sid : PAKESessionId} {msv : Option SimServerRec}
    (hinv : IdealLocalInv κ C (s, f))
    (hm1 : ((msv, s₁), f₁) ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
      (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s) f).support)
    (fn : APAKEUserId → Option (List Bool × SimFileRec)) :
    (if (0 : Fin 2) ∈ C then none else (buildEagerState s₁ f₁ fn).simServers sid) = msv := by
  obtain ⟨hf1, hi1, hsome, hsv1⟩ := simEnsureServer_support hinv sid hm1
  subst f₁
  by_cases h0 : (0 : Fin 2) ∈ C
  · have hnone : msv = none := Option.not_isSome_iff_eq_none.mp (by simp [hsome, h0])
    simp [h0, hnone]
  · simp only [h0, ↓reduceIte, buildEagerState]
    cases msv with
    | some r => simp [hsv1 r rfl]
    | none =>
      have hrec : f.getRecord 0 sid = none :=
        Option.not_isSome_iff_eq_none.mp (by simpa [h0] using hsome.symm)
      have hsv : s₁.getServer sid = none := by
        cases h : s₁.getServer sid with
        | none => rfl
        | some r =>
          obtain ⟨_, rec, hr, _⟩ := hi1.simServerValid sid r h
          cases hrec.symm.trans hr
      simp [hsv, hrec]

/-- Compose `simEnsureServer` with any continuation `prog` whose Hop 1 simulation against
`rhs` holds on every supported output of `simEnsureServer`. -/
theorem bind_simEnsureServer_step {β γ : Type} {saltLen outLen keyLen : ℕ → ℕ}
    {κ : ℕ} {C : Finset (Fin 2)} {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (sid : PAKESessionId) (wrap : β → γ)
    (prog : Option SimServerRec × PAKEtoAPAKESimState →
      ProbOracleComp APAKEIdealNetSpec (β × PAKEtoAPAKESimState))
    (rhs : EagerIdealState → PMF (γ × EagerIdealState))
    (hinner : ∀ msv s₁ f₁,
      ((msv, s₁), f₁) ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s) f).support →
      (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (prog (msv, s₁)) f₁).map fun ((r, s'), f') => (wrap r, (s', f'))).support →
        IdealLocalInv κ C st') ∧
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (prog (msv, s₁)) f₁).map fun ((r, s'), f') => (wrap r, (s', f'))).bind
        (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
        (eagerRelate saltLen outLen κ (s₁, f₁)).bind rhs) :
    (∀ r st', (r, st') ∈ ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        ((simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s) >>= prog) f).map
          fun ((r, s'), f') => (wrap r, (s', f'))).support →
      IdealLocalInv κ C st') ∧
    ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        ((simEnsureServer saltLen outLen (fun q => ProbOracleComp.query q) sid s) >>= prog) f).map
          fun ((r, s'), f') => (wrap r, (s', f'))).bind
      (fun (r, st') => (eagerRelate saltLen outLen κ st').map (r, ·)) =
      (eagerRelate saltLen outLen κ (s, f)).bind rhs := by
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  refine bind_eagerRelate_step ?_ hinner
  unfold simEnsureServer
  rw [hinv.simServerCorrupt]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, decide_true, ↓reduceIte, runWith_norm, pmf_norm]
  · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases hsv : s.getServer sid with
    | some r => simp only [runWith_norm, pmf_norm]
    | none =>
      simp only [eval_queryIdealBackdoor_runWith, fapakeOnBackdoor, runWith_norm, pmf_norm,
        ← APAKEState.getView_eq_lookup]
      have hfl_rel : eagerRelate saltLen outLen κ (s.flushServerKeys f.sessionViews, f) =
          eagerRelate saltLen outLen κ (s, f) := by
        simpa only [PMF.map_id] using eagerRelate_map_of_files_eq (saltLen := saltLen)
          (outLen := outLen) (κ := κ) (g := id) (flushServerKeys_files _ _) fun fn =>
            buildEagerState_congr fn (flushServerKeys_roCache _ _)
              (flushServerKeys_serverSessions _ _) (flushServerKeys_clientSessions _ _)
              (flushServerKeys_idempotent s f.sessionViews)
      cases hrec : f.getRecord 0 sid with
      | none =>
        simp only [APAKEState.getView, hrec, Option.map_none, runWith_norm, pmf_norm]
        exact hfl_rel
      | some rec =>
        simp only [APAKEState.getView, hrec, Option.map_some, APAKESessionRecord.toView,
          runWith_norm, pmf_norm]
        have hinv0 := idealLocalInv_flushServerKeys hinv
        rcases Option.isSome_iff_exists.mp (hinv.fServerValid sid rec hrec).2 with ⟨fr, hfr⟩
        refine (PMF.bind_congr_on_support _ _ _ fun ⟨⟨mf, s₁⟩, f₁⟩ hm1 => ?_).trans
          ((simEnsureFile_bind_eagerRelate hinv0 rec.uid).trans hfl_rel)
        obtain ⟨hf1, _, _, hsrv₁, _, _, hmf_get, hmf_some⟩ :=
          simEnsureFile_support hinv0 rec.uid hm1
        subst f₁
        rcases Option.isSome_iff_exists.mp (hmf_some.trans (by simp [hfr])) with ⟨sf, rfl⟩
        rw [eagerRelate_setServer]
        simp only [eagerRelate, pmf_norm]
        refine PMF.map_congr_on_support _ _ _ fun fn hfn => ?_
        obtain ⟨sf', hfn_eq, hsf_eq⟩ := hfr ▸ buildEagerState_files_iff hfn rec.uid
        rw [hsf_eq sf (hmf_get sf rfl)] at hfn_eq
        have hsrv_eq : (buildEagerState s₁ f fn).simServers sid =
            some { uid := rec.uid, salt := sf.salt } := by
          simp [buildEagerState, PAKEtoAPAKESimState.getServer, hsrv₁,
            show s.serverSessions.lookup sid = none from hsv, hrec, hfn_eq]
        simp only [← hsrv_eq, Function.update_eq_self]

/-- Support and invariant preservation for `simEvalLocalRO`. -/
theorem simEvalLocalRO_support {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (hq : PAKEtoAPAKEHashQuery)
    {v : List Bool} {s' : PAKEtoAPAKESimState} {f' : APAKEState (List Bool)}
    (hx : ((v, s'), f') ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
      (simEvalLocalRO saltLen outLen hq s) f).support) :
    f' = f ∧ IdealLocalInv κ C (s', f) := by
  have hdraw : ∀ s₁, IdealLocalInv κ C (s₁, f) →
      ((v, s'), f') ∈ (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (do
          let val ← ProbOracleComp.sample (BitString.uniformBits (outLen s₁.secParam))
          return (val, { s₁ with roCache := (hq, val) :: s₁.roCache })) f).support →
      f' = f ∧ IdealLocalInv κ C (s', f) := fun s₁ hi1 hm => by
    simp only [BitString.eval_uniformBits, runWith_norm] at hm
    supp_cases hm
    exact ⟨rfl, { hi1 with }⟩
  unfold simEvalLocalRO at hx
  cases hlk : s.roCache.lookup hq with
  | some val =>
    simp only [hlk, runWith_norm] at hx
    supp_cases hx
    exact ⟨rfl, hinv⟩
  | none =>
    simp only [hlk] at hx
    split_ifs at hx with hsc
    · simp only [runWith_norm] at hx
      supp_cases hx with ⟨⟨⟨mf, s₁⟩, f₁⟩, hm1, hm2⟩
      obtain ⟨hf1, hinv1, _⟩ := simEnsureFile_support hinv hq.uid hm1
      subst f₁
      cases mf with
      | none => exact hdraw s₁ hinv1 hm2
      | some sf =>
        dsimp only at hm2
        split_ifs at hm2 with hsalt
        · simp only [eval_queryIdealBackdoor_runWith, fapakeOnBackdoor, runWith_norm,
            pmf_norm] at hm2
          split at hm2
          · simp only [runWith_norm] at hm2
            supp_cases hm2
            exact ⟨rfl, { hinv1 with }⟩
          · exact hdraw s₁ hinv1 hm2
        · exact hdraw s₁ hinv1 hm2
    · exact hdraw s hinv hx

/-- Hop 1 simulation for `simEvalLocalRO`: evaluating the simulated local random oracle matches
`evalEagerRO` on `EagerIdealState`. -/
theorem simEvalLocalRO_bind {saltLen outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {s : PAKEtoAPAKESimState} {f : APAKEState (List Bool)}
    (hinv : IdealLocalInv κ C (s, f)) (hq : PAKEtoAPAKEHashQuery) :
    (ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
        (simEvalLocalRO saltLen outLen hq s) f).bind
        (fun ((v, s'), f') => (eagerRelate saltLen outLen κ (s', f')).map fun e => (v, e)) =
      (eagerRelate saltLen outLen κ (s, f)).bind (evalEagerRO outLen κ C hq) := by
  have hro (s₁ : PAKEtoAPAKESimState) (v : List Bool) :
      eagerRelate saltLen outLen κ ({ s₁ with roCache := (hq, v) :: s₁.roCache }, f) =
        (eagerRelate saltLen outLen κ (s₁, f)).map fun e =>
          { e with roCache := (hq, v) :: e.roCache } :=
    eagerRelate_map_of_files_eq rfl fun _ => by
      simp only [buildEagerState, PAKEtoAPAKESimState.getServer, PAKEtoAPAKESimState.getClient,
        foldl_flushServerKeys_pakeOrder_eq]
  have hdraw {s₁ : PAKEtoAPAKESimState} (hsec : s₁.secParam = κ)
      (h : ∀ e ∈ (eagerRelate saltLen outLen κ (s₁, f)).support, evalEagerRO outLen κ C hq e =
        (BitString.uniformList (outLen κ)).map fun v =>
          (v, { e with roCache := (hq, v) :: e.roCache })) :
      ((ProbOracleComp.runWith (fapakeRoutedKernel false keyLen C)
          (ProbOracleComp.sample (BitString.uniformBits (outLen s₁.secParam)) >>= fun v =>
            pure (v, { s₁ with roCache := (hq, v) :: s₁.roCache })) f).bind
        fun ((v, s'), f') => (eagerRelate saltLen outLen κ (s', f')).map (v, ·)) =
      (eagerRelate saltLen outLen κ (s₁, f)).bind (evalEagerRO outLen κ C hq) := by
    simp only [BitString.eval_uniformBits, runWith_norm, pmf_norm, hro, congrArg outLen hsec]
    exact Eq.trans (by pmf_swap) (PMF.bind_congr_on_support _ _ _ fun e he => (h e he).symm)
  unfold simEvalLocalRO
  cases hlk : s.roCache.lookup hq with
  | some v =>
    simp only [runWith_norm, pmf_norm, eagerRelate]
    exact congrArg (PMF.bind _) (funext fun _ => by simp [evalEagerRO, buildEagerState, hlk])
  | none =>
    split_ifs with hsc
    · have h0 : (0 : Fin 2) ∈ C := hinv.serverCorrupt_iff.mp hsc
      rw [ProbOracleComp.runWith_bind, PMF.bind_bind]
      refine (PMF.bind_congr_on_support _ _ _ fun ⟨⟨mf, s₁⟩, f₁⟩ hm1 => ?_).trans
        (by rw [← PMF.bind_bind, simEnsureFile_bind_eagerRelate hinv hq.uid])
      obtain ⟨hf1, hinv1, hro₁, _, _, _, hget, hsome⟩ := simEnsureFile_support hinv hq.uid hm1
      subst f₁
      cases mf with
      | none =>
        exact hdraw hinv1.simSecParam fun e he => by
          supp_cases he [eagerRelate] with ⟨fn, hfn, rfl⟩
          simp [evalEagerRO, buildEagerState, hro₁, hlk, h0,
            Option.map_eq_none_iff.mp (buildEagerState_files_of_ensureFile hinv hm1 hfn)]
      | some sf =>
        rcases Option.isSome_iff_exists.mp hsome.symm with ⟨fr, hfu⟩
        have he_sf {e} (he : e ∈ (eagerRelate saltLen outLen κ (s₁, f)).support) :
            e.roCache = s.roCache ∧ e.files hq.uid = some (fr.password, sf) := by
          supp_cases he [eagerRelate] with ⟨fn, hfn, rfl⟩
          obtain ⟨_, hfn_eq, heq⟩ := hfu ▸ buildEagerState_files_iff hfn hq.uid
          exact ⟨hro₁, heq sf (hget sf rfl) ▸ hfn_eq⟩
        by_cases hsalt : sf.salt = hq.salt
        · simp only [hsalt, ↓reduceIte, eval_queryIdealBackdoor_runWith, fapakeOnBackdoor, hfu,
            hinv1.filesCompromised hq.uid fr hfu, h0, decide_true, Bool.true_and, runWith_norm,
            pmf_norm]
          by_cases hpw : hq.pw = fr.password
          · simp only [hpw, beq_self_eq_true, runWith_norm, pmf_norm, hro]
            exact PMF.bind_congr_on_support _ _ _ fun e he => by
              simp [evalEagerRO, he_sf he, hlk, h0, hsalt, hpw]
          · simp only [beq_eq_false_iff_ne.mpr hpw]
            exact hdraw hinv1.simSecParam fun e he => by
              simp [evalEagerRO, he_sf he, hlk, h0, hsalt, hpw]
        · simp only [hsalt, ↓reduceIte]
          exact hdraw hinv1.simSecParam fun e he => by simp [evalEagerRO, he_sf he, hlk, h0, hsalt]
    · exact hdraw hinv.simSecParam fun e he => by
        supp_cases he [eagerRelate] with ⟨fn, _, rfl⟩
        simp [evalEagerRO, buildEagerState, hlk, mt hinv.serverCorrupt_iff.mpr hsc]

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
