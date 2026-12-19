/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalRealFn
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 2 (Part A1): Unified Intermediate Real/Ideal Game Definitions and `G₀ = realFnStep`

Defines the unified game state (`MidState`), handler (`midStep isReal`), and invariants
(`MidStructInv`, `MidInv`) shared by `G₀ := midStep true` and `G₁ := midStep false`, and proves
exact `0`-error equivalence between `realLocalStep false` and `G₀` (`eval_realLocal_eq_g0`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.MidServerRec`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.MidClientRec`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.MidState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.midInit`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.midEvalAdvRO`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.midStepParty`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.midStepOuterNet`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.midStepSub`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.midStep`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.MidStructInv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.MidInv`: unified `G₀`/`G₁` state, handlers, and
  invariants.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_realLocal_eq_g0`: `0`-error equality between
  `realLocalStep false` and `G₀`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Unified games `G₀` (`midStep true`) and `G₁` (`midStep false`) -/

/-- Honest server session record in `MidState`. -/
structure MidServerRec : Type where
  /-- Target user identifier. -/
  uid : APAKEUserId
  /-- Salt copied from `uid`'s password file. -/
  salt : List Bool
  /-- Hardened verifier `rw` copied from `uid`'s password file. -/
  rw : List Bool
  /-- Current `fpake` interference status for `(0, sid)`. -/
  pakeStatus : PAKEStatus := .fresh
  /-- Delivered `fpake` key bundle once `newKey` has run on `(0, sid)`. -/
  pakeBundle : Option PAKEKeyBundle := none
  /-- Finalized aPAKE session outcome after key confirmation. -/
  outcome : Option (APAKEOutput (List Bool)) := none
  deriving DecidableEq

/-- Honest client session record in `MidState`. -/
structure MidClientRec : Type where
  /-- Target user identifier. -/
  uid : APAKEUserId
  /-- Client's login password input. -/
  pw : List Bool
  /-- Salt delivered to `(1, sid)` by the network adversary, once received. -/
  salt : Option (List Bool) := none
  /-- Derived verifier `rw = H(uid, salt, pw)` once `deliverSalt` has run. -/
  rw : Option (List Bool) := none
  /-- Current `fpake` interference status for `(1, sid)`. -/
  pakeStatus : PAKEStatus := .fresh
  /-- Delivered `fpake` key bundle once `newKey` has run on `(1, sid)`. -/
  pakeBundle : Option PAKEKeyBundle := none
  /-- Finalized aPAKE session outcome after key confirmation. -/
  outcome : Option (APAKEOutput (List Bool)) := none
  deriving DecidableEq

/-- State shared by `G₀` (`midStep true`) and `G₁` (`midStep false`). -/
@[ext] structure MidState : Type where
  /-- Registered password files `(pw, { salt, rw })`. -/
  files : APAKEUserId → Option (List Bool × SimFileRec)
  /-- Adversary-queried RO entries (in cons order, matching `PAKEtoAPAKESimState.roCache`). -/
  advRO : List (PAKEtoAPAKEHashQuery × List Bool)
  /-- Honest-party-only RO table (disjoint from `advRO` keys). -/
  honestRO : PAKEtoAPAKEHashQuery → Option (List Bool)
  /-- Finite key list covering the domain of `honestRO`. -/
  honestROKeys : List PAKEtoAPAKEHashQuery
  /-- Active honest server sessions (`0 ∉ C`). -/
  servers : PAKESessionId → Option MidServerRec
  /-- Active honest client sessions (`1 ∉ C`). -/
  clients : PAKESessionId → Option MidClientRec
  /-- Exact `fpake` session insertion order. -/
  pakeOrder : List PAKESessionKey
  /-- Monotone sticky bad-event flag. -/
  bad : Bool

/-- Initial state of `G₀` and `G₁`. -/
@[expose] def midInit : MidState :=
  { files := fun _ => none
    advRO := []
    honestRO := fun _ => none
    honestROKeys := []
    servers := fun _ => none
    clients := fun _ => none
    pakeOrder := []
    bad := false }

/-- Combined RO lookup `(advRO.lookup q).or (honestRO q)`. -/
@[expose] def MidState.roLookup (s : MidState) (q : PAKEtoAPAKEHashQuery) : Option (List Bool) :=
  (s.advRO.lookup q).or (s.honestRO q)

/-- All salts appearing in `advRO` or `honestROKeys`. -/
@[expose] def MidState.allROSalts (s : MidState) : List (List Bool) :=
  s.advRO.map (fun e => e.1.salt) ++ s.honestROKeys.map PAKEtoAPAKEHashQuery.salt

/-- All RO outputs appearing in `advRO` or `honestRO`. -/
@[expose] def MidState.allROOutputs (s : MidState) : List (List Bool) :=
  s.advRO.map Prod.snd ++ s.honestROKeys.filterMap s.honestRO

/-- Registered password of `uid` in `s`, if registered. -/
@[expose] def MidState.regPw (s : MidState) (uid : APAKEUserId) : Option (List Bool) :=
  (s.files uid).map Prod.fst

/-- Project `MidState` deterministically back to `RealFnState`. -/
private def midToRealFn (C : Finset (Fin 2)) (s : MidState) : RealFnState :=
  { files := fun u => (s.files u).map fun (_, sf) =>
      { salt := sf.salt, rw := sf.rw, compromised := decide ((0 : Fin 2) ∈ C) }
    servers := fun sid => (s.servers sid).map fun sv =>
      { uid := sv.uid, salt := sv.salt, outcome := sv.outcome }
    clients := fun sid => (s.clients sid).map fun cl =>
      { uid := cl.uid, pw := cl.pw, salt := cl.salt, outcome := cl.outcome }
    pake := fun k =>
      if k.party = 0 then
        (s.servers k.sid).map fun sv =>
          { password := sv.rw, status := sv.pakeStatus, key := sv.pakeBundle }
      else
        (s.clients k.sid).bind fun cl =>
          cl.rw.map fun rw =>
            { password := rw, status := cl.pakeStatus, key := cl.pakeBundle }
    pakeOrder := s.pakeOrder
    ro := fun q => s.roLookup q }

/-- Ideal-style server-confirmation acceptance predicate on `MidState`. -/
@[expose] def MidState.idealAcceptServerConfirm (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) (cl : MidClientRec) (salt : List Bool)
    (b₁ : PAKEKeyBundle) (tagS : List Bool) : Bool :=
  match cl.pakeStatus with
  | .compromised => decide (tagS = b₁.kcS)
  | .interrupted => false
  | .fresh =>
    if (0 : Fin 2) ∈ C then false
    else match s.servers sid with
      | some sv =>
        match sv.pakeBundle with
        | some b₀ =>
          decide (sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧ sv.salt = salt ∧
            s.regPw sv.uid = some cl.pw ∧ tagS = b₀.kcS)
        | none => false
      | none => false

/-- Ideal-style client-confirmation acceptance predicate on `MidState`. -/
@[expose] def MidState.idealAcceptClientConfirm (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) (sv : MidServerRec)
    (b₀ : PAKEKeyBundle) (tagC : List Bool) : Bool :=
  match sv.pakeStatus with
  | .compromised => decide (tagC = b₀.kcC)
  | .interrupted => false
  | .fresh =>
    if (1 : Fin 2) ∈ C then false
    else match s.clients sid with
      | some cl =>
        match cl.pakeBundle with
        | some b₁ =>
          decide (cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧ cl.salt = some sv.salt ∧
            s.regPw sv.uid = some cl.pw ∧ tagC = b₁.kcC)
        | none => false
      | none => false

/-- Adversary RO evaluation shared by `G₀` (`isReal = true`) and `G₁` (`isReal = false`). -/
@[expose] noncomputable def midEvalAdvRO (isReal : Bool) (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (s : MidState) :
    PMF (List Bool × MidState) :=
  match s.advRO.lookup hq with
  | some v => PMF.pure (v, s)
  | none =>
    if !isReal && decide ((0 : Fin 2) ∈ C) &&
        match s.files hq.uid with
        | some (pwReg, sf) => decide (sf.salt = hq.salt ∧ hq.pw = pwReg)
        | none => false then
      let rw := match s.files hq.uid with | some (_, sf) => sf.rw | none => []
      PMF.pure (rw,
        { s with
          advRO := (hq, rw) :: s.advRO
          honestRO := Function.update s.honestRO hq none
          honestROKeys := s.honestROKeys.filter (· != hq) })
    else match s.honestRO hq with
      | some v =>
        PMF.pure (v,
          { s with
            advRO := (hq, v) :: s.advRO
            honestRO := Function.update s.honestRO hq none
            honestROKeys := s.honestROKeys.filter (· != hq) })
      | none =>
        (BitString.uniformList (outLen κ)).map fun v =>
          let roColl := decide (v ∈ s.allROOutputs)
          (v, { s with advRO := (hq, v) :: s.advRO, bad := s.bad || roColl })

/-- Party-port step handler of `midStep`. -/
@[expose] noncomputable def midStepParty (isReal : Bool) (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput) (s : MidState) :
    PMF (Option (APAKEOutput (List Bool)) × MidState) :=
  if i ∈ C then PMF.pure (none, s)
  else match x with
    | .storePwdFile uid pw =>
      match s.files uid with
      | some _ => PMF.pure (none, s)
      | none =>
        (BitString.uniformList (saltLen κ)).bind fun salt =>
          let hq : PAKEtoAPAKEHashQuery := { uid := uid, salt := salt, pw := pw }
          let saltHit := decide (salt ∈ s.allROSalts)
          if !isReal && saltHit && decide ((0 : Fin 2) ∈ C) then
            (BitString.uniformList (outLen κ)).map fun rw =>
              let addH := (s.roLookup hq).isNone
              (none,
                { s with
                  files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
                  honestRO :=
                    if addH then Function.update s.honestRO hq (some rw) else s.honestRO
                  honestROKeys := if addH then hq :: s.honestROKeys else s.honestROKeys
                  bad := true })
          else match s.roLookup hq with
            | some rw =>
              PMF.pure (none,
                { s with
                  files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
                  bad := s.bad || saltHit })
            | none =>
              (BitString.uniformList (outLen κ)).map fun rw =>
                let roColl := decide (rw ∈ s.allROOutputs)
                (none,
                  { s with
                    files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
                    honestRO := Function.update s.honestRO hq (some rw)
                    honestROKeys := hq :: s.honestROKeys
                    bad := s.bad || saltHit || roColl })
    | .compromiseFile _ => PMF.pure (none, s)
    | .serverSession sid uid =>
      if i = 0 then
        match s.files uid, s.servers sid with
        | some (_, sf), none =>
          let k : PAKESessionKey := PAKESessionKey.mk 0 sid
          PMF.pure (none,
            { s with
              servers := Function.update s.servers sid
                (some { uid := uid, salt := sf.salt, rw := sf.rw })
              pakeOrder := if k ∈ s.pakeOrder then s.pakeOrder else s.pakeOrder ++ [k] })
        | _, _ => PMF.pure (none, s)
      else PMF.pure (none, s)
    | .clientSession sid uid pw =>
      if i = 1 then
        match s.clients sid with
        | none =>
          PMF.pure (none,
            { s with
              clients := Function.update s.clients sid (some { uid := uid, pw := pw }) })
        | some _ => PMF.pure (none, s)
      else PMF.pure (none, s)
    | .poll sid =>
      if i = 0 then PMF.pure ((s.servers sid).bind MidServerRec.outcome, s)
      else PMF.pure ((s.clients sid).bind MidClientRec.outcome, s)

/-- Outer-network step handler of `midStep`. -/
@[expose] noncomputable def midStepOuterNet (isReal : Bool) (outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ) (s : MidState) :
    PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × MidState) :=
  match nq with
  | .readPwdFile uid =>
    if (0 : Fin 2) ∈ C then
      PMF.pure (.inr (.inl (.pwdFile ((s.files uid).map fun x => (x.2.salt, x.2.rw)))), s)
    else PMF.pure (.inr (.inl (.pwdFile none)), s)
  | .readServerSalt sid =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.serverSalt none)), s)
    else PMF.pure
      (.inr (.inl (.serverSalt ((s.servers sid).map fun r => (r.uid, r.salt)))), s)
  | .deliverSalt sid salt =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), s)
    else match s.clients sid with
      | some cl =>
        match cl.salt with
        | none =>
          let hq : PAKEtoAPAKEHashQuery := { uid := cl.uid, salt := salt, pw := cl.pw }
          let k : PAKESessionKey := PAKESessionKey.mk 1 sid
          let pOrd := if k ∈ s.pakeOrder then s.pakeOrder else s.pakeOrder ++ [k]
          match s.roLookup hq with
          | some rw =>
            PMF.pure (.inr (.inl (.ack true)),
              { s with
                clients := Function.update s.clients sid
                  (some { cl with salt := some salt, rw := some rw })
                pakeOrder := pOrd })
          | none =>
            (BitString.uniformList (outLen κ)).map fun rw =>
              let roColl := decide (rw ∈ s.allROOutputs)
              (.inr (.inl (.ack true)),
                { s with
                  honestRO := Function.update s.honestRO hq (some rw)
                  honestROKeys := hq :: s.honestROKeys
                  clients := Function.update s.clients sid
                    (some { cl with salt := some salt, rw := some rw })
                  pakeOrder := pOrd
                  bad := s.bad || roColl })
        | some _ => PMF.pure (.inr (.inl (.ack false)), s)
      | none => PMF.pure (.inr (.inl (.ack false)), s)
  | .readServerConfirm sid =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), s)
    else PMF.pure
      (.inr (.inl (.confirmTag ((s.servers sid).bind fun r =>
        r.pakeBundle.map PAKEKeyBundle.kcS))), s)
  | .readClientConfirm sid =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), s)
    else match s.clients sid with
      | some cl =>
        if cl.salt.isSome then
          PMF.pure (.inr (.inl (.confirmTag (cl.pakeBundle.map PAKEKeyBundle.kcC))), s)
        else PMF.pure (.inr (.inl (.confirmTag none)), s)
      | none => PMF.pure (.inr (.inl (.confirmTag none)), s)
  | .deliverServerConfirm sid tagS =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), s)
    else match s.clients sid with
      | some cl =>
        match cl.salt with
        | some salt =>
          if cl.outcome.isNone then
            match cl.pakeBundle with
            | some b₁ =>
              let idealAcc := s.idealAcceptServerConfirm C sid cl salt b₁ tagS
              let realAcc := decide (tagS = b₁.kcS)
              let acc := if isReal then realAcc else idealAcc
              let dec : APAKEOutput (List Bool) := if acc then .key b₁.key else .abort
              let tagBad := decide (realAcc ≠ idealAcc)
              PMF.pure (.inr (.inl (.ack true)),
                { s with
                  clients := Function.update s.clients sid
                    (some { cl with outcome := some dec })
                  bad := s.bad || tagBad })
            | none => PMF.pure (.inr (.inl (.ack false)), s)
          else PMF.pure (.inr (.inl (.ack false)), s)
        | none => PMF.pure (.inr (.inl (.ack false)), s)
      | none => PMF.pure (.inr (.inl (.ack false)), s)
  | .deliverClientConfirm sid tagC =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), s)
    else match s.servers sid with
      | some sv =>
        if sv.outcome.isNone then
          match sv.pakeBundle with
          | some b₀ =>
            let idealAcc := s.idealAcceptClientConfirm C sid sv b₀ tagC
            let realAcc := decide (tagC = b₀.kcC)
            let acc := if isReal then realAcc else idealAcc
            let dec : APAKEOutput (List Bool) := if acc then .key b₀.key else .abort
            let tagBad := decide (realAcc ≠ idealAcc)
            PMF.pure (.inr (.inl (.ack true)),
              { s with
                servers := Function.update s.servers sid
                  (some { sv with outcome := some dec })
                bad := s.bad || tagBad })
          | none => PMF.pure (.inr (.inl (.ack false)), s)
        else PMF.pure (.inr (.inl (.ack false)), s)
      | none => PMF.pure (.inr (.inl (.ack false)), s)

/-- Subroutine-port (`fpake` / `froBits`) step handler of `midStep`. -/
@[expose] noncomputable def midStepSub (isReal : Bool) (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j)) (s : MidState) :
    PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × MidState) :=
  match j, sq with
  | 0, .inl _ => PMF.pure (.inr (.inr ⟨0, .inl none⟩), s)
  | 0, .inr bq =>
    match bq with
    | .listSessions =>
      let views := s.pakeOrder.filterMap fun k =>
        if k.party = 0 then
          (s.servers k.sid).map fun sv =>
            (k, { status := sv.pakeStatus, completed := sv.pakeBundle.isSome })
        else
          (s.clients k.sid).bind fun cl =>
            if cl.salt.isSome then
              some (k, { status := cl.pakeStatus, completed := cl.pakeBundle.isSome })
            else none
      PMF.pure (.inr (.inr ⟨0, .inr (.sessionList views)⟩), s)
    | .readSession sid p =>
      let v : Option PAKEPartyView :=
        if p = 0 then
          (s.servers sid).map fun sv =>
            { status := sv.pakeStatus, completed := sv.pakeBundle.isSome }
        else
          (s.clients sid).bind fun cl =>
            if cl.salt.isSome then
              some { status := cl.pakeStatus, completed := cl.pakeBundle.isSome }
            else none
      PMF.pure (.inr (.inr ⟨0, .inr (.sessionView v)⟩), s)
    | .testPwd sid p rwGuess =>
      if p = 0 then
        match s.servers sid with
        | some sv =>
          if sv.pakeStatus == .fresh && sv.pakeBundle.isNone then
            let pw₀ := (s.regPw sv.uid).getD []
            let hq₀ : PAKEtoAPAKEHashQuery := { uid := sv.uid, salt := sv.salt, pw := pw₀ }
            let realOk := decide (rwGuess = sv.rw)
            let idealOk :=
              match findHashPreimage sv.uid sv.salt rwGuess s.advRO with
              | some pwGuess => decide (s.regPw sv.uid = some pwGuess)
              | none => false
            let ok := if isReal then realOk else idealOk
            let st : PAKEStatus := if ok then .compromised else .interrupted
            let blindHit := decide ((s.advRO.lookup hq₀).isNone ∧ rwGuess = sv.rw)
            PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
              { s with
                servers := Function.update s.servers sid (some { sv with pakeStatus := st })
                bad := s.bad || blindHit })
          else PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), s)
        | none => PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), s)
      else
        match s.clients sid with
        | some cl =>
          match cl.salt, cl.rw with
          | some salt, some rw₁ =>
            if cl.pakeStatus == .fresh && cl.pakeBundle.isNone then
              let hq₁ : PAKEtoAPAKEHashQuery := { uid := cl.uid, salt := salt, pw := cl.pw }
              let realOk := decide (rwGuess = rw₁)
              let useImp : Bool :=
                if (0 : Fin 2) ∈ C then
                  match s.files cl.uid with
                  | some (_, sf) => sf.salt == salt && sf.rw == rwGuess
                  | none => false
                else false
              let idealOk :=
                if useImp then decide (s.regPw cl.uid = some cl.pw)
                else match findHashPreimage cl.uid salt rwGuess s.advRO with
                  | some pwGuess => decide (pwGuess = cl.pw)
                  | none => false
              let ok := if isReal then realOk else idealOk
              let st : PAKEStatus := if ok then .compromised else .interrupted
              let isExposedFile : Bool :=
                if (0 : Fin 2) ∈ C then
                  match s.files cl.uid with
                  | some (pwReg, sf) => decide (sf.salt = salt ∧ pwReg = cl.pw)
                  | none => false
                else false
              let blindHit :=
                decide ((s.advRO.lookup hq₁).isNone ∧ isExposedFile = false ∧ rwGuess = rw₁)
              PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
                { s with
                  clients := Function.update s.clients sid (some { cl with pakeStatus := st })
                  bad := s.bad || blindHit })
            else PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), s)
          | _, _ => PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), s)
        | none => PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), s)
    | .newKey sid p chosen? =>
      if p = 0 then
        match s.servers sid with
        | none => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), s)
        | some sv =>
          if sv.pakeBundle.isSome then
            PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
              (some { status := sv.pakeStatus, completed := true }))⟩), s)
          else
            let fixedKey : Option PAKEKeyBundle :=
              match sv.pakeStatus with
              | .compromised => chosen?
              | .interrupted => none
              | .fresh =>
                if (1 : Fin 2) ∈ C then none
                else match s.clients sid with
                  | some cl =>
                    let matchPartner : Bool :=
                      if isReal then decide (cl.pakeStatus = .fresh ∧ cl.rw = some sv.rw)
                      else decide (cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧
                        cl.salt = some sv.salt ∧ s.regPw sv.uid = some cl.pw)
                    if matchPartner then cl.pakeBundle else none
                  | none => none
            match fixedKey with
            | some b =>
              PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
                (some { status := sv.pakeStatus, completed := true }))⟩),
                { s with
                  servers := Function.update s.servers sid
                    (some { sv with pakeBundle := some b }) })
            | none =>
              (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
                (.inr (.inr ⟨0, .inr (.keyDelivered
                  (some { status := sv.pakeStatus, completed := true }))⟩),
                 { s with
                   servers := Function.update s.servers sid
                     (some { sv with pakeBundle := some b }) })
      else
        match s.clients sid with
        | none => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), s)
        | some cl =>
          match cl.salt, cl.rw with
          | some salt, some rw₁ =>
            if cl.pakeBundle.isSome then
              PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
                (some { status := cl.pakeStatus, completed := true }))⟩), s)
            else
              let fixedKey : Option PAKEKeyBundle :=
                match cl.pakeStatus with
                | .compromised => chosen?
                | .interrupted => none
                | .fresh =>
                  if (0 : Fin 2) ∈ C then none
                  else match s.servers sid with
                    | some sv =>
                      let matchPartner : Bool :=
                        if isReal then decide (sv.pakeStatus = .fresh ∧ sv.rw = rw₁)
                        else decide (sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧
                          sv.salt = salt ∧ s.regPw sv.uid = some cl.pw)
                      if matchPartner then sv.pakeBundle else none
                    | none => none
              match fixedKey with
              | some b =>
                PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
                  (some { status := cl.pakeStatus, completed := true }))⟩),
                  { s with
                    clients := Function.update s.clients sid
                      (some { cl with pakeBundle := some b }) })
              | none =>
                (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
                  (.inr (.inr ⟨0, .inr (.keyDelivered
                    (some { status := cl.pakeStatus, completed := true }))⟩),
                   { s with
                     clients := Function.update s.clients sid
                       (some { cl with pakeBundle := some b }) })
          | _, _ => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), s)
  | 1, .inl (i, hq) =>
    if i ∈ C then
      (midEvalAdvRO isReal outLen κ C hq s).map fun (v, s') =>
        (.inr (.inr ⟨1, .inl (some v)⟩), s')
    else PMF.pure (.inr (.inr ⟨1, .inl none⟩), s)
  | 1, .inr hq =>
    (midEvalAdvRO isReal outLen κ C hq s).map fun (v, s') =>
      (.inr (.inr ⟨1, .inr v⟩), s')

/-- Single-step `PMF` handler of games `G₀` (`isReal = true`) and `G₁` (`isReal = false`). -/
@[expose] noncomputable def midStep (isReal : Bool) (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (s : MidState) : PMF (PAKEtoAPAKELocalExecSpec q × MidState) :=
  match q with
  | .inl (i, x) => midStepParty isReal saltLen outLen κ C i x s
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr (.outer nq)) => midStepOuterNet isReal outLen κ C nq s
  | .inr (.inr (.sub j sq)) => midStepSub isReal outLen keyLen kcLen κ C j sq s

/-! ### 2. Structural invariants and small helpers -/

/-- Structural invariant preserved by `midStep`, needed for `eval_g0_eq_realFn`. -/
@[expose] def MidStructInv (C : Finset (Fin 2)) (s : MidState) : Prop :=
  (∀ sid sv, s.servers sid = some sv → (0 : Fin 2) ∉ C) ∧
  (∀ sid cl, s.clients sid = some cl → (1 : Fin 2) ∉ C ∧ (cl.salt.isSome ↔ cl.rw.isSome) ∧
    (cl.salt = none → cl.pakeStatus = .fresh ∧ cl.pakeBundle = none)) ∧
  (∀ q, (s.advRO.lookup q).isSome → s.honestRO q = none)

/-- `midInit` satisfies `MidStructInv C`. -/
private theorem midStructInv_init (C : Finset (Fin 2)) : MidStructInv C midInit := by
  refine ⟨fun _ _ h => ?_, fun _ _ h => ?_, fun _ _ => rfl⟩ <;> cases h

/-- Good-state invariant preserved by `midStep false` (`G₁`) while `s.bad = false`. -/
@[expose] def MidInv (C : Finset (Fin 2)) (s : MidState) : Prop :=
  MidStructInv C s ∧
  (∀ q, (s.honestRO q).isSome → q ∈ s.honestROKeys) ∧
  (∀ q ∈ s.honestROKeys, (s.honestRO q).isSome) ∧
  s.honestROKeys.Nodup ∧
  (s.advRO.map Prod.fst).Nodup ∧
  (s.bad = false →
    s.allROOutputs.Nodup ∧
    (∀ u pw sf, s.files u = some (pw, sf) →
      s.roLookup { uid := u, salt := sf.salt, pw := pw } = some sf.rw) ∧
    (∀ sid sv, s.servers sid = some sv →
      ∃ pw sf, s.files sv.uid = some (pw, sf) ∧ sv.salt = sf.salt ∧ sv.rw = sf.rw) ∧
    (∀ sid cl salt rw, s.clients sid = some cl → cl.salt = some salt → cl.rw = some rw →
      s.roLookup { uid := cl.uid, salt := salt, pw := cl.pw } = some rw))

/-- `midInit` satisfies `MidInv C`. -/
theorem midInv_init (C : Finset (Fin 2)) : MidInv C midInit := by
  refine ⟨midStructInv_init C, fun _ h => ?_, fun _ h => ?_, List.nodup_nil, List.nodup_nil,
    fun _ => ⟨List.nodup_nil, fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ _ _ _ h => ?_⟩⟩
  · simp [midInit] at h
  · cases h
  · cases h
  · cases h
  · cases h

private theorem midStructInv_addHonestRO {s : MidState}
    (hDisj : ∀ q, (s.advRO.lookup q).isSome → s.honestRO q = none)
    (hq : PAKEtoAPAKEHashQuery) (rw : List Bool) (hnone : s.roLookup hq = none) :
    ∀ q', (s.advRO.lookup q').isSome → Function.update s.honestRO hq (some rw) q' = none := by
  intro q' hq'
  have hne : q' ≠ hq := fun heq => by
    subst heq
    dsimp only [MidState.roLookup] at hnone
    cases ha : s.advRO.lookup q' <;> simp [ha] at hq' hnone
  rw [Function.update_of_ne hne]
  exact hDisj q' hq'

/-! ### 3. Link 1: `G₀` (`midStep true`) equals `realFnStep` (`0` error) -/

/-- `midEvalAdvRO true` preserves `MidStructInv C` and projects to `RandomOracle.answer`. -/
private theorem midEvalAdvRO_true_toRealFn (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (s : MidState) (hinv : MidStructInv C s) :
    (∀ v s', (v, s') ∈ (midEvalAdvRO true outLen κ C hq s).support → MidStructInv C s') ∧
    (midEvalAdvRO true outLen κ C hq s).map (fun (v, s') => (v, midToRealFn C s')) =
      (RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) hq (midToRealFn C s).ro).map
        fun (v, ro') => (v, { midToRealFn C s with ro := ro' }) := by
  have ⟨hS, hC, hDisj⟩ := hinv
  dsimp only [midEvalAdvRO, RandomOracle.answer, midToRealFn, MidState.roLookup]
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases ha : s.advRO.lookup hq with
  | some v =>
    refine ⟨fun _ _ hm => by
      supp_cases hm
      exact ⟨hS, hC, hDisj⟩, ?_⟩
    simp
  | none =>
    simp only [Option.none_or]
    cases hh : s.honestRO hq with
    | some v =>
      simp only [PMF.pure_map]
      refine ⟨fun _ _ hm => ?_, ?_⟩
      · supp_cases hm
        refine ⟨hS, hC, fun q hq' => ?_⟩
        by_cases hqk : q = hq
        · subst hqk
          simp
        · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] at hq'
          simp [Function.update_of_ne hqk, hDisj q hq']
      · congr 1
        congr 1
        congr 1
        funext q
        by_cases hqk : q = hq
        · subst hqk
          simp [ha, hh]
        · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk, Function.update_of_ne hqk]
    | none =>
      simp only [PMF.map_comp]
      refine ⟨fun _ _ hm => ?_, ?_⟩
      · rw [PMF.mem_support_map_iff] at hm
        rcases hm with ⟨v, _, heq⟩
        cases heq
        refine ⟨hS, hC, fun q hq' => ?_⟩
        by_cases hqk : q = hq
        · subst hqk
          exact hh
        · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] at hq'
          exact hDisj q hq'
      · congr 1
        funext v
        dsimp only [Function.comp_apply]
        congr 1
        congr 1
        funext q
        by_cases hqk : q = hq
        · subst hqk
          simp
        · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk, Function.update_of_ne hqk]

private theorem midToRealFn_pure_step {α : Type} {C : Finset (Fin 2)}
    {s : MidState} (hinv : MidStructInv C s) (r : α) :
    (∀ a s', (a, s') ∈ (PMF.pure (r, s)).support → MidStructInv C s') ∧
    (PMF.pure (r, s)).map (fun (a, s') => (a, midToRealFn C s')) =
      PMF.pure (r, midToRealFn C s) :=
  ⟨fun _ _ hm => by
    supp_cases hm
    exact hinv, PMF.pure_map _ _⟩

private theorem midToRealFn_roLookup_addHonestRO (s : MidState)
    (hq : PAKEtoAPAKEHashQuery) (rw : List Bool) (hlk : s.roLookup hq = none)
    (q' : PAKEtoAPAKEHashQuery) :
    (s.advRO.lookup q').or (Function.update s.honestRO hq (some rw) q') =
      Function.update (s.roLookup) hq (some rw) q' := by
  by_cases hqk : q' = hq
  · subst hqk
    dsimp only [MidState.roLookup] at hlk
    cases ha : s.advRO.lookup q' <;> simp [ha] at hlk ⊢
  · simp [Function.update_of_ne hqk, MidState.roLookup]

private theorem midStructInv_update_servers {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidStructInv C s) (h0 : (0 : Fin 2) ∉ C) (sid : PAKESessionId) (sv : MidServerRec)
    (ord : List PAKESessionKey) (b : Bool) :
    MidStructInv C { s with
      servers := Function.update s.servers sid (some sv), pakeOrder := ord, bad := b } := by
  obtain ⟨hS, hC, hDisj⟩ := hinv
  refine ⟨fun sid' sv' hsv' => ?_, hC, hDisj⟩
  by_cases hsid : sid' = sid
  · exact h0
  · simp only [Function.update_of_ne hsid] at hsv'
    exact hS sid' sv' hsv'

private theorem midStructInv_update_clients {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidStructInv C s) (h1 : (1 : Fin 2) ∉ C) (sid : PAKESessionId) (cl : MidClientRec)
    (hiff : cl.salt.isSome ↔ cl.rw.isSome)
    (hnone : cl.salt = none → cl.pakeStatus = .fresh ∧ cl.pakeBundle = none)
    (ho : PAKEtoAPAKEHashQuery → Option (List Bool)) (keys : List PAKEtoAPAKEHashQuery)
    (hD : ∀ q', (s.advRO.lookup q').isSome → ho q' = none)
    (ord : List PAKESessionKey) (b : Bool) :
    MidStructInv C { s with
      honestRO := ho, honestROKeys := keys, clients := Function.update s.clients sid (some cl),
      pakeOrder := ord, bad := b } := by
  obtain ⟨hS, hC, _⟩ := hinv
  refine ⟨hS, fun sid' cl' hcl' => ?_, hD⟩
  by_cases hsid : sid' = sid
  · subst hsid
    simp only [Function.update_self, Option.some.injEq] at hcl'
    subst hcl'
    exact ⟨h1, hiff, hnone⟩
  · simp only [Function.update_of_ne hsid] at hcl'
    exact hC sid' cl' hcl'

private theorem midToRealFn_update_servers (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) (sv : MidServerRec) (ord : List PAKESessionKey) (b : Bool) :
    midToRealFn C { s with
        servers := Function.update s.servers sid (some sv), pakeOrder := ord, bad := b } =
      { midToRealFn C s with
        servers := Function.update (midToRealFn C s).servers sid
          (some { uid := sv.uid, salt := sv.salt, outcome := sv.outcome })
        pake := Function.update (midToRealFn C s).pake (PAKESessionKey.mk 0 sid)
          (some { password := sv.rw, status := sv.pakeStatus, key := sv.pakeBundle })
        pakeOrder := ord } := by
  dsimp only [midToRealFn]
  congr 1
  · funext sid'
    by_cases hsid : sid' = sid <;> simp [hsid]
  · funext ⟨p', sid'⟩
    by_cases hp' : p' = 0
    · subst hp'
      by_cases hsid : sid' = sid <;> simp [hsid]
    · have hne : PAKESessionKey.mk p' sid' ≠ PAKESessionKey.mk 0 sid := fun h =>
        hp' (congrArg PAKESessionKey.party h)
      simp [hp', hne]

private theorem midToRealFn_update_clients (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) (cl : MidClientRec)
    (ho : PAKEtoAPAKEHashQuery → Option (List Bool)) (keys : List PAKEtoAPAKEHashQuery)
    (ord : List PAKESessionKey) (b : Bool) :
    midToRealFn C { s with
        honestRO := ho, honestROKeys := keys, clients := Function.update s.clients sid (some cl),
        pakeOrder := ord, bad := b } =
      { midToRealFn C s with
        clients := Function.update (midToRealFn C s).clients sid
          (some { uid := cl.uid, pw := cl.pw, salt := cl.salt, outcome := cl.outcome })
        pake := Function.update (midToRealFn C s).pake (PAKESessionKey.mk 1 sid)
          (cl.rw.map fun rw => { password := rw, status := cl.pakeStatus, key := cl.pakeBundle })
        pakeOrder := ord
        ro := fun q => (s.advRO.lookup q).or (ho q) } := by
  dsimp only [midToRealFn, MidState.roLookup]
  congr 1
  · funext sid'
    by_cases hsid : sid' = sid <;> simp [hsid]
  · funext ⟨p', sid'⟩
    by_cases hp' : p' = 0
    · simp [hp']
    · have hp1 : p' = 1 := by omega
      subst hp1
      by_cases hsid : sid' = sid <;> simp [hp', hsid]

private theorem midToRealFn_update_servers_pake {C : Finset (Fin 2)} {s : MidState}
    {sid : PAKESessionId} {sv : MidServerRec} (hgs : s.servers sid = some sv)
    (st : PAKEStatus) (bn : Option PAKEKeyBundle) (b : Bool) :
    midToRealFn C { s with
        servers := Function.update s.servers sid
          (some { sv with pakeStatus := st, pakeBundle := bn })
        bad := b } =
      { midToRealFn C s with
        pake := Function.update (midToRealFn C s).pake (PAKESessionKey.mk 0 sid)
          (some { password := sv.rw, status := st, key := bn }) } := by
  have h := midToRealFn_update_servers C s sid { sv with pakeStatus := st, pakeBundle := bn }
    s.pakeOrder b
  have hself : Function.update (midToRealFn C s).servers sid
      (some { uid := sv.uid, salt := sv.salt, outcome := sv.outcome }) =
      (midToRealFn C s).servers :=
    Function.update_eq_self_iff.mpr (by simp [midToRealFn, hgs])
  rw [h, hself]
  rfl

private theorem midToRealFn_update_clients_pake {C : Finset (Fin 2)} {s : MidState}
    {sid : PAKESessionId} {cl : MidClientRec} {salt rw : List Bool}
    (hgc : s.clients sid = some cl) (hs : cl.salt = some salt)
    (st : PAKEStatus) (bn : Option PAKEKeyBundle) (b : Bool) :
    midToRealFn C { s with
        clients := Function.update s.clients sid
          (some { cl with salt := some salt, rw := some rw, pakeStatus := st, pakeBundle := bn })
        bad := b } =
      { midToRealFn C s with
        pake := Function.update (midToRealFn C s).pake (PAKESessionKey.mk 1 sid)
          (some { password := rw, status := st, key := bn }) } := by
  have h := midToRealFn_update_clients C s sid
    { cl with salt := some salt, rw := some rw, pakeStatus := st, pakeBundle := bn }
    s.honestRO s.honestROKeys s.pakeOrder b
  have hself : Function.update (midToRealFn C s).clients sid
      (some { uid := cl.uid, pw := cl.pw, salt := some salt, outcome := cl.outcome }) =
      (midToRealFn C s).clients :=
    Function.update_eq_self_iff.mpr (by simp [midToRealFn, hgc, hs])
  rw [h, hself, Option.map_some]
  rfl

/-- `storePwdFile` party-port projection from `midStepParty true` to `realFnStepParty`. -/
private theorem midStepParty_storePwdFile_true_toRealFn (saltLen outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (uid : APAKEUserId) (pw : List Bool)
    (s : MidState) (hinv : MidStructInv C s) :
    (∀ a s', (a, s') ∈ (midStepParty true saltLen outLen κ C i (.storePwdFile uid pw) s).support →
      MidStructInv C s') ∧
    (midStepParty true saltLen outLen κ C i (.storePwdFile uid pw) s).map
        (fun (a, s') => (a, midToRealFn C s')) =
      realFnStepParty saltLen outLen κ C i (.storePwdFile uid pw) (midToRealFn C s) := by
  have ⟨hS, hC, hDisj⟩ := hinv
  by_cases hi : i ∈ C
  · simp only [midStepParty, realFnStepParty, hi, ↓reduceIte]
    exact midToRealFn_pure_step hinv _
  · simp only [midStepParty, realFnStepParty, hi, ↓reduceIte]
    cases hgf : s.files uid with
    | some _ =>
      simp only [midToRealFn, hgf, Option.map_some]
      exact midToRealFn_pure_step hinv _
    | none =>
      simp only [midToRealFn, hgf, Option.map_none, Bool.not_true, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, PMF.map_bind]
      refine ⟨fun _ _ hm => ?_, ?_⟩
      · rw [PMF.mem_support_bind_iff] at hm
        rcases hm with ⟨salt, _, hm⟩
        cases hlk : s.roLookup { uid := uid, salt := salt, pw := pw } with
        | some rw =>
          simp only [hlk, PMF.mem_support_pure_iff, Prod.mk.injEq] at hm
          rcases hm with ⟨_, rfl⟩
          exact hinv
        | none =>
          simp only [hlk, PMF.mem_support_map_iff] at hm
          rcases hm with ⟨rw, _, heq⟩
          cases heq
          exact ⟨hS, hC, midStructInv_addHonestRO hDisj _ rw hlk⟩
      · congr 1
        funext salt
        dsimp only [RandomOracle.answer]
        cases hlk : s.roLookup { uid := uid, salt := salt, pw := pw } with
        | some rw =>
          simp only [PMF.pure_map]
          congr 1
          congr 1
          congr 1
          funext u
          by_cases hu : u = uid <;> simp [hu]
        | none =>
          simp only [PMF.map_comp]
          congr 1
          funext rw
          dsimp only [Function.comp_apply, midToRealFn, MidState.roLookup]
          congr 1
          congr 1
          · funext u
            by_cases hu : u = uid <;> simp [hu]
          · funext q'
            exact midToRealFn_roLookup_addHonestRO s _ rw hlk q'

/-- Party-port projection from `midStepParty true` to `realFnStepParty`. -/
private theorem midStepParty_true_toRealFn (saltLen outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : APAKEInput) (s : MidState) (hinv : MidStructInv C s) :
    (∀ a s', (a, s') ∈ (midStepParty true saltLen outLen κ C i x s).support →
      MidStructInv C s') ∧
    (midStepParty true saltLen outLen κ C i x s).map (fun (a, s') => (a, midToRealFn C s')) =
      realFnStepParty saltLen outLen κ C i x (midToRealFn C s) := by
  have ⟨hS, hC, hDisj⟩ := hinv
  by_cases hi : i ∈ C
  · simp only [midStepParty, realFnStepParty, hi, ↓reduceIte]
    exact midToRealFn_pure_step hinv _
  · cases x with
    | storePwdFile uid pw =>
      exact midStepParty_storePwdFile_true_toRealFn saltLen outLen κ C i uid pw s hinv
    | compromiseFile _ =>
      simp only [midStepParty, realFnStepParty, hi, ↓reduceIte]
      exact midToRealFn_pure_step hinv _
    | serverSession sid uid =>
      simp only [midStepParty, realFnStepParty, hi, ↓reduceIte]
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte]
        cases hgf : s.files uid with
        | none =>
          simp only [midToRealFn, hgf, Option.map_none]
          exact midToRealFn_pure_step hinv _
        | some x =>
          rcases x with ⟨pw, sf⟩
          cases hgs : s.servers sid with
          | some _ =>
            simp only [midToRealFn, hgf, hgs, Option.map_some]
            exact midToRealFn_pure_step hinv _
          | none =>
            simp only [PMF.pure_map]
            refine ⟨fun _ _ hm => ?_, ?_⟩
            · supp_cases hm
              exact midStructInv_update_servers hinv hi sid _ _ _
            · rw [midToRealFn_update_servers]
              dsimp only [RealFnState.addPake]
              have hf' : (midToRealFn C s).files uid =
                  some { salt := sf.salt, rw := sf.rw,
                         compromised := decide ((0 : Fin 2) ∈ C) } := by
                simp [midToRealFn, hgf]
              have hs' : (midToRealFn C s).servers sid = none := by simp [midToRealFn, hgs]
              have hp' : (midToRealFn C s).pake (PAKESessionKey.mk 0 sid) = none := by
                simp [midToRealFn, hgs]
              simp only [hf', hs', hp', hi, ↓reduceIte]
              rfl
      · simp only [hi0, ↓reduceIte]
        exact midToRealFn_pure_step hinv _
    | clientSession sid uid pw =>
      simp only [midStepParty, realFnStepParty, hi, ↓reduceIte]
      by_cases hi1 : i = 1
      · subst hi1
        simp only [↓reduceIte]
        cases hgc : s.clients sid with
        | some _ =>
          simp only [midToRealFn, hgc, Option.map_some]
          exact midToRealFn_pure_step hinv _
        | none =>
          simp only [PMF.pure_map]
          refine ⟨fun _ _ hm => ?_, ?_⟩
          · supp_cases hm
            exact midStructInv_update_clients hinv hi sid _ (by simp) (fun _ => ⟨rfl, rfl⟩)
              s.honestRO s.honestROKeys hDisj s.pakeOrder s.bad
          · rw [midToRealFn_update_clients]
            have hc' : (midToRealFn C s).clients sid = none := by simp [midToRealFn, hgc]
            have hp_self : Function.update (midToRealFn C s).pake (PAKESessionKey.mk 1 sid) none =
                (midToRealFn C s).pake :=
              Function.update_eq_self_iff.mpr (by simp [midToRealFn, hgc])
            simp only [hc', Option.map_none, hp_self]
            rfl
      · simp only [hi1, ↓reduceIte]
        exact midToRealFn_pure_step hinv _
    | poll sid =>
      simp only [midStepParty, realFnStepParty, hi, ↓reduceIte]
      by_cases hi0 : i = 0
      · simp only [hi0, ↓reduceIte, PMF.pure_map, midToRealFn]
        refine ⟨(midToRealFn_pure_step hinv _).1, ?_⟩
        cases s.servers sid <;> rfl
      · simp only [hi0, ↓reduceIte, PMF.pure_map, midToRealFn]
        refine ⟨(midToRealFn_pure_step hinv _).1, ?_⟩
        cases s.clients sid <;> rfl

/-- `deliverSalt` outer-network projection from `midStepOuterNet true` to `realFnStepOuterNet`. -/
private theorem midStepOuterNet_deliverSalt_true_toRealFn (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (salt : List Bool)
    (s : MidState) (hinv : MidStructInv C s) :
    (∀ a s', (a, s') ∈ (midStepOuterNet true outLen κ C (.deliverSalt sid salt) s).support →
      MidStructInv C s') ∧
    (midStepOuterNet true outLen κ C (.deliverSalt sid salt) s).map
        (fun (a, s') => (a, midToRealFn C s')) =
      realFnStepOuterNet outLen κ C (.deliverSalt sid salt) (midToRealFn C s) := by
  have ⟨hS, hC, hDisj⟩ := hinv
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [midStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
    exact midToRealFn_pure_step hinv _
  · simp only [midStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
    cases hgc : s.clients sid with
    | none =>
      simp only [midToRealFn, hgc, Option.map_none]
      exact midToRealFn_pure_step hinv _
    | some cl =>
      cases hs : cl.salt with
      | some _ =>
        simp only [midToRealFn, hgc, Option.map_some, hs]
        exact midToRealFn_pure_step hinv _
      | none =>
        have hrw_none : cl.rw = none := by
          have hiff := (hC sid cl hgc).2.1
          cases hrw : cl.rw <;> simp [hs, hrw] at hiff ⊢
        obtain ⟨hst_fr, hbn_none⟩ := (hC sid cl hgc).2.2 hs
        have hinv_upd : ∀ rw ho keys b,
            (∀ q', (s.advRO.lookup q').isSome → ho q' = none) →
            MidStructInv C { s with
              honestRO := ho, honestROKeys := keys
              clients := Function.update s.clients sid
                (some { cl with salt := some salt, rw := some rw })
              pakeOrder :=
                if PAKESessionKey.mk 1 sid ∈ s.pakeOrder then s.pakeOrder
                else s.pakeOrder ++ [PAKESessionKey.mk 1 sid]
              bad := b } := fun rw ho keys b hD =>
          midStructInv_update_clients hinv h1 sid _ (by simp) (fun h => by cases h) ho keys hD _ b
        have hstate_eq : ∀ rw ho keys b ro',
            (∀ q', ((s.advRO.lookup q').or (ho q')) = ro' q') →
            midToRealFn C { s with
              honestRO := ho, honestROKeys := keys
              clients := Function.update s.clients sid
                (some { cl with salt := some salt, rw := some rw })
              pakeOrder :=
                if PAKESessionKey.mk 1 sid ∈ s.pakeOrder then s.pakeOrder
                else s.pakeOrder ++ [PAKESessionKey.mk 1 sid]
              bad := b } =
            ({ midToRealFn C s with
              clients := Function.update (midToRealFn C s).clients sid
                (some { uid := cl.uid, pw := cl.pw, salt := some salt, outcome := cl.outcome })
              ro := ro' }).addPake C 1 sid rw := fun rw ho keys b ro' hro' => by
          rw [midToRealFn_update_clients]
          have hp_none : (midToRealFn C s).pake (PAKESessionKey.mk 1 sid) = none := by
            simp [midToRealFn, hgc, hrw_none]
          dsimp only [RealFnState.addPake]
          simp only [h1, ↓reduceIte, hp_none, Option.map_some, hst_fr, hbn_none]
          congr 1
          funext q'
          exact hro' q'
        have hcl' : (midToRealFn C s).clients sid =
            some { uid := cl.uid, pw := cl.pw, salt := none, outcome := cl.outcome } := by
          simp [midToRealFn, hgc, hs]
        cases hlk : s.roLookup { uid := cl.uid, salt := salt, pw := cl.pw } with
        | some rw =>
          refine ⟨fun _ _ hm => ?_, ?_⟩
          · simp only [hs, hlk] at hm
            supp_cases hm
            exact hinv_upd rw s.honestRO s.honestROKeys s.bad hDisj
          · simp only [hs, hlk, hcl', RandomOracle.answer, PMF.pure_map]
            have hro_lk : (midToRealFn C s).ro { uid := cl.uid, salt := salt, pw := cl.pw } =
                some rw := hlk
            rw [hro_lk, PMF.pure_map,
              hstate_eq rw s.honestRO s.honestROKeys s.bad (midToRealFn C s).ro fun _ => rfl]
        | none =>
          refine ⟨fun _ _ hm => ?_, ?_⟩
          · simp only [hs, hlk, PMF.mem_support_map_iff] at hm
            rcases hm with ⟨rw, _, heq⟩
            cases heq
            exact hinv_upd rw _ _ _ (midStructInv_addHonestRO hDisj _ rw hlk)
          · simp only [hs, hlk, hcl', RandomOracle.answer, PMF.map_comp]
            have hro_lk : (midToRealFn C s).ro { uid := cl.uid, salt := salt, pw := cl.pw } =
                none := hlk
            rw [hro_lk, PMF.map_comp]
            congr 1
            funext rw
            exact congrArg (_, ·) (hstate_eq rw _ _ _ _ fun q' =>
              midToRealFn_roLookup_addHonestRO s _ rw hlk q')

private theorem midStepOuterNet_confirm_dispatch {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidStructInv C s) (outNone : Bool) (bn : Option PAKEKeyBundle)
    (mkMid : PAKEKeyBundle → MidState) (mkFn : PAKEKeyBundle → RealFnState)
    (hupd : ∀ b, MidStructInv C (mkMid b) ∧ midToRealFn C (mkMid b) = mkFn b) :
    let lhs : PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × MidState) :=
      if outNone then
        match bn with
        | some b => PMF.pure (.inr (.inl (.ack true)), mkMid b)
        | none => PMF.pure (.inr (.inl (.ack false)), s)
      else PMF.pure (.inr (.inl (.ack false)), s)
    (∀ a s', (a, s') ∈ lhs.support → MidStructInv C s') ∧
    lhs.map (fun (a, s') => (a, midToRealFn C s')) =
      if outNone then
        match bn with
        | some b => PMF.pure (.inr (.inl (.ack true)), mkFn b)
        | none => PMF.pure (.inr (.inl (.ack false)), midToRealFn C s)
      else PMF.pure (.inr (.inl (.ack false)), midToRealFn C s) := by
  cases outNone
  · exact midToRealFn_pure_step hinv _
  · cases bn with
    | none => exact midToRealFn_pure_step hinv _
    | some b =>
      simp only [↓reduceIte, PMF.pure_map]
      refine ⟨fun _ _ hm => ?_, ?_⟩
      · supp_cases hm
        exact (hupd b).1
      · rw [(hupd b).2]

/-- Confirmation-delivery outer-network projection from `midStepOuterNet true` to
`realFnStepOuterNet` (`deliverServerConfirm` and `deliverClientConfirm`). -/
private theorem midStepOuterNet_deliverConfirm_true_toRealFn (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (isClient : Bool) (sid : PAKESessionId) (tag : List Bool)
    (s : MidState) (hinv : MidStructInv C s) :
    let nq := cond isClient (PAKEtoAPAKENetQ.deliverServerConfirm sid tag)
              (PAKEtoAPAKENetQ.deliverClientConfirm sid tag)
    (∀ a s', (a, s') ∈ (midStepOuterNet true outLen κ C nq s).support → MidStructInv C s') ∧
    (midStepOuterNet true outLen κ C nq s).map (fun (a, s') => (a, midToRealFn C s')) =
      realFnStepOuterNet outLen κ C nq (midToRealFn C s) := by
  have ⟨_, hC, hDisj⟩ := hinv
  cases isClient with
  | true =>
    dsimp only [cond, midStepOuterNet, realFnStepOuterNet]
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h1, ↓reduceIte]
      exact midToRealFn_pure_step hinv _
    · simp only [h1, ↓reduceIte]
      cases hgc : s.clients sid with
      | none =>
        simp only [midToRealFn, hgc, Option.map_none]
        exact midToRealFn_pure_step hinv _
      | some cl =>
        cases hs : cl.salt with
        | none =>
          simp only [midToRealFn, hgc, Option.map_some, hs, Option.isSome_none, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
          exact midToRealFn_pure_step hinv _
        | some salt =>
          rcases Option.isSome_iff_exists.mp ((hC sid cl hgc).2.1.mp (by simp [hs])) with ⟨rw, hrw⟩
          have hc' : (midToRealFn C s).clients sid =
              some { uid := cl.uid, pw := cl.pw, salt := some salt, outcome := cl.outcome } := by
            simp [midToRealFn, hgc, hs]
          have hpk : ((midToRealFn C s).pake (PAKESessionKey.mk 1 sid)).bind PAKEPartyRecord.key =
              cl.pakeBundle := by
            simp [midToRealFn, hgc, hrw]
          simp only [hs, hc', hpk, Option.isSome_some, Bool.true_and, decide_eq_true_eq]
          refine midStepOuterNet_confirm_dispatch hinv cl.outcome.isNone cl.pakeBundle
            (fun b => { s with
              clients := Function.update s.clients sid
                (some { cl with
                  salt := some salt
                  outcome := some (if tag = b.kcS then .key b.key else .abort) })
              bad := s.bad || decide (decide (tag = b.kcS) ≠
                s.idealAcceptServerConfirm C sid cl salt b tag) })
            (fun b => { midToRealFn C s with
              clients := Function.update (midToRealFn C s).clients sid
                (some {
                  uid := cl.uid, pw := cl.pw, salt := some salt,
                  outcome := some (if tag = b.kcS then .key b.key else .abort) }) })
            fun b =>
              ⟨midStructInv_update_clients hinv h1 sid _ (by simp [hrw]) (fun h => by cases h)
                s.honestRO s.honestROKeys hDisj s.pakeOrder _, ?_⟩
          rw [midToRealFn_update_clients]
          have hp_self : Function.update (midToRealFn C s).pake (PAKESessionKey.mk 1 sid)
              (cl.rw.map fun rw =>
                { password := rw, status := cl.pakeStatus, key := cl.pakeBundle }) =
              (midToRealFn C s).pake :=
            Function.update_eq_self_iff.mpr (by simp [midToRealFn, hgc])
          rw [hp_self]
          rfl
  | false =>
    dsimp only [cond, midStepOuterNet, realFnStepOuterNet]
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
      exact midToRealFn_pure_step hinv _
    · simp only [h0, ↓reduceIte]
      cases hgs : s.servers sid with
      | none =>
        simp only [midToRealFn, hgs, Option.map_none]
        exact midToRealFn_pure_step hinv _
      | some sv =>
        have hs' : (midToRealFn C s).servers sid =
            some { uid := sv.uid, salt := sv.salt, outcome := sv.outcome } := by
          simp [midToRealFn, hgs]
        have hpk : ((midToRealFn C s).pake (PAKESessionKey.mk 0 sid)).bind PAKEPartyRecord.key =
            sv.pakeBundle := by
          simp [midToRealFn, hgs]
        simp only [hs', hpk, decide_eq_true_eq]
        refine midStepOuterNet_confirm_dispatch hinv sv.outcome.isNone sv.pakeBundle
          (fun b => { s with
            servers := Function.update s.servers sid
              (some { sv with outcome := some (if tag = b.kcC then .key b.key else .abort) })
            bad := s.bad || decide (decide (tag = b.kcC) ≠
              s.idealAcceptClientConfirm C sid sv b tag) })
          (fun b => { midToRealFn C s with
            servers := Function.update (midToRealFn C s).servers sid
              (some {
                uid := sv.uid, salt := sv.salt,
                outcome := some (if tag = b.kcC then .key b.key else .abort) }) })
          fun b =>
            ⟨midStructInv_update_servers hinv h0 sid _ s.pakeOrder _, ?_⟩
        rw [midToRealFn_update_servers]
        have hp_self : Function.update (midToRealFn C s).pake (PAKESessionKey.mk 0 sid)
            (some { password := sv.rw, status := sv.pakeStatus, key := sv.pakeBundle }) =
            (midToRealFn C s).pake :=
          Function.update_eq_self_iff.mpr (by simp [midToRealFn, hgs])
        rw [hp_self]
        rfl

/-- Outer-network projection from `midStepOuterNet true` to `realFnStepOuterNet`. -/
private theorem midStepOuterNet_true_toRealFn (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : PAKEtoAPAKENetQ) (s : MidState) (hinv : MidStructInv C s) :
    (∀ a s', (a, s') ∈ (midStepOuterNet true outLen κ C nq s).support → MidStructInv C s') ∧
    (midStepOuterNet true outLen κ C nq s).map (fun (a, s') => (a, midToRealFn C s')) =
      realFnStepOuterNet outLen κ C nq (midToRealFn C s) := by
  have ⟨_, hC, _⟩ := hinv
  cases nq with
  | readPwdFile uid =>
    simp only [midStepOuterNet, realFnStepOuterNet, midToRealFn]
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      (simp only [h0, ↓reduceIte, PMF.pure_map]
       refine ⟨(midToRealFn_pure_step hinv _).1, ?_⟩
       cases s.files uid <;> simp)
  | readServerSalt sid =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [midStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte]
      exact midToRealFn_pure_step hinv _
    · simp only [midStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte, PMF.pure_map, midToRealFn]
      refine ⟨(midToRealFn_pure_step hinv _).1, ?_⟩
      cases s.servers sid <;> rfl
  | deliverSalt sid salt =>
    exact midStepOuterNet_deliverSalt_true_toRealFn outLen κ C sid salt s hinv
  | readServerConfirm sid =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [midStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte]
      exact midToRealFn_pure_step hinv _
    · simp only [midStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte, PMF.pure_map, midToRealFn]
      refine ⟨(midToRealFn_pure_step hinv _).1, ?_⟩
      cases s.servers sid <;> rfl
  | readClientConfirm sid =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [midStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
      exact midToRealFn_pure_step hinv _
    · simp only [midStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
      cases hgc : s.clients sid with
      | none =>
        simp only [midToRealFn, hgc, Option.map_none]
        exact midToRealFn_pure_step hinv _
      | some cl =>
        by_cases hss : cl.salt.isSome
        · have hrw_some : cl.rw.isSome := (hC sid cl hgc).2.1.mp hss
          rcases Option.isSome_iff_exists.mp hrw_some with ⟨rw, hrw⟩
          simp only [midToRealFn, hgc, Option.map_some, hss, ↓reduceIte, PMF.pure_map]
          refine ⟨(midToRealFn_pure_step hinv _).1, ?_⟩
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp [h10, hrw]
        · have hssF : cl.salt.isSome = false := Bool.eq_false_iff.mpr hss
          simp only [midToRealFn, hgc, Option.map_some, hssF, Bool.false_eq_true, ↓reduceIte]
          exact midToRealFn_pure_step hinv _
  | deliverServerConfirm sid tagS =>
    exact midStepOuterNet_deliverConfirm_true_toRealFn outLen κ C true sid tagS s hinv
  | deliverClientConfirm sid tagC =>
    exact midStepOuterNet_deliverConfirm_true_toRealFn outLen κ C false sid tagC s hinv

private theorem midToRealFn_pake_zero (C : Finset (Fin 2)) (s : MidState) (sid : PAKESessionId) :
    (midToRealFn C s).pake (PAKESessionKey.mk 0 sid) =
      (s.servers sid).map fun sv =>
        { password := sv.rw, status := sv.pakeStatus, key := sv.pakeBundle } := rfl

private theorem midToRealFn_pake_one_cases {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidStructInv C s) (sid : PAKESessionId) :
    (s.clients sid = none ∧ (midToRealFn C s).pake (PAKESessionKey.mk 1 sid) = none) ∨
    (∃ cl, s.clients sid = some cl ∧ cl.salt = none ∧ cl.rw = none ∧
      (midToRealFn C s).pake (PAKESessionKey.mk 1 sid) = none) ∨
    (∃ cl salt rw₁, s.clients sid = some cl ∧ cl.salt = some salt ∧ cl.rw = some rw₁ ∧
      (midToRealFn C s).pake (PAKESessionKey.mk 1 sid) =
        some { password := rw₁, status := cl.pakeStatus, key := cl.pakeBundle }) := by
  cases hgc : s.clients sid with
  | none => exact Or.inl ⟨rfl, by simp [midToRealFn, hgc]⟩
  | some cl =>
    have hiff := (hinv.2.1 sid cl hgc).2.1
    cases hs : cl.salt with
    | none =>
      have hrw : cl.rw = none := by cases h : cl.rw <;> simp [hs, h] at hiff ⊢
      exact Or.inr (Or.inl ⟨cl, rfl, hs, hrw, by simp [midToRealFn, hgc, hrw]⟩)
    | some salt =>
      rcases Option.isSome_iff_exists.mp (hiff.mp (by simp [hs])) with ⟨rw₁, hrw⟩
      exact Or.inr (Or.inr ⟨cl, salt, rw₁, rfl, hs, hrw, by simp [midToRealFn, hgc, hrw]⟩)

/-- `fpake.testPwd` backdoor projection from `midStepSub true` to `realFnStepSub`. -/
private theorem midStepSub_testPwd_true_toRealFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (rwGuess : List Bool)
    (s : MidState) (hinv : MidStructInv C s) :
    (∀ a s', (a, s') ∈ (midStepSub true outLen keyLen kcLen κ C 0
        (.inr (.testPwd sid p rwGuess)) s).support → MidStructInv C s') ∧
    (midStepSub true outLen keyLen kcLen κ C 0 (.inr (.testPwd sid p rwGuess)) s).map
        (fun (a, s') => (a, midToRealFn C s')) =
      realFnStepSub outLen keyLen kcLen κ C 0 (.inr (.testPwd sid p rwGuess))
        (midToRealFn C s) := by
  have ⟨hS, hC, hDisj⟩ := hinv
  simp only [midStepSub, realFnStepSub]
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte, midToRealFn_pake_zero]
    cases hgs : s.servers sid with
    | none => exact midToRealFn_pure_step hinv _
    | some sv =>
      simp only [Option.map_some]
      by_cases hfr : (sv.pakeStatus == .fresh && sv.pakeBundle.isNone) = true
      · simp only [hfr, ↓reduceIte, PMF.pure_map]
        refine ⟨fun _ _ hm => ?_, ?_⟩
        · supp_cases hm
          exact midStructInv_update_servers hinv (hS sid sv hgs) sid _ s.pakeOrder _
        · have hbeq : decide (rwGuess = sv.rw) = (rwGuess == sv.rw) := by
            by_cases h : rwGuess = sv.rw <;> simp [h]
          rw [midToRealFn_update_servers_pake hgs, hbeq]
      · have hfrF : (sv.pakeStatus == .fresh && sv.pakeBundle.isNone) = false :=
          Bool.eq_false_iff.mpr hfr
        simp only [hfrF, Bool.false_eq_true, ↓reduceIte]
        exact midToRealFn_pure_step hinv _
  · have hp1 : p = 1 := by omega
    subst hp1
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rcases midToRealFn_pake_one_cases hinv sid with
      ⟨hgc, hp⟩ | ⟨cl, hgc, hs, hrw, hp⟩ | ⟨cl, salt, rw₁, hgc, hs, hrw, hp⟩
    · simp only [hgc, hp]
      exact midToRealFn_pure_step hinv _
    · simp only [hgc, hs, hrw, hp]
      exact midToRealFn_pure_step hinv _
    · simp only [hgc, hs, hrw, hp]
      by_cases hfr : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = true
      · simp only [hfr, ↓reduceIte, PMF.pure_map]
        refine ⟨fun _ _ hm => ?_, ?_⟩
        · supp_cases hm
          exact midStructInv_update_clients hinv (hC _ cl hgc).1 sid _ (by simp)
            (fun h => by cases h) s.honestRO s.honestROKeys hDisj s.pakeOrder _
        · have hbeq : decide (rwGuess = rw₁) = (rwGuess == rw₁) := by
            by_cases h : rwGuess = rw₁ <;> simp [h]
          rw [midToRealFn_update_clients_pake hgc hs, hbeq]
      · have hfrF : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = false :=
          Bool.eq_false_iff.mpr hfr
        simp only [hfrF, Bool.false_eq_true, ↓reduceIte]
        exact midToRealFn_pure_step hinv _

private theorem midStepSub_newKey_branch_toRealFn (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) (st : PAKEStatus)
    (s : MidState) (mkMid : PAKEKeyBundle → MidState) (fixed : Option PAKEKeyBundle)
    (hupd : ∀ b, MidStructInv C (mkMid b) ∧
      midToRealFn C (mkMid b) =
        { midToRealFn C s with
          pake := Function.update (midToRealFn C s).pake (PAKESessionKey.mk p sid)
            (some (PAKEPartyRecord.mk pw st (some b))) }) :
    (∀ (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState),
      (a, s') ∈ (match (generalizing := false) fixed with
        | some b =>
          PMF.pure ((.inr (.inr ⟨0, .inr (.keyDelivered
              (some { status := st, completed := true }))⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), mkMid b)
        | none =>
          (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
            ((.inr (.inr ⟨0, .inr (.keyDelivered
              (some { status := st, completed := true }))⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), mkMid b)).support →
      MidStructInv C s') ∧
    ((match (generalizing := false) fixed with
      | some b =>
        PMF.pure ((.inr (.inr ⟨0, .inr (.keyDelivered
            (some { status := st, completed := true }))⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), mkMid b)
      | none =>
        (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
          ((.inr (.inr ⟨0, .inr (.keyDelivered
            (some { status := st, completed := true }))⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), mkMid b)) :
        PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × MidState)).map
        (fun x => (x.1, midToRealFn C x.2)) =
      match (generalizing := false) fixed with
      | some b =>
        PMF.pure ((.inr (.inr ⟨0, .inr (.keyDelivered
            (some (PAKEPartyRecord.mk pw st (some b)).toView))⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
          { midToRealFn C s with
            pake := Function.update (midToRealFn C s).pake (PAKESessionKey.mk p sid)
              (some (PAKEPartyRecord.mk pw st (some b))) })
      | none =>
        (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
          ((.inr (.inr ⟨0, .inr (.keyDelivered
              (some (PAKEPartyRecord.mk pw st (some b)).toView))⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
            { midToRealFn C s with
              pake := Function.update (midToRealFn C s).pake (PAKESessionKey.mk p sid)
                (some (PAKEPartyRecord.mk pw st (some b))) }) := by
  cases fixed with
  | some b =>
    simp only [PMF.pure_map, PAKEPartyRecord.toView, Option.isSome_some]
    refine ⟨fun _ _ hm => ?_, ?_⟩
    · supp_cases hm
      exact (hupd b).1
    · rw [(hupd b).2]
  | none =>
    simp only [PMF.map_comp, PAKEPartyRecord.toView, Option.isSome_some]
    refine ⟨fun _ _ hm => ?_, ?_⟩
    · rw [PMF.mem_support_map_iff] at hm
      rcases hm with ⟨b, _, heq⟩
      cases heq
      exact (hupd b).1
    · congr 1
      funext b
      dsimp only [Function.comp_apply]
      rw [(hupd b).2]

private theorem midStepSub_newKey_status_toRealFn (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) (st : PAKEStatus)
    (chosen? : Option PAKEKeyBundle) (s : MidState) (mkMid : PAKEKeyBundle → MidState)
    (hupd : ∀ b, MidStructInv C (mkMid b) ∧
      midToRealFn C (mkMid b) =
        { midToRealFn C s with
          pake := Function.update (midToRealFn C s).pake (PAKESessionKey.mk p sid)
            (some (PAKEPartyRecord.mk pw st (some b))) })
    (fpk : Option PAKEKeyBundle) (hfpk : fpk = (midToRealFn C s).freshPartnerKey C p sid pw) :
    let fixed := match st with
      | .compromised => chosen?
      | .interrupted => none
      | .fresh => fpk
    let fixedR := match st with
      | .compromised => chosen?
      | .interrupted => none
      | .fresh => (midToRealFn C s).freshPartnerKey C p sid pw
    (∀ (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState),
      (a, s') ∈ (match (generalizing := false) fixed with
        | some b => PMF.pure ((.inr (.inr ⟨0, .inr (.keyDelivered
            (some { status := st, completed := true }))⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), mkMid b)
        | none => (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
            ((.inr (.inr ⟨0, .inr (.keyDelivered
              (some { status := st, completed := true }))⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), mkMid b)).support →
      MidStructInv C s') ∧
    ((match (generalizing := false) fixed with
      | some b => PMF.pure ((.inr (.inr ⟨0, .inr (.keyDelivered
          (some { status := st, completed := true }))⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), mkMid b)
      | none => (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
          ((.inr (.inr ⟨0, .inr (.keyDelivered
            (some { status := st, completed := true }))⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), mkMid b)) :
        PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × MidState)).map
        (fun x => (x.1, midToRealFn C x.2)) =
      match (generalizing := false) fixedR with
      | some b => PMF.pure ((.inr (.inr ⟨0, .inr (.keyDelivered
          (some (PAKEPartyRecord.mk pw st (some b)).toView))⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
          { midToRealFn C s with
            pake := Function.update (midToRealFn C s).pake
              (PAKESessionKey.mk p sid) (some (PAKEPartyRecord.mk pw st (some b))) })
      | none => (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
          ((.inr (.inr ⟨0, .inr (.keyDelivered
            (some (PAKEPartyRecord.mk pw st (some b)).toView))⟩) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
            { midToRealFn C s with
              pake := Function.update (midToRealFn C s).pake
                (PAKESessionKey.mk p sid) (some (PAKEPartyRecord.mk pw st (some b))) }) := by
  subst hfpk
  exact midStepSub_newKey_branch_toRealFn keyLen kcLen κ C p sid pw st s mkMid _ hupd

private theorem midToRealFn_freshPartnerKey_zero (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) (rw : List Bool) :
    (if (1 : Fin 2) ∈ C then none
     else match s.clients sid with
       | some cl =>
         if decide (cl.pakeStatus = .fresh ∧ cl.rw = some rw) then cl.pakeBundle else none
       | none => none) =
      (midToRealFn C s).freshPartnerKey C 0 sid rw := by
  dsimp only [RealFnState.freshPartnerKey, midToRealFn]
  rw [show partner (0 : Fin 2) = 1 by decide]
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h1]
  · simp only [h1, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    cases s.clients sid with
    | none => rfl
    | some cl =>
      cases hrw : cl.rw with
      | none => simp [hrw]
      | some rw₁ =>
        simp only [hrw, Option.bind_some, Option.map_some, Option.some.injEq,
          decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]

private theorem midToRealFn_freshPartnerKey_one (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) (rw : List Bool) :
    (if (0 : Fin 2) ∈ C then none
     else match s.servers sid with
       | some sv =>
         if decide (sv.pakeStatus = .fresh ∧ sv.rw = rw) then sv.pakeBundle else none
       | none => none) =
      (midToRealFn C s).freshPartnerKey C 1 sid rw := by
  dsimp only [RealFnState.freshPartnerKey, midToRealFn]
  rw [show partner (1 : Fin 2) = 0 by decide]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    cases s.servers sid with
    | none => rfl
    | some sv =>
      simp only [Option.map_some, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]

/-- Server-side (`p = 0`) `fpake.newKey` projection from `midStepSub true` to `realFnStepSub`. -/
private theorem midStepSub_newKey_server_true_toRealFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (chosen? : Option PAKEKeyBundle)
    (s : MidState) (hinv : MidStructInv C s) :
    (∀ a s', (a, s') ∈ (midStepSub true outLen keyLen kcLen κ C 0
        (.inr (.newKey sid 0 chosen?)) s).support → MidStructInv C s') ∧
    (midStepSub true outLen keyLen kcLen κ C 0 (.inr (.newKey sid 0 chosen?)) s).map
        (fun (a, s') => (a, midToRealFn C s')) =
      realFnStepSub outLen keyLen kcLen κ C 0 (.inr (.newKey sid 0 chosen?))
        (midToRealFn C s) := by
  have ⟨hS, _, _⟩ := hinv
  simp only [midStepSub, realFnStepSub, ↓reduceIte, midToRealFn_pake_zero]
  cases hgs : s.servers sid with
  | none => exact midToRealFn_pure_step hinv _
  | some sv =>
    simp only [Option.map_some]
    by_cases hsome : sv.pakeBundle.isSome
    · simp only [hsome, ↓reduceIte, PAKEPartyRecord.toView]
      exact midToRealFn_pure_step hinv _
    · simp only [Bool.eq_false_iff.mpr hsome, Bool.false_eq_true, ↓reduceIte]
      have hfpk := midToRealFn_freshPartnerKey_zero C s sid sv.rw
      have hst := midStepSub_newKey_status_toRealFn keyLen kcLen κ C 0 sid sv.rw sv.pakeStatus
        chosen? s
        (fun b => { s with
          servers := Function.update s.servers sid (some { sv with pakeBundle := some b }) })
        (fun b => ⟨midStructInv_update_servers hinv (hS sid sv hgs) sid _ s.pakeOrder s.bad,
          midToRealFn_update_servers_pake hgs sv.pakeStatus (some b) s.bad⟩)
        _ hfpk
      cases hst0 : sv.pakeStatus with
      | compromised => cases chosen? <;> simpa only [hst0] using hst
      | interrupted => simpa only [hst0] using hst
      | fresh =>
        simp only [hst0] at hst
        rw [hfpk] at hst ⊢
        cases hfk : (midToRealFn C s).freshPartnerKey C 0 sid sv.rw <;> simpa only [hfk] using hst

/-- Client-side (`p = 1`) `fpake.newKey` projection from `midStepSub true` to `realFnStepSub`. -/
private theorem midStepSub_newKey_client_true_toRealFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (chosen? : Option PAKEKeyBundle)
    (s : MidState) (hinv : MidStructInv C s) :
    (∀ a s', (a, s') ∈ (midStepSub true outLen keyLen kcLen κ C 0
        (.inr (.newKey sid 1 chosen?)) s).support → MidStructInv C s') ∧
    (midStepSub true outLen keyLen kcLen κ C 0 (.inr (.newKey sid 1 chosen?)) s).map
        (fun (a, s') => (a, midToRealFn C s')) =
      realFnStepSub outLen keyLen kcLen κ C 0 (.inr (.newKey sid 1 chosen?))
        (midToRealFn C s) := by
  have ⟨_, hC, hDisj⟩ := hinv
  simp only [midStepSub, realFnStepSub, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  rcases midToRealFn_pake_one_cases hinv sid with
    ⟨hgc, hp⟩ | ⟨cl, hgc, hs, hrw, hp⟩ | ⟨cl, salt, rw₁, hgc, hs, hrw, hp⟩
  · simp only [hgc, hp]
    exact midToRealFn_pure_step hinv _
  · simp only [hgc, hs, hrw, hp]
    exact midToRealFn_pure_step hinv _
  · simp only [hgc, hs, hrw, hp]
    by_cases hsome : cl.pakeBundle.isSome
    · simp only [hsome, ↓reduceIte, PAKEPartyRecord.toView]
      exact midToRealFn_pure_step hinv _
    · simp only [Bool.eq_false_iff.mpr hsome, Bool.false_eq_true, ↓reduceIte]
      have hfpk := midToRealFn_freshPartnerKey_one C s sid rw₁
      have hst := midStepSub_newKey_status_toRealFn keyLen kcLen κ C 1 sid rw₁ cl.pakeStatus
        chosen? s
        (fun b => { s with
          clients := Function.update s.clients sid
            (some { cl with salt := some salt, rw := some rw₁, pakeBundle := some b }) })
        (fun b =>
          ⟨midStructInv_update_clients hinv (hC _ cl hgc).1 sid _ (by simp)
              (fun h => by cases h) s.honestRO s.honestROKeys hDisj s.pakeOrder s.bad,
            midToRealFn_update_clients_pake hgc hs cl.pakeStatus (some b) s.bad⟩)
        _ hfpk
      cases hst1 : cl.pakeStatus with
      | compromised => cases chosen? <;> simpa only [hst1] using hst
      | interrupted => simpa only [hst1] using hst
      | fresh =>
        simp only [hst1] at hst
        rw [hfpk] at hst ⊢
        cases hfk : (midToRealFn C s).freshPartnerKey C 1 sid rw₁ <;> simpa only [hfk] using hst

private theorem midToRealFn_pake_toView {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidStructInv C s) (p : Fin 2) (sid : PAKESessionId) :
    (if p = 0 then
        (s.servers sid).map fun sv =>
          ({ status := sv.pakeStatus, completed := sv.pakeBundle.isSome } : PAKEPartyView)
      else
        (s.clients sid).bind fun cl =>
          if cl.salt.isSome then
            some ({ status := cl.pakeStatus, completed := cl.pakeBundle.isSome } : PAKEPartyView)
          else none) =
      ((midToRealFn C s).pake { party := p, sid := sid }).map PAKEPartyRecord.toView := by
  have ⟨_, hC, _⟩ := hinv
  dsimp only [midToRealFn]
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte]
    cases s.servers sid <;> rfl
  · simp only [hp, ↓reduceIte]
    cases hgc : s.clients sid with
    | none => rfl
    | some cl =>
      have hiff := (hC sid cl hgc).2.1
      cases hs : cl.salt <;> cases hrw : cl.rw <;> simp [hs, hrw] at hiff ⊢

/-- Subroutine-port projection from `midStepSub true` to `realFnStepSub`. -/
private theorem midStepSub_true_toRealFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 2) (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (s : MidState) (hinv : MidStructInv C s) :
    (∀ a s', (a, s') ∈ (midStepSub true outLen keyLen kcLen κ C j sq s).support →
      MidStructInv C s') ∧
    (midStepSub true outLen keyLen kcLen κ C j sq s).map (fun (a, s') => (a, midToRealFn C s')) =
      realFnStepSub outLen keyLen kcLen κ C j sq (midToRealFn C s) := by
  fin_cases j
  · rcases sq with ⟨i, px⟩ | bq
    · simp only [midStepSub, realFnStepSub]
      exact midToRealFn_pure_step hinv _
    · cases bq with
      | listSessions =>
        simp only [midStepSub, realFnStepSub, PMF.pure_map]
        refine ⟨(midToRealFn_pure_step hinv _).1, ?_⟩
        have hfm : ∀ k : PAKESessionKey,
            (if k.party = 0 then
              (s.servers k.sid).map fun sv =>
                (k, ({ status := sv.pakeStatus, completed := sv.pakeBundle.isSome } :
                  PAKEPartyView))
             else
              (s.clients k.sid).bind fun cl =>
                if cl.salt.isSome then
                  some (k, ({ status := cl.pakeStatus, completed := cl.pakeBundle.isSome } :
                    PAKEPartyView))
                else none) =
            ((midToRealFn C s).pake k).map fun r => (k, r.toView) := by
          intro k
          have hv := congrArg (Option.map fun v => (k, v))
            (midToRealFn_pake_toView hinv k.party k.sid)
          simp only [Option.map_map] at hv
          refine Eq.trans ?_ hv
          by_cases hp : k.party = 0
          · simp only [hp, ↓reduceIte]
            cases s.servers k.sid <;> rfl
          · simp only [hp, ↓reduceIte]
            cases s.clients k.sid with
            | none => rfl
            | some cl => cases hs : cl.salt <;> simp [hs]
        simp only [midToRealFn, hfm]
      | readSession sid p =>
        simp only [midStepSub, realFnStepSub, PMF.pure_map]
        refine ⟨(midToRealFn_pure_step hinv _).1, ?_⟩
        have hv := midToRealFn_pake_toView hinv p sid
        simp only [midToRealFn] at hv ⊢
        rw [hv]
      | testPwd sid p rwGuess =>
        exact midStepSub_testPwd_true_toRealFn outLen keyLen kcLen κ C sid p rwGuess s hinv
      | newKey sid p chosen? =>
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
        · exact midStepSub_newKey_server_true_toRealFn outLen keyLen kcLen κ C sid chosen? s hinv
        · exact midStepSub_newKey_client_true_toRealFn outLen keyLen kcLen κ C sid chosen? s hinv
  · have hro_wrap : ∀ (hq : PAKEtoAPAKEHashQuery)
        (mk : List Bool → RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
        (∀ a s', (a, s') ∈ ((midEvalAdvRO true outLen κ C hq s).map
            fun (v, s') => (mk v, s')).support → MidStructInv C s') ∧
        ((midEvalAdvRO true outLen κ C hq s).map fun (v, s') => (mk v, s')).map
            (fun (a, s') => (a, midToRealFn C s')) =
          (RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) hq
              (midToRealFn C s).ro).map fun (v, ro') =>
            (mk v, { midToRealFn C s with ro := ro' }) := by
      intro hq mk
      have hro := midEvalAdvRO_true_toRealFn outLen κ C hq s hinv
      refine ⟨fun _ _ hm => ?_, ?_⟩
      · rw [PMF.mem_support_map_iff] at hm
        rcases hm with ⟨⟨v, s'⟩, hm, heq⟩
        cases heq
        exact hro.1 _ _ hm
      · have hmap := congrArg (PMF.map fun (v, r) => (mk v, r)) hro.2
        rw [PMF.map_comp, PMF.map_comp] at hmap
        simpa only [PMF.map_comp, Function.comp_def] using hmap
    rcases sq with ⟨i, hq⟩ | hq
    · by_cases hi : i ∈ C
      · simpa only [midStepSub, realFnStepSub, hi, ↓reduceIte] using
          hro_wrap hq (fun v => .inr (.inr ⟨1, .inl (some v)⟩))
      · simp only [midStepSub, realFnStepSub, hi, ↓reduceIte]
        exact midToRealFn_pure_step hinv _
    · simpa only [midStepSub, realFnStepSub] using hro_wrap hq (fun v => .inr (.inr ⟨1, .inr v⟩))

/-- Exact `0`-error projection from `G₀` (`midStep true`) to `realFnStep`. -/
private theorem eval_g0_eq_realFn (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith (midStep true saltLen outLen keyLen kcLen κ C)
      (Z κ z) midInit).map Prod.fst =
    (ProbOracleComp.runWith (realFnStep saltLen outLen keyLen kcLen κ C)
      (Z κ z) realFnInit).map Prod.fst := by
  have hstep : ∀ q s, MidStructInv C s →
      (∀ a s', (a, s') ∈ (midStep true saltLen outLen keyLen kcLen κ C q s).support →
        MidStructInv C s') ∧
      (midStep true saltLen outLen keyLen kcLen κ C q s).map
          (fun (a, s') => (a, midToRealFn C s')) =
        realFnStep saltLen outLen keyLen kcLen κ C q (midToRealFn C s) := by
    intro q s hinv
    rcases q with ⟨i, x⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
    · exact midStepParty_true_toRealFn saltLen outLen κ C i x s hinv
    · simp only [midStep, realFnStep, PMF.pure_map]
      exact ⟨fun _ _ hm => by
        supp_cases hm
        exact hinv, trivial⟩
    · exact midStepOuterNet_true_toRealFn outLen κ C nq s hinv
    · exact midStepSub_true_toRealFn outLen keyLen kcLen κ C j sq s hinv
  have hinit : midToRealFn C midInit = realFnInit := by
    dsimp only [midToRealFn, midInit, realFnInit]
    congr 1
    funext k
    by_cases hk : k.party = 0 <;> simp [hk]
  rw [← hinit]
  exact ProbOracleComp.runWith_map_fst_of_invariant
    (midStep true saltLen outLen keyLen kcLen κ C)
    (realFnStep saltLen outLen keyLen kcLen κ C)
    (midToRealFn C) (MidStructInv C)
    (fun q s h => (hstep q s h).1)
    (fun q s h => (hstep q s h).2)
    (Z κ z) midInit (midStructInv_init C)

/-- Exact `0`-error equality between `realLocalStep false` and `G₀` (`midStep true`). -/
theorem eval_realLocal_eq_g0 (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith (realLocalStep false saltLen outLen keyLen kcLen κ C)
      (Z κ z) (realLocalInit κ C)).map Prod.fst =
    (ProbOracleComp.runWith (midStep true saltLen outLen keyLen kcLen κ C)
      (Z κ z) midInit).map Prod.fst :=
  (eval_realLocal_eq_realFn saltLen outLen keyLen kcLen C Z κ z).trans
    (eval_g0_eq_realFn saltLen outLen keyLen kcLen C Z κ z).symm

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
