/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalRealFn
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation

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
@[expose] noncomputable def midStepOuterNet (isReal : Bool) (outLen keyLen : ℕ → ℕ)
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
              let dec : APAKEOutput (List Bool) :=
                if acc = true ∧ b₁.key.length = keyLen κ then .key b₁.key else .abort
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
            let dec : APAKEOutput (List Bool) :=
              if acc = true ∧ b₀.key.length = keyLen κ then .key b₀.key else .abort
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
  | .inr (.inr (.outer nq)) => midStepOuterNet isReal outLen keyLen κ C nq s
  | .inr (.inr (.sub j sq)) => midStepSub isReal outLen keyLen kcLen κ C j sq s

/-! ### 2. Structural invariants and small helpers -/

/-- Structural invariant preserved by `midStep`, needed for `eval_realLocal_eq_g0`. -/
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
theorem midInv_init (C : Finset (Fin 2)) : MidInv C midInit :=
  ⟨midStructInv_init C, by simp [midInit], by simp [midInit], List.nodup_nil, List.nodup_nil,
    fun _ => ⟨List.nodup_nil, by simp [midInit], by simp [midInit], by simp [midInit]⟩⟩

/-! ### 3. Link 1: `G₀` (`midStep true`) equals `realFnStep` (`0` error) -/

/-- Single-step `MidStructInv` preservation and projection along `midToRealFn C`. -/
private def MidSim {α : Type} (C : Finset (Fin 2)) (m : PMF (α × MidState))
    (m' : PMF (α × RealFnState)) : Prop :=
  (∀ a s', (a, s') ∈ m.support → MidStructInv C s') ∧
  m.map (fun (a, s') => (a, midToRealFn C s')) = m'

private theorem MidSim.pure {α : Type} {C : Finset (Fin 2)} {a b : α}
    {s : MidState} {s' : RealFnState}
    (ha : a = b) (hinv : MidStructInv C s) (hproj : midToRealFn C s = s') :
    MidSim C (PMF.pure (a, s)) (PMF.pure (b, s')) :=
  ⟨fun _ _ hm => (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp hm)).2 ▸ hinv,
    (PMF.pure_map ..).trans (congrArg PMF.pure (Prod.ext ha hproj))⟩

private theorem MidSim.map_dist {α β : Type} {C : Finset (Fin 2)} {d : PMF β}
    {f : β → α × MidState} {g : β → α × RealFnState}
    (hinv : ∀ x, MidStructInv C (f x).2)
    (hproj : ∀ x, ((f x).1, midToRealFn C (f x).2) = g x) :
    MidSim C (d.map f) (d.map g) :=
  ⟨fun _ _ hm =>
      let ⟨x, _, hx⟩ := (PMF.mem_support_map_iff ..).mp hm
      (congrArg (fun p => MidStructInv C p.2) hx).mp (hinv x),
    (PMF.map_comp ..).trans (congrArg (d.map ·) (funext hproj))⟩

@[local simp] private theorem midToRealFn_files (C : Finset (Fin 2)) (s : MidState)
    (u : APAKEUserId) :
    (midToRealFn C s).files u = (s.files u).map fun (_, sf) =>
      { salt := sf.salt, rw := sf.rw, compromised := decide ((0 : Fin 2) ∈ C) } := rfl

@[local simp] private theorem midToRealFn_servers (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) :
    (midToRealFn C s).servers sid = (s.servers sid).map fun sv =>
      { uid := sv.uid, salt := sv.salt, outcome := sv.outcome } := rfl

@[local simp] private theorem midToRealFn_clients (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) :
    (midToRealFn C s).clients sid = (s.clients sid).map fun cl =>
      { uid := cl.uid, pw := cl.pw, salt := cl.salt, outcome := cl.outcome } := rfl

@[local simp] private theorem midToRealFn_pake_zero (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) :
    (midToRealFn C s).pake (PAKESessionKey.mk 0 sid) =
      (s.servers sid).map fun sv =>
        { password := sv.rw, status := sv.pakeStatus, key := sv.pakeBundle } := rfl

@[local simp] private theorem midToRealFn_pake_one (C : Finset (Fin 2)) (s : MidState)
    (sid : PAKESessionId) :
    (midToRealFn C s).pake (PAKESessionKey.mk 1 sid) =
      (s.clients sid).bind fun cl =>
        cl.rw.map fun rw =>
          { password := rw, status := cl.pakeStatus, key := cl.pakeBundle } := rfl

@[local simp] private theorem midToRealFn_ro (C : Finset (Fin 2)) (s : MidState)
    (q : PAKEtoAPAKEHashQuery) :
    (midToRealFn C s).ro q = s.roLookup q := rfl

private theorem MidSim.honestRO_answer {α : Type} (outLen : ℕ → ℕ) (κ : ℕ)
    {C : Finset (Fin 2)} {s : MidState}
    (hDisj : ∀ q, (s.advRO.lookup q).isSome → s.honestRO q = none)
    (hq : PAKEtoAPAKEHashQuery) (r : α)
    (mkMid : List Bool → (PAKEtoAPAKEHashQuery → Option (List Bool)) →
      List PAKEtoAPAKEHashQuery → Bool → MidState)
    (mkFn : List Bool → (PAKEtoAPAKEHashQuery → Option (List Bool)) → RealFnState)
    (bSome : Bool) (bNone : List Bool → Bool)
    (hinv_mk : ∀ rw ho keys b, (∀ q', (s.advRO.lookup q').isSome → ho q' = none) →
      MidStructInv C (mkMid rw ho keys b))
    (hproj_mk : ∀ rw ho keys b ro', (∀ q', (s.advRO.lookup q').or (ho q') = ro' q') →
      midToRealFn C (mkMid rw ho keys b) = mkFn rw ro') :
    MidSim C
      (match s.roLookup hq with
       | some rw => PMF.pure (r, mkMid rw s.honestRO s.honestROKeys bSome)
       | none => (BitString.uniformList (outLen κ)).map fun rw =>
           (r, mkMid rw (Function.update s.honestRO hq (some rw)) (hq :: s.honestROKeys)
             (bNone rw)))
      ((RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) hq (midToRealFn C s).ro).map
        fun (rw, ro') => (r, mkFn rw ro')) := by
  simp only [RandomOracle.answer, midToRealFn_ro]
  cases hlk : s.roLookup hq with
  | some rw =>
    rw [PMF.pure_map]
    exact MidSim.pure rfl (hinv_mk rw _ _ _ hDisj) (hproj_mk rw _ _ _ _ fun _ => rfl)
  | none =>
    have ha : s.advRO.lookup hq = none := by
      cases h : s.advRO.lookup hq <;> simp [MidState.roLookup, h] at hlk ⊢
    rw [PMF.map_comp]
    refine MidSim.map_dist (fun rw => hinv_mk rw _ _ _ fun q' hq' => ?_)
      fun rw => congrArg (r, ·) (hproj_mk rw _ _ _ _ fun q' => ?_)
    · by_cases hqk : q' = hq
      · simp [hqk, ha] at hq'
      · rw [Function.update_of_ne hqk]
        exact hDisj q' hq'
    · by_cases hqk : q' = hq
      · simp [hqk, ha]
      · simp [Function.update_of_ne hqk, MidState.roLookup]

private theorem midStructInv_update_servers {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidStructInv C s) (h0 : (0 : Fin 2) ∉ C) (sid : PAKESessionId) (sv : MidServerRec)
    (ord : List PAKESessionKey) (b : Bool) :
    MidStructInv C { s with
      servers := Function.update s.servers sid (some sv), pakeOrder := ord, bad := b } := by
  refine ⟨fun sid' sv' hsv' => ?_, hinv.2.1, hinv.2.2⟩
  by_cases hsid : sid' = sid
  · exact h0
  · simp only [Function.update_of_ne hsid] at hsv'
    exact hinv.1 sid' sv' hsv'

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
  refine ⟨hinv.1, fun sid' cl' hcl' => ?_, hD⟩
  by_cases hsid : sid' = sid
  · subst hsid
    simp only [Function.update_self, Option.some.injEq] at hcl'
    exact hcl' ▸ ⟨h1, hiff, hnone⟩
  · simp only [Function.update_of_ne hsid] at hcl'
    exact hinv.2.1 sid' cl' hcl'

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
    · simp [hp', show PAKESessionKey.mk p' sid' ≠ PAKESessionKey.mk 0 sid from by simp [hp']]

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
  rw [midToRealFn_update_servers, Function.update_eq_self_iff.mpr (by simp [hgs])]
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
  rw [midToRealFn_update_clients, Function.update_eq_self_iff.mpr (by simp [hgc, hs]),
    Option.map_some]
  rfl

/-- `midEvalAdvRO true` preserves `MidStructInv C` and projects to `RandomOracle.answer`. -/
private theorem midEvalAdvRO_true_toRealFn (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (s : MidState) (hinv : MidStructInv C s) :
    MidSim C (midEvalAdvRO true outLen κ C hq s)
      ((RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) hq (midToRealFn C s).ro).map
        fun (v, ro') => (v, { midToRealFn C s with ro := ro' })) := by
  have hcons (v : List Bool) (ho : PAKEtoAPAKEHashQuery → Option (List Bool)) keys b
      (hho_eq : ho hq = none) (hho_ne : ∀ q ≠ hq, ho q = s.honestRO q) :
      MidStructInv C { s with
        advRO := (hq, v) :: s.advRO, honestRO := ho, honestROKeys := keys, bad := b } ∧
      midToRealFn C { s with
        advRO := (hq, v) :: s.advRO, honestRO := ho, honestROKeys := keys, bad := b } =
      { midToRealFn C s with ro := Function.update (midToRealFn C s).ro hq (some v) } := by
    refine ⟨⟨hinv.1, hinv.2.1, fun q hq' => ?_⟩, ?_⟩
    · by_cases hqk : q = hq
      · exact hqk ▸ hho_eq
      · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] at hq'
        exact (hho_ne q hqk).trans (hinv.2.2 q hq')
    · dsimp only [midToRealFn, MidState.roLookup]
      refine congrArg (fun ro => { midToRealFn C s with ro := ro }) (_root_.funext fun q => ?_)
      by_cases hqk : q = hq
      · simp [hqk]
      · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk,
          Function.update_of_ne hqk, hho_ne q hqk]
  simp only [midEvalAdvRO, RandomOracle.answer, midToRealFn_ro, MidState.roLookup,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases ha : s.advRO.lookup hq with
  | some v =>
    rw [Option.some_or, PMF.pure_map]
    exact MidSim.pure rfl hinv rfl
  | none =>
    simp only [Option.none_or]
    cases hh : s.honestRO hq with
    | some v =>
      rw [PMF.pure_map]
      have ⟨h1, h2⟩ := hcons v (Function.update s.honestRO hq none)
        (s.honestROKeys.filter (· != hq)) s.bad
        (Function.update_self ..) (fun _ hne => Function.update_of_ne hne ..)
      rw [(Function.update_eq_self_iff (f := (midToRealFn C s).ro)).mpr
        (by simp [MidState.roLookup, ha, hh])] at h2
      exact MidSim.pure rfl h1 h2
    | none =>
      rw [PMF.map_comp]
      exact MidSim.map_dist
        (fun v => (hcons v s.honestRO s.honestROKeys _ hh (fun _ _ => rfl)).1)
        (fun v => congrArg (v, ·) (hcons v s.honestRO s.honestROKeys _ hh (fun _ _ => rfl)).2)

/-- Party-port projection from `midStepParty true` to `realFnStepParty`. -/
private theorem midStepParty_true_toRealFn (saltLen outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : APAKEInput) (s : MidState) (hinv : MidStructInv C s) :
    MidSim C (midStepParty true saltLen outLen κ C i x s)
      (realFnStepParty saltLen outLen κ C i x (midToRealFn C s)) := by
  by_cases hi : i ∈ C <;> simp only [midStepParty, realFnStepParty, hi, ↓reduceIte]
  · exact MidSim.pure rfl hinv rfl
  cases x with
  | storePwdFile uid pw =>
    cases hgf : s.files uid <;>
      simp only [midToRealFn_files, hgf, Option.map_none, Option.map_some]
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hstep (salt : List Bool) :=
        MidSim.honestRO_answer outLen κ hinv.2.2 { uid := uid, salt := salt, pw := pw }
          (none : Option (APAKEOutput (List Bool)))
          (fun rw ho keys b => { s with
            files := Function.update s.files uid (some (pw, { salt := salt, rw := rw }))
            honestRO := ho, honestROKeys := keys, bad := b })
          (fun rw ro' => { midToRealFn C s with
            files := Function.update (midToRealFn C s).files uid
              (some { salt := salt, rw := rw, compromised := decide ((0 : Fin 2) ∈ C) })
            ro := ro' })
          (s.bad || decide (salt ∈ s.allROSalts))
          (fun rw => s.bad || decide (salt ∈ s.allROSalts) || decide (rw ∈ s.allROOutputs))
          (fun _ _ _ _ hD => ⟨hinv.1, hinv.2.1, hD⟩) fun rw ho keys b ro' hro' => by
            refine congrArg₂ (fun f ro => { midToRealFn C s with files := f, ro := ro })
              (_root_.funext fun u => ?_) (_root_.funext hro')
            by_cases hu : u = uid <;> simp [hu]
      exact ⟨fun _ _ hm =>
          let ⟨salt, _, hm'⟩ := (PMF.mem_support_bind_iff ..).mp hm
          (hstep salt).1 _ _ hm',
        (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun salt => (hstep salt).2))⟩
    · exact MidSim.pure rfl hinv rfl
  | compromiseFile _ => exact MidSim.pure rfl hinv rfl
  | serverSession sid uid =>
    by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte]
    · subst hi0
      cases hgf : s.files uid <;> cases hgs : s.servers sid <;>
        simp only [midToRealFn_files, midToRealFn_servers, hgf, hgs,
          Option.map_none, Option.map_some]
      case some.none _ =>
        refine MidSim.pure rfl (midStructInv_update_servers hinv hi sid _ _ _) ?_
        rw [midToRealFn_update_servers]
        simp only [RealFnState.addPake, hi, ↓reduceIte, midToRealFn_pake_zero, hgs, Option.map_none]
        rfl
      all_goals exact MidSim.pure rfl hinv rfl
    · exact MidSim.pure rfl hinv rfl
  | clientSession sid uid pw =>
    by_cases hi1 : i = 1 <;> simp only [hi1, ↓reduceIte]
    · subst hi1
      cases hgc : s.clients sid <;>
        simp only [midToRealFn_clients, hgc, Option.map_none, Option.map_some]
      · refine MidSim.pure rfl (midStructInv_update_clients hinv hi sid _ (by simp)
          (fun _ => ⟨rfl, rfl⟩) s.honestRO s.honestROKeys hinv.2.2 s.pakeOrder s.bad) ?_
        rw [midToRealFn_update_clients, Option.map_none,
          (Function.update_eq_self_iff (f := (midToRealFn C s).pake)).mpr (by simp [hgc])]
        rfl
      · exact MidSim.pure rfl hinv rfl
    · exact MidSim.pure rfl hinv rfl
  | poll sid =>
    by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte]
    · cases hgs : s.servers sid <;> exact MidSim.pure (by simp [hgs]) hinv rfl
    · cases hgc : s.clients sid <;> exact MidSim.pure (by simp [hgc]) hinv rfl

/-- `deliverSalt` outer-network projection from `midStepOuterNet true` to `realFnStepOuterNet`. -/
private theorem midStepOuterNet_deliverSalt_true_toRealFn (outLen keyLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (salt : List Bool)
    (s : MidState) (hinv : MidStructInv C s) :
    MidSim C (midStepOuterNet true outLen keyLen κ C (.deliverSalt sid salt) s)
      (realFnStepOuterNet outLen keyLen κ C (.deliverSalt sid salt) (midToRealFn C s)) := by
  by_cases h1 : (1 : Fin 2) ∈ C <;>
    simp only [midStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
  · exact MidSim.pure rfl hinv rfl
  cases hgc : s.clients sid <;>
    simp only [midToRealFn_clients, hgc, Option.map_none, Option.map_some]
  · exact MidSim.pure rfl hinv rfl
  rename_i cl
  cases hs : cl.salt
  · have hrw_none : cl.rw = none := by
      have hiff := (hinv.2.1 sid cl hgc).2.1
      cases hrw : cl.rw <;> simp [hs, hrw] at hiff ⊢
    obtain ⟨hst_fr, hbn_none⟩ := (hinv.2.1 sid cl hgc).2.2 hs
    refine MidSim.honestRO_answer outLen κ hinv.2.2 _ _
      (fun rw ho keys b => { s with
        honestRO := ho, honestROKeys := keys
        clients := Function.update s.clients sid
          (some { cl with salt := some salt, rw := some rw })
        pakeOrder := if PAKESessionKey.mk 1 sid ∈ s.pakeOrder then s.pakeOrder
          else s.pakeOrder ++ [PAKESessionKey.mk 1 sid]
        bad := b })
      (fun rw ro' => ({ midToRealFn C s with
        clients := Function.update (midToRealFn C s).clients sid
          (some { uid := cl.uid, pw := cl.pw, salt := some salt, outcome := cl.outcome })
        ro := ro' }).addPake C 1 sid rw)
      s.bad _ (fun _ ho keys b hD =>
        midStructInv_update_clients hinv h1 sid _ (by simp) (by simp) ho keys hD _ b)
      fun rw ho keys b ro' hro' => ?_
    rw [midToRealFn_update_clients]
    simp only [RealFnState.addPake, h1, ↓reduceIte, midToRealFn_pake_one, hgc, hrw_none,
      Option.bind_some, Option.map_none, Option.map_some, hst_fr, hbn_none]
    congr 1
    exact funext hro'
  · exact MidSim.pure rfl hinv rfl

/-- Confirmation-delivery outer-network projection from `midStepOuterNet true` to
`realFnStepOuterNet` (`deliverServerConfirm` and `deliverClientConfirm`). -/
private theorem midStepOuterNet_deliverConfirm_true_toRealFn (outLen keyLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (isClient : Bool) (sid : PAKESessionId) (tag : List Bool)
    (s : MidState) (hinv : MidStructInv C s) :
    let nq := cond isClient (PAKEtoAPAKENetQ.deliverServerConfirm sid tag)
              (PAKEtoAPAKENetQ.deliverClientConfirm sid tag)
    MidSim C (midStepOuterNet true outLen keyLen κ C nq s)
      (realFnStepOuterNet outLen keyLen κ C nq (midToRealFn C s)) := by
  cases isClient with
  | true =>
    by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp only [cond, midStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
    · exact MidSim.pure rfl hinv rfl
    cases hgc : s.clients sid <;>
      simp only [midToRealFn_clients, hgc, Option.map_none, Option.map_some]
    · exact MidSim.pure rfl hinv rfl
    rename_i cl
    cases hs : cl.salt with
    | none =>
      simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true]
      exact MidSim.pure rfl hinv rfl
    | some salt =>
      rcases Option.isSome_iff_exists.mp ((hinv.2.1 sid cl hgc).2.1.mp (by simp [hs]))
        with ⟨rw, hrw⟩
      simp only [midToRealFn_pake_one, hgc, hrw, Option.map_some, Option.bind_some,
        Option.isSome_some, Bool.true_and, decide_eq_true_eq]
      cases cl.outcome.isNone <;> cases hbn : cl.pakeBundle <;>
        try exact MidSim.pure rfl hinv rfl
      refine MidSim.pure rfl (midStructInv_update_clients hinv h1 sid _ (by simp)
        (by simp) s.honestRO s.honestROKeys hinv.2.2 s.pakeOrder _) ?_
      rw [midToRealFn_update_clients, (Function.update_eq_self_iff
        (f := (midToRealFn C s).pake)).mpr (by simp [hgc, hrw, hbn])]
      rfl
  | false =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [cond, midStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte]
    · exact MidSim.pure rfl hinv rfl
    cases hgs : s.servers sid <;>
      simp only [midToRealFn_servers, hgs, Option.map_none, Option.map_some]
    · exact MidSim.pure rfl hinv rfl
    rename_i sv
    simp only [midToRealFn_pake_zero, hgs, Option.map_some, Option.bind_some, decide_eq_true_eq]
    cases sv.outcome.isNone <;> cases hbn : sv.pakeBundle <;>
      try exact MidSim.pure rfl hinv rfl
    refine MidSim.pure rfl (midStructInv_update_servers hinv h0 sid _ s.pakeOrder _) ?_
    rw [midToRealFn_update_servers,
      (Function.update_eq_self_iff (f := (midToRealFn C s).pake)).mpr (by simp [hgs, hbn])]
    rfl

/-- Outer-network projection from `midStepOuterNet true` to `realFnStepOuterNet`. -/
private theorem midStepOuterNet_true_toRealFn (outLen keyLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : PAKEtoAPAKENetQ) (s : MidState) (hinv : MidStructInv C s) :
    MidSim C (midStepOuterNet true outLen keyLen κ C nq s)
      (realFnStepOuterNet outLen keyLen κ C nq (midToRealFn C s)) := by
  cases nq with
  | readPwdFile uid =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [midStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte] <;>
      cases hgf : s.files uid <;> exact MidSim.pure (by simp [hgf, h0]) hinv rfl
  | readServerSalt sid =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [midStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte]
    · exact MidSim.pure rfl hinv rfl
    · cases hgs : s.servers sid <;> exact MidSim.pure (by simp [hgs]) hinv rfl
  | deliverSalt sid salt =>
    exact midStepOuterNet_deliverSalt_true_toRealFn outLen keyLen κ C sid salt s hinv
  | readServerConfirm sid =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      simp only [midStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte]
    · exact MidSim.pure rfl hinv rfl
    · cases hgs : s.servers sid <;>
        simp only [midToRealFn_servers, midToRealFn_pake_zero, hgs, Option.map_none,
          Option.map_some, Option.bind_none, Option.bind_some] <;>
        exact MidSim.pure rfl hinv rfl
  | readClientConfirm sid =>
    by_cases h1 : (1 : Fin 2) ∈ C <;>
      simp only [midStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
    · exact MidSim.pure rfl hinv rfl
    cases hgc : s.clients sid <;>
      simp only [midToRealFn_clients, hgc, Option.map_none, Option.map_some]
    · exact MidSim.pure rfl hinv rfl
    rename_i cl
    by_cases hss : cl.salt.isSome <;> simp only [hss]
    · rcases Option.isSome_iff_exists.mp ((hinv.2.1 sid cl hgc).2.1.mp hss) with ⟨rw, hrw⟩
      simp only [midToRealFn_pake_one, hgc, hrw, Option.bind_some, Option.map_some]
      exact MidSim.pure rfl hinv rfl
    · exact MidSim.pure rfl hinv rfl
  | deliverServerConfirm sid tagS =>
    exact midStepOuterNet_deliverConfirm_true_toRealFn outLen keyLen κ C true sid tagS s hinv
  | deliverClientConfirm sid tagC =>
    exact midStepOuterNet_deliverConfirm_true_toRealFn outLen keyLen κ C false sid tagC s hinv

private theorem midToRealFn_pake_one_cases {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidStructInv C s) (sid : PAKESessionId) :
    (s.clients sid = none ∧ (midToRealFn C s).pake (PAKESessionKey.mk 1 sid) = none) ∨
    (∃ cl, s.clients sid = some cl ∧ cl.salt = none ∧ cl.rw = none ∧
      (midToRealFn C s).pake (PAKESessionKey.mk 1 sid) = none) ∨
    (∃ cl salt rw₁, s.clients sid = some cl ∧ cl.salt = some salt ∧ cl.rw = some rw₁ ∧
      (midToRealFn C s).pake (PAKESessionKey.mk 1 sid) =
        some { password := rw₁, status := cl.pakeStatus, key := cl.pakeBundle }) := by
  cases hgc : s.clients sid with
  | none => exact Or.inl ⟨rfl, by simp [hgc]⟩
  | some cl =>
    have hiff := (hinv.2.1 sid cl hgc).2.1
    cases hs : cl.salt with
    | none =>
      have hrw : cl.rw = none := by cases h : cl.rw <;> simp [hs, h] at hiff ⊢
      exact Or.inr (Or.inl ⟨cl, rfl, hs, hrw, by simp [hgc, hrw]⟩)
    | some salt =>
      rcases Option.isSome_iff_exists.mp (hiff.mp (by simp [hs])) with ⟨rw₁, hrw⟩
      exact Or.inr (Or.inr ⟨cl, salt, rw₁, rfl, hs, hrw, by simp [hgc, hrw]⟩)

/-- `fpake.testPwd` backdoor projection from `midStepSub true` to `realFnStepSub`. -/
private theorem midStepSub_testPwd_true_toRealFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (rwGuess : List Bool)
    (s : MidState) (hinv : MidStructInv C s) :
    MidSim C (midStepSub true outLen keyLen kcLen κ C 0 (.inr (.testPwd sid p rwGuess)) s)
      (realFnStepSub outLen keyLen kcLen κ C 0 (.inr (.testPwd sid p rwGuess))
        (midToRealFn C s)) := by
  simp only [midStepSub, realFnStepSub]
  rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
  · simp only [↓reduceIte, midToRealFn_pake_zero]
    cases hgs : s.servers sid with
    | none => exact MidSim.pure rfl hinv rfl
    | some sv =>
      simp only [Option.map_some]
      by_cases hfr : (sv.pakeStatus == .fresh && sv.pakeBundle.isNone) = true
      · simp only [hfr, ↓reduceIte]
        exact MidSim.pure (by rw [← beq_eq_decide])
          (midStructInv_update_servers hinv (hinv.1 sid sv hgs) sid _ s.pakeOrder _)
          (by rw [midToRealFn_update_servers_pake hgs, ← beq_eq_decide])
      · simp only [hfr]
        exact MidSim.pure rfl hinv rfl
  · simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rcases midToRealFn_pake_one_cases hinv sid with
      ⟨hgc, hp⟩ | ⟨cl, hgc, hs, hrw, hp⟩ | ⟨cl, salt, rw₁, hgc, hs, hrw, hp⟩
    · simp only [hgc, hp]
      exact MidSim.pure rfl hinv rfl
    · simp only [hgc, hs, hrw, hp]
      exact MidSim.pure rfl hinv rfl
    · simp only [hgc, hs, hrw, hp]
      by_cases hfr : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = true
      · simp only [hfr, ↓reduceIte]
        exact MidSim.pure (by rw [← beq_eq_decide])
          (midStructInv_update_clients hinv (hinv.2.1 _ cl hgc).1 sid _ (by simp) (by simp)
            s.honestRO s.honestROKeys hinv.2.2 s.pakeOrder _)
          (by rw [midToRealFn_update_clients_pake hgc hs, ← beq_eq_decide])
      · simp only [hfr]
        exact MidSim.pure rfl hinv rfl

private theorem midStepSub_newKey_status_toRealFn (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) (st : PAKEStatus)
    (s : MidState) (mkMid : PAKEKeyBundle → MidState) (fixed : Option PAKEKeyBundle)
    (hupd : ∀ b, MidStructInv C (mkMid b) ∧
      midToRealFn C (mkMid b) =
        { midToRealFn C s with
          pake := Function.update (midToRealFn C s).pake (PAKESessionKey.mk p sid)
            (some (PAKEPartyRecord.mk pw st (some b))) }) :
    let out : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR :=
      .inr (.inr ⟨0, .inr (.keyDelivered (some { status := st, completed := true }))⟩)
    MidSim C
      (match fixed with
       | some b => PMF.pure (out, mkMid b)
       | none => (sampleKeyBundle keyLen kcLen κ).eval.map fun b => (out, mkMid b))
      (match fixed with
       | some b => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
           (some (PAKEPartyRecord.mk pw st (some b)).toView))⟩),
           { midToRealFn C s with
             pake := Function.update (midToRealFn C s).pake
               (PAKESessionKey.mk p sid) (some (PAKEPartyRecord.mk pw st (some b))) })
       | none => (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
           (.inr (.inr ⟨0, .inr (.keyDelivered
             (some (PAKEPartyRecord.mk pw st (some b)).toView))⟩),
            { midToRealFn C s with
              pake := Function.update (midToRealFn C s).pake
                (PAKESessionKey.mk p sid) (some (PAKEPartyRecord.mk pw st (some b))) })) := by
  cases fixed with
  | some b => exact MidSim.pure rfl (hupd b).1 (hupd b).2
  | none => exact MidSim.map_dist (fun b => (hupd b).1) (fun b => congrArg (_, ·) (hupd b).2)

/-- Server-side (`p = 0`) `fpake.newKey` projection from `midStepSub true` to `realFnStepSub`. -/
private theorem midStepSub_newKey_server_true_toRealFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (chosen? : Option PAKEKeyBundle)
    (s : MidState) (hinv : MidStructInv C s) :
    MidSim C (midStepSub true outLen keyLen kcLen κ C 0 (.inr (.newKey sid 0 chosen?)) s)
      (realFnStepSub outLen keyLen kcLen κ C 0 (.inr (.newKey sid 0 chosen?))
        (midToRealFn C s)) := by
  simp only [midStepSub, realFnStepSub, ↓reduceIte, midToRealFn_pake_zero]
  cases hgs : s.servers sid with
  | none => exact MidSim.pure rfl hinv rfl
  | some sv =>
    by_cases hsome : sv.pakeBundle.isSome <;>
      simp only [Option.map_some, hsome, ↓reduceIte, PAKEPartyRecord.toView]
    · exact MidSim.pure rfl hinv rfl
    have hfpk : (if (1 : Fin 2) ∈ C then none
        else match s.clients sid with
          | some cl =>
            if decide (cl.pakeStatus = .fresh ∧ cl.rw = some sv.rw) then cl.pakeBundle else none
          | none => none) = (midToRealFn C s).freshPartnerKey C 0 sid sv.rw := by
      simp only [RealFnState.freshPartnerKey, show partner (0 : Fin 2) = 1 by decide]
      split_ifs
      · rfl
      cases hgc : s.clients sid with
      | none => simp [hgc]
      | some cl => cases hrw : cl.rw <;> simp [hgc, hrw, beq_iff_eq]
    rw [hfpk]
    exact midStepSub_newKey_status_toRealFn keyLen kcLen κ C 0 sid sv.rw sv.pakeStatus s _ _
      fun b => ⟨midStructInv_update_servers hinv (hinv.1 sid sv hgs) sid _ s.pakeOrder s.bad,
        midToRealFn_update_servers_pake hgs sv.pakeStatus (some b) s.bad⟩

/-- Client-side (`p = 1`) `fpake.newKey` projection from `midStepSub true` to `realFnStepSub`. -/
private theorem midStepSub_newKey_client_true_toRealFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (chosen? : Option PAKEKeyBundle)
    (s : MidState) (hinv : MidStructInv C s) :
    MidSim C (midStepSub true outLen keyLen kcLen κ C 0 (.inr (.newKey sid 1 chosen?)) s)
      (realFnStepSub outLen keyLen kcLen κ C 0 (.inr (.newKey sid 1 chosen?))
        (midToRealFn C s)) := by
  simp only [midStepSub, realFnStepSub, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  rcases midToRealFn_pake_one_cases hinv sid with
    ⟨hgc, hp⟩ | ⟨cl, hgc, hs, hrw, hp⟩ | ⟨cl, salt, rw₁, hgc, hs, hrw, hp⟩
  · simp only [hgc, hp]
    exact MidSim.pure rfl hinv rfl
  · simp only [hgc, hs, hrw, hp]
    exact MidSim.pure rfl hinv rfl
  · by_cases hsome : cl.pakeBundle.isSome <;>
      simp only [hgc, hs, hrw, hp, hsome, ↓reduceIte, PAKEPartyRecord.toView]
    · exact MidSim.pure rfl hinv rfl
    have hfpk : (if (0 : Fin 2) ∈ C then none
        else match s.servers sid with
          | some sv =>
            if decide (sv.pakeStatus = .fresh ∧ sv.rw = rw₁) then sv.pakeBundle else none
          | none => none) = (midToRealFn C s).freshPartnerKey C 1 sid rw₁ := by
      simp only [RealFnState.freshPartnerKey, show partner (1 : Fin 2) = 0 by decide]
      split_ifs
      · rfl
      cases hgs : s.servers sid <;> simp [hgs, beq_iff_eq]
    rw [hfpk]
    exact midStepSub_newKey_status_toRealFn keyLen kcLen κ C 1 sid rw₁ cl.pakeStatus s _ _
      fun b => ⟨midStructInv_update_clients hinv (hinv.2.1 _ cl hgc).1 sid _ (by simp)
          (by simp) s.honestRO s.honestROKeys hinv.2.2 s.pakeOrder s.bad,
        midToRealFn_update_clients_pake hgc hs cl.pakeStatus (some b) s.bad⟩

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
  dsimp only [midToRealFn]
  by_cases hp : p = 0
  · simp only [hp, ↓reduceIte]
    cases s.servers sid <;> rfl
  · simp only [hp, ↓reduceIte]
    cases hgc : s.clients sid with
    | none => rfl
    | some cl =>
      have hiff := (hinv.2.1 sid cl hgc).2.1
      cases hs : cl.salt <;> cases hrw : cl.rw <;> simp [hs, hrw] at hiff ⊢

/-- Subroutine-port projection from `midStepSub true` to `realFnStepSub`. -/
private theorem midStepSub_true_toRealFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 2) (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (s : MidState) (hinv : MidStructInv C s) :
    MidSim C (midStepSub true outLen keyLen kcLen κ C j sq s)
      (realFnStepSub outLen keyLen kcLen κ C j sq (midToRealFn C s)) := by
  fin_cases j
  · rcases sq with ⟨i, px⟩ | bq
    · simp only [midStepSub, realFnStepSub]
      exact MidSim.pure rfl hinv rfl
    · cases bq with
      | listSessions =>
        simp only [midStepSub, realFnStepSub]
        refine MidSim.pure ?_ hinv rfl
        congr 5
        refine congrArg (List.filterMap · s.pakeOrder) (funext fun k => ?_)
        have hv := congrArg (Option.map (k, ·)) (midToRealFn_pake_toView hinv k.party k.sid)
        simp only [Option.map_map] at hv
        refine Eq.trans ?_ hv
        by_cases hp : k.party = 0 <;> simp only [hp, ↓reduceIte]
        · cases s.servers k.sid <;> rfl
        · cases s.clients k.sid with
          | none => rfl
          | some cl => cases hs : cl.salt <;> simp [hs]
      | readSession sid p =>
        simp only [midStepSub, realFnStepSub]
        exact MidSim.pure (by rw [midToRealFn_pake_toView hinv p sid]) hinv rfl
      | testPwd sid p rwGuess =>
        exact midStepSub_testPwd_true_toRealFn outLen keyLen kcLen κ C sid p rwGuess s hinv
      | newKey sid p chosen? =>
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
        · exact midStepSub_newKey_server_true_toRealFn outLen keyLen kcLen κ C sid chosen? s hinv
        · exact midStepSub_newKey_client_true_toRealFn outLen keyLen kcLen κ C sid chosen? s hinv
  · have hro_wrap (hq : PAKEtoAPAKEHashQuery)
        (mk : List Bool → RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) :
        MidSim C ((midEvalAdvRO true outLen κ C hq s).map fun (v, s') => (mk v, s'))
          ((RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) hq
              (midToRealFn C s).ro).map fun (v, ro') =>
            (mk v, { midToRealFn C s with ro := ro' })) := by
      have hro := midEvalAdvRO_true_toRealFn outLen κ C hq s hinv
      exact ⟨fun _ _ hm =>
          let ⟨⟨_, _⟩, hm', hx⟩ := (PMF.mem_support_map_iff ..).mp hm
          (congrArg (fun p => MidStructInv C p.2) hx).mp (hro.1 _ _ hm'),
        by simpa only [PMF.map_comp, Function.comp_def] using
          congrArg (PMF.map fun (v, r) => (mk v, r)) hro.2⟩
    rcases sq with ⟨i, hq⟩ | hq
    · by_cases hi : i ∈ C
      · simpa only [midStepSub, realFnStepSub, hi, ↓reduceIte] using
          hro_wrap hq (fun v => .inr (.inr ⟨1, .inl (some v)⟩))
      · simp only [midStepSub, realFnStepSub, hi, ↓reduceIte]
        exact MidSim.pure rfl hinv rfl
    · simpa only [midStepSub, realFnStepSub] using hro_wrap hq (fun v => .inr (.inr ⟨1, .inr v⟩))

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
      (Z κ z) midInit).map Prod.fst := by
  have hstep : ∀ q s, MidStructInv C s →
      MidSim C (midStep true saltLen outLen keyLen kcLen κ C q s)
        (realFnStep saltLen outLen keyLen kcLen κ C q (midToRealFn C s)) := fun q s hinv => by
    rcases q with ⟨i, x⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
    · exact midStepParty_true_toRealFn saltLen outLen κ C i x s hinv
    · exact MidSim.pure rfl hinv rfl
    · exact midStepOuterNet_true_toRealFn outLen keyLen κ C nq s hinv
    · exact midStepSub_true_toRealFn outLen keyLen kcLen κ C j sq s hinv
  have hinit : midToRealFn C midInit = realFnInit := by
    dsimp only [midToRealFn, midInit, realFnInit]
    congr 1
    funext k
    by_cases hk : k.party = 0 <;> simp [hk]
  refine (eval_realLocal_eq_realFn saltLen outLen keyLen kcLen C Z κ z).trans (Eq.symm ?_)
  rw [← hinit]
  exact ProbOracleComp.runWith_map_fst_of_invariant
    (midStep true saltLen outLen keyLen kcLen κ C)
    (realFnStep saltLen outLen keyLen kcLen κ C)
    (midToRealFn C) (MidStructInv C)
    (fun q s h => (hstep q s h).1) (fun q s h => (hstep q s h).2)
    (Z κ z) midInit (midStructInv_init C)

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
