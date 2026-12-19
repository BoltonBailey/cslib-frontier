/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 2 (Part A0): Function-Table Real Game (`RealFnState` / `realFnStep`)

Replaces the association lists in `RealLocalState` (`files`, `servers`, `clients`, `pake.sessions`,
`ro`) with function tables plus `pakeOrder : List PAKESessionKey`, proving exact `0`-error
equivalence (`eval_realLocal_eq_realFn`) with `realLocalStep false`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.RealFnState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realFnInit`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realFnStepParty`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realFnStepOuterNet`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realFnStepSub`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.realFnStep`: function-table real game.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_realLocal_eq_realFn`: exact `0`-error equality
  between `realLocalStep false` and `realFnStep`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE
open Cslib.ForMathlib.List (upsertAssoc lookup_upsertAssoc map_fst_upsertAssoc_of_mem
  map_fst_upsertAssoc_of_notMem nodup_map_fst_upsertAssoc)

/-! ### 1. Function-table real game (`RealFnState` / `realFnStep`) -/

/-- Function-table representation of `RealLocalState` (`allowEnvCompromise = false`). -/
structure RealFnState : Type where
  /-- Registered password files (`uid ↦ PwdFileEntry`). -/
  files : APAKEUserId → Option PwdFileEntry
  /-- Honest server sessions (`sid ↦ ServerSessionRec`). -/
  servers : PAKESessionId → Option ServerSessionRec
  /-- Honest client sessions (`sid ↦ ClientSessionRec`). -/
  clients : PAKESessionId → Option ClientSessionRec
  /-- Subroutine `fpake` session records (`(party, sid) ↦ PAKEPartyRecord`). -/
  pake : PAKESessionKey → Option (PAKEPartyRecord PAKEKeyBundle)
  /-- Exact `fpake` session insertion order (for `listSessions`). -/
  pakeOrder : List PAKESessionKey
  /-- Random oracle cache as a partial function. -/
  ro : PAKEtoAPAKEHashQuery → Option (List Bool)

/-- Initial state of `realFnStep`. -/
@[expose] def realFnInit : RealFnState :=
  { files := fun _ => none
    servers := fun _ => none
    clients := fun _ => none
    pake := fun _ => none
    pakeOrder := []
    ro := fun _ => none }

/-- Deterministic projection from `RealLocalState` to `RealFnState`. -/
private def realLocalToFn (st : RealLocalState) : RealFnState :=
  { files := fun u => st.proto.getFile u
    servers := fun sid => st.proto.getServer sid
    clients := fun sid => st.proto.getClient sid
    pake := fun k => st.pake.getRecord k.party k.sid
    pakeOrder := st.pake.sessions.map Prod.fst
    ro := RandomOracle.ofList st.ro }

/-- Helper: `fpake` fresh-partner key lookup on `RealFnState`. -/
@[expose] def RealFnState.freshPartnerKey (C : Finset (Fin 2)) (s : RealFnState)
    (p : Fin 2) (sid : PAKESessionId) (pw : List Bool) : Option PAKEKeyBundle :=
  if partner p ∈ C then none
  else match s.pake (PAKESessionKey.mk (partner p) sid) with
    | some prec => if prec.status == .fresh && prec.password == pw then prec.key else none
    | none => none

/-- Helper: start a new `fpake` session on `RealFnState` when `i ∉ C` and absent. -/
@[expose] def RealFnState.addPake (C : Finset (Fin 2)) (s : RealFnState)
    (i : Fin 2) (sid : PAKESessionId) (pw : List Bool) : RealFnState :=
  if i ∈ C then s
  else
    let k : PAKESessionKey := PAKESessionKey.mk i sid
    match s.pake k with
    | some _ => s
    | none =>
      { s with
        pake := Function.update s.pake k (some { password := pw })
        pakeOrder := if k ∈ s.pakeOrder then s.pakeOrder else s.pakeOrder ++ [k] }

/-- Party-port step handler of `realFnStep` (`allowEnvCompromise = false`). -/
@[expose] noncomputable def realFnStepParty (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput) (s : RealFnState) :
    PMF (Option (APAKEOutput (List Bool)) × RealFnState) :=
  if i ∈ C then PMF.pure (none, s)
  else match x with
    | .storePwdFile uid pw =>
      match s.files uid with
      | some _ => PMF.pure (none, s)
      | none =>
        (BitString.uniformList (saltLen κ)).bind fun salt =>
          (RandomOracle.answer (fun _ => BitString.uniformList (outLen κ))
            { uid := uid, salt := salt, pw := pw } s.ro).map fun (rw, ro') =>
            let entry : PwdFileEntry :=
              { salt := salt, rw := rw, compromised := decide ((0 : Fin 2) ∈ C) }
            (none, { s with files := Function.update s.files uid (some entry), ro := ro' })
    | .compromiseFile _ => PMF.pure (none, s)
    | .serverSession sid uid =>
      if i = 0 then
        match s.files uid, s.servers sid with
        | some f, none =>
          let s₁ := { s with
            servers := Function.update s.servers sid (some { uid := uid, salt := f.salt }) }
          PMF.pure (none, s₁.addPake C 0 sid f.rw)
        | _, _ => PMF.pure (none, s)
      else PMF.pure (none, s)
    | .clientSession sid uid pw =>
      if i = 1 then
        match s.clients sid with
        | none =>
          PMF.pure (none,
            { s with clients := Function.update s.clients sid (some { uid := uid, pw := pw }) })
        | some _ => PMF.pure (none, s)
      else PMF.pure (none, s)
    | .poll sid =>
      if i = 0 then PMF.pure ((s.servers sid).bind ServerSessionRec.outcome, s)
      else PMF.pure ((s.clients sid).bind ClientSessionRec.outcome, s)

/-- Outer-network step handler of `realFnStep`. -/
@[expose] noncomputable def realFnStepOuterNet (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ) (s : RealFnState) :
    PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × RealFnState) :=
  match nq with
  | .readPwdFile uid =>
    let res : PAKEtoAPAKENetR :=
      match s.files uid with
      | some f => if f.compromised then .pwdFile (some (f.salt, f.rw)) else .pwdFile none
      | none => .pwdFile none
    PMF.pure (.inr (.inl res), s)
  | .readServerSalt sid =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.serverSalt none)), s)
    else PMF.pure (.inr (.inl (.serverSalt ((s.servers sid).map fun r => (r.uid, r.salt)))), s)
  | .deliverSalt sid salt =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), s)
    else match s.clients sid with
      | some r =>
        match r.salt with
        | none =>
          (RandomOracle.answer (fun _ => BitString.uniformList (outLen κ))
            { uid := r.uid, salt := salt, pw := r.pw } s.ro).map fun (rw, ro') =>
            let s₁ := { s with
              clients := Function.update s.clients sid (some { r with salt := some salt })
              ro := ro' }
            (.inr (.inl (.ack true)), s₁.addPake C 1 sid rw)
        | some _ => PMF.pure (.inr (.inl (.ack false)), s)
      | none => PMF.pure (.inr (.inl (.ack false)), s)
  | .readServerConfirm sid =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), s)
    else match s.servers sid with
      | some _ =>
        let tag := (s.pake (PAKESessionKey.mk 0 sid)).bind fun rec =>
          rec.key.map PAKEKeyBundle.kcS
        PMF.pure (.inr (.inl (.confirmTag tag)), s)
      | none => PMF.pure (.inr (.inl (.confirmTag none)), s)
  | .readClientConfirm sid =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), s)
    else match s.clients sid with
      | some r =>
        if r.salt.isSome then
          let tag := (s.pake (PAKESessionKey.mk 1 sid)).bind fun rec =>
            rec.key.map PAKEKeyBundle.kcC
          PMF.pure (.inr (.inl (.confirmTag tag)), s)
        else PMF.pure (.inr (.inl (.confirmTag none)), s)
      | none => PMF.pure (.inr (.inl (.confirmTag none)), s)
  | .deliverServerConfirm sid tagS =>
    if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), s)
    else match s.clients sid with
      | some r =>
        if r.salt.isSome && r.outcome.isNone then
          match (s.pake (PAKESessionKey.mk 1 sid)).bind PAKEPartyRecord.key with
          | some b =>
            let dec : APAKEOutput (List Bool) := if tagS = b.kcS then .key b.key else .abort
            PMF.pure (.inr (.inl (.ack true)),
              { s with
                clients := Function.update s.clients sid (some { r with outcome := some dec }) })
          | none => PMF.pure (.inr (.inl (.ack false)), s)
        else PMF.pure (.inr (.inl (.ack false)), s)
      | none => PMF.pure (.inr (.inl (.ack false)), s)
  | .deliverClientConfirm sid tagC =>
    if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), s)
    else match s.servers sid with
      | some r =>
        if r.outcome.isNone then
          match (s.pake (PAKESessionKey.mk 0 sid)).bind PAKEPartyRecord.key with
          | some b =>
            let dec : APAKEOutput (List Bool) := if tagC = b.kcC then .key b.key else .abort
            PMF.pure (.inr (.inl (.ack true)),
              { s with
                servers := Function.update s.servers sid (some { r with outcome := some dec }) })
          | none => PMF.pure (.inr (.inl (.ack false)), s)
        else PMF.pure (.inr (.inl (.ack false)), s)
      | none => PMF.pure (.inr (.inl (.ack false)), s)

/-- Subroutine-port (`fpake` / `froBits`) step handler of `realFnStep`. -/
@[expose] noncomputable def realFnStepSub (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j)) (s : RealFnState) :
    PMF (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR × RealFnState) :=
  match j, sq with
  | 0, .inl _ => PMF.pure (.inr (.inr ⟨0, .inl none⟩), s)
  | 0, .inr bq =>
    match bq with
    | .listSessions =>
      let views := s.pakeOrder.filterMap fun k => (s.pake k).map fun r => (k, r.toView)
      PMF.pure (.inr (.inr ⟨0, .inr (.sessionList views)⟩), s)
    | .readSession sid p =>
      let v := (s.pake (PAKESessionKey.mk p sid)).map PAKEPartyRecord.toView
      PMF.pure (.inr (.inr ⟨0, .inr (.sessionView v)⟩), s)
    | .testPwd sid p rwGuess =>
      match s.pake (PAKESessionKey.mk p sid) with
      | some rec =>
        if rec.status == .fresh && rec.key.isNone then
          let ok := rwGuess == rec.password
          let st : PAKEStatus := if ok then .compromised else .interrupted
          PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
            { s with
              pake := Function.update s.pake (PAKESessionKey.mk p sid)
                (some { rec with status := st }) })
        else PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), s)
      | none => PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), s)
    | .newKey sid p chosen? =>
      match s.pake (PAKESessionKey.mk p sid) with
      | none => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), s)
      | some rec =>
        if rec.key.isSome then
          PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered (some rec.toView))⟩), s)
        else
          let fixedKey : Option PAKEKeyBundle :=
            match rec.status with
            | .compromised => chosen?
            | .interrupted => none
            | .fresh => s.freshPartnerKey C p sid rec.password
          match fixedKey with
          | some b =>
            let rec' := { rec with key := some b }
            PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered (some rec'.toView))⟩),
              { s with pake := Function.update s.pake (PAKESessionKey.mk p sid) (some rec') })
          | none =>
            (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
              let rec' := { rec with key := some b }
              (.inr (.inr ⟨0, .inr (.keyDelivered (some rec'.toView))⟩),
                { s with pake := Function.update s.pake (PAKESessionKey.mk p sid) (some rec') })
  | 1, .inl (i, hq) =>
    if i ∈ C then
      (RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) hq s.ro).map
        fun (v, ro') => (.inr (.inr ⟨1, .inl (some v)⟩), { s with ro := ro' })
    else PMF.pure (.inr (.inr ⟨1, .inl none⟩), s)
  | 1, .inr hq =>
    (RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) hq s.ro).map
      fun (v, ro') => (.inr (.inr ⟨1, .inr v⟩), { s with ro := ro' })

/-- Single-step `PMF` handler of the function-table real game (`allowEnvCompromise = false`). -/
@[expose] noncomputable def realFnStep (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (s : RealFnState) : PMF (PAKEtoAPAKELocalExecSpec q × RealFnState) :=
  match q with
  | .inl (i, x) => realFnStepParty saltLen outLen κ C i x s
  | .inr (.inl _) => PMF.pure (.inl none, s)
  | .inr (.inr (.outer nq)) => realFnStepOuterNet outLen κ C nq s
  | .inr (.inr (.sub j sq)) => realFnStepSub outLen keyLen kcLen κ C j sq s

/-! ### 2. Helper lemmas for `upsertAssoc`, `RandomOracle.ofList`, and `RealLocalFnInv` -/

/-- Strengthened real-state invariant adding key-`Nodup` on `st.pake.sessions`. -/
private def RealLocalFnInv (κ : ℕ) (C : Finset (Fin 2)) (st : RealLocalState) : Prop :=
  RealLocalInv κ C st ∧ (st.pake.sessions.map Prod.fst).Nodup

private theorem memoize_map_toFn {α : Type} (outLen : ℕ → ℕ) (κ : ℕ)
    (q : PAKEtoAPAKEHashQuery) (cache : List (PAKEtoAPAKEHashQuery × List Bool))
    (f : List Bool × List (PAKEtoAPAKEHashQuery × List Bool) → α)
    (g : List Bool × (PAKEtoAPAKEHashQuery → Option (List Bool)) → α)
    (h : ∀ v c, f (v, c) = g (v, RandomOracle.ofList c)) :
    (memoize (fun _ => BitString.uniformList (outLen κ)) q cache).map f =
      (RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) q
        (RandomOracle.ofList cache)).map g := by
  have h1 := RandomOracle.memoize_map_ofList (fun _ => BitString.uniformList (outLen κ)) q cache
  rw [← h1, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun ⟨v, c⟩ => h v c)

private theorem realLocalInv_pake_isCorrupt {κ : ℕ} {C : Finset (Fin 2)} {st : RealLocalState}
    (hinv : RealLocalInv κ C st) (i : Fin 2) :
    st.pake.isCorrupt i = decide (i ∈ C) := by
  obtain ⟨_, _, _, _, hc0K, hc1K⟩ := hinv
  fin_cases i <;> simp [PAKEState.isCorrupt, hc0K, hc1K]

private theorem realLocalFnInv_addPake {κ : ℕ} {C : Finset (Fin 2)} {st : RealLocalState}
    (hinv : RealLocalFnInv κ C st) (i : Fin 2) (sid : PAKESessionId) (pw : List Bool)
    (pr : PAKEtoAPAKEState) (hpr : pr.secParam = κ ∧ pr.serverCorrupt = decide ((0 : Fin 2) ∈ C) ∧
      pr.clientCorrupt = decide ((1 : Fin 2) ∈ C))
    (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
    RealLocalFnInv κ C
      (RealLocalState.mk pr (fpakeOnInput i (.newSession sid pw) st.pake).2 ro) := by
  obtain ⟨⟨_, _, _, hsecK, hc0K, hc1K⟩, hndK⟩ := hinv
  obtain ⟨h1, h2, h3⟩ := hpr
  dsimp only [fpakeOnInput]
  split_ifs
  · exact ⟨⟨h1, h2, h3, hsecK, hc0K, hc1K⟩, hndK⟩
  · cases st.pake.getRecord i sid with
    | some _ => exact ⟨⟨h1, h2, h3, hsecK, hc0K, hc1K⟩, hndK⟩
    | none =>
      exact ⟨⟨h1, h2, h3, hsecK, hc0K, hc1K⟩, nodup_map_fst_upsertAssoc _ _ _ hndK⟩

private theorem realLocalToFn_addPake {κ : ℕ} {C : Finset (Fin 2)} {st : RealLocalState}
    (hinv : RealLocalInv κ C st) (i : Fin 2) (sid : PAKESessionId) (pw : List Bool)
    (pr : PAKEtoAPAKEState) (ro : List (PAKEtoAPAKEHashQuery × List Bool)) :
    realLocalToFn
        (RealLocalState.mk pr (fpakeOnInput i (.newSession sid pw) st.pake).2 ro) =
    (realLocalToFn (RealLocalState.mk pr st.pake ro)).addPake C i sid pw := by
  dsimp only [fpakeOnInput, RealFnState.addPake, realLocalToFn]
  rw [realLocalInv_pake_isCorrupt hinv i]
  by_cases hi : i ∈ C
  · simp only [hi, decide_true, ↓reduceIte]
  · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte]
    cases hget : st.pake.getRecord i sid with
    | some _ => rfl
    | none =>
      have hnm : PAKESessionKey.mk i sid ∉ st.pake.sessions.map Prod.fst := by
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨⟨k, r⟩, hmem, hk⟩
        have hlk := List.lookup_eq_none_iff.mp hget (k, r) hmem
        dsimp only at hk
        subst k
        simp at hlk
      dsimp only [PAKEState.setRecord]
      congr 1
      · funext k
        simp only [PAKEState.getRecord, lookup_upsertAssoc, Function.update_apply]
      · simp only [hnm, ↓reduceIte]
        exact map_fst_upsertAssoc_of_notMem _ _ _ hnm

private theorem extractBundle_fpakePoll_eq {κ : ℕ} {C : Finset (Fin 2)} {st : RealLocalState}
    (hinv : RealLocalInv κ C st) {p : Fin 2} (hp : p ∉ C) (sid : PAKESessionId) :
    extractBundle (fpakeOnInput p (.poll sid) st.pake).1 =
      (st.pake.getRecord p sid).bind PAKEPartyRecord.key := by
  dsimp only [fpakeOnInput]
  rw [realLocalInv_pake_isCorrupt hinv p]
  simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
  cases st.pake.getRecord p sid with
  | none => rfl
  | some rec =>
    cases rec
    rename_i _ _ k
    cases k <;> simp [extractBundle]

/-! ### 3. Per-channel `0`-error step projections -/

private theorem realLocalToFn_pure_step {α : Type} {κ : ℕ} {C : Finset (Fin 2)}
    {st : RealLocalState} (hinv : RealLocalFnInv κ C st) (r : α) :
    (∀ a st', (a, st') ∈ (PMF.pure (r, st)).support → RealLocalFnInv κ C st') ∧
    (PMF.pure (r, st)).map (fun (a, st') => (a, realLocalToFn st')) =
      PMF.pure (r, realLocalToFn st) :=
  ⟨fun _ _ hm => by
    supp_cases hm
    exact hinv, PMF.pure_map _ _⟩

private theorem realLocalToFn_setClient (st : RealLocalState) (sid : PAKESessionId)
    (r : ClientSessionRec) :
    realLocalToFn { st with proto := st.proto.setClient sid r } =
      { realLocalToFn st with
        clients := Function.update (realLocalToFn st).clients sid (some r) } := by
  dsimp only [realLocalToFn]
  congr 1
  funext sid'
  simp only [PAKEtoAPAKEState.getClient, PAKEtoAPAKEState.setClient,
    lookup_upsertAssoc, Function.update_apply]

private theorem realLocalToFn_setServer (st : RealLocalState) (sid : PAKESessionId)
    (r : ServerSessionRec) :
    realLocalToFn { st with proto := st.proto.setServer sid r } =
      { realLocalToFn st with
        servers := Function.update (realLocalToFn st).servers sid (some r) } := by
  dsimp only [realLocalToFn]
  congr 1
  funext sid'
  simp only [PAKEtoAPAKEState.getServer, PAKEtoAPAKEState.setServer,
    lookup_upsertAssoc, Function.update_apply]

/-- Party-port projection from `realLocalStepParty false` to `realFnStepParty`. -/
private theorem realLocalStepParty_toFn (saltLen outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : APAKEInput) (st : RealLocalState) (hinv : RealLocalFnInv κ C st) :
    (∀ a st', (a, st') ∈ (realLocalStepParty false saltLen outLen κ C i x st).support →
      RealLocalFnInv κ C st') ∧
    (realLocalStepParty false saltLen outLen κ C i x st).map
        (fun (a, st') => (a, realLocalToFn st')) =
      realFnStepParty saltLen outLen κ C i x (realLocalToFn st) := by
  have hinv_self := hinv
  obtain ⟨⟨hsecP, hscP, hccP, _, _, _⟩, _⟩ := hinv
  by_cases hi : i ∈ C
  · simp only [realLocalStepParty, realFnStepParty, hi, ↓reduceIte]
    exact realLocalToFn_pure_step hinv_self _
  · simp only [realLocalStepParty, realFnStepParty, hi, ↓reduceIte]
    cases x with
    | storePwdFile uid pw =>
      cases hgf : st.proto.getFile uid with
      | some _ =>
        simp only [realLocalToFn, hgf]
        exact realLocalToFn_pure_step hinv_self _
      | none =>
        simp only [realLocalToFn, hgf, PMF.map_bind, PMF.map_comp]
        refine ⟨fun _ _ hm => ?_, ?_⟩
        · rw [PMF.mem_support_bind_iff] at hm
          rcases hm with ⟨salt, _, hm⟩
          rw [PMF.mem_support_map_iff] at hm
          rcases hm with ⟨⟨rw', ro'⟩, _, heq⟩
          cases heq
          exact hinv_self
        · congr 1
          funext salt
          refine memoize_map_toFn outLen κ _ st.ro _ _ fun v c => ?_
          dsimp only [Function.comp_apply, realLocalToFn, PAKEtoAPAKEState.getFile,
            PAKEtoAPAKEState.setFile]
          congr 1
          congr 1
          funext u
          simp only [lookup_upsertAssoc, Function.update_apply, hscP]
    | compromiseFile uid =>
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact realLocalToFn_pure_step hinv_self _
    | serverSession sid uid =>
      by_cases hi0 : i = 0
      · subst hi0
        simp only [↓reduceIte]
        cases hgf : st.proto.getFile uid with
        | none =>
          simp only [realLocalToFn, hgf]
          exact realLocalToFn_pure_step hinv_self _
        | some f =>
          cases hgs : st.proto.getServer sid with
          | some _ =>
            simp only [realLocalToFn, hgf, hgs]
            exact realLocalToFn_pure_step hinv_self _
          | none =>
            refine ⟨fun _ _ hm => ?_, ?_⟩
            · supp_cases hm
              exact realLocalFnInv_addPake hinv_self 0 sid f.rw _ ⟨hsecP, hscP, hccP⟩ st.ro
            · rw [PMF.pure_map]
              have hgf' : (realLocalToFn st).files uid = some f := hgf
              have hgs' : (realLocalToFn st).servers sid = none := hgs
              rw [hgf', hgs']
              dsimp only
              congr 1
              congr 1
              rw [realLocalToFn_addPake hinv_self.1 0 sid f.rw _ st.ro, realLocalToFn_setServer]
      · simp only [hi0, ↓reduceIte]
        exact realLocalToFn_pure_step hinv_self _
    | clientSession sid uid pw =>
      by_cases hi1 : i = 1
      · subst hi1
        simp only [↓reduceIte]
        cases hgc : st.proto.getClient sid with
        | some _ =>
          simp only [realLocalToFn, hgc]
          exact realLocalToFn_pure_step hinv_self _
        | none =>
          refine ⟨fun _ _ hm => ?_, ?_⟩
          · supp_cases hm
            exact hinv_self
          · rw [PMF.pure_map]
            have hgc' : (realLocalToFn st).clients sid = none := hgc
            rw [hgc']
            exact congrArg PMF.pure (Prod.ext rfl (realLocalToFn_setClient st sid _))
      · simp only [hi1, ↓reduceIte]
        exact realLocalToFn_pure_step hinv_self _
    | poll sid =>
      by_cases hi0 : i = 0 <;> simp only [hi0, ↓reduceIte] <;>
        exact realLocalToFn_pure_step hinv_self _

private theorem realLocalStepOuterNet_deliverConfirm_toFn {α : Type} {κ : ℕ} {C : Finset (Fin 2)}
    {st : RealLocalState} (hinv : RealLocalFnInv κ C st)
    (p : Fin 2) (sid : PAKESessionId) (opt : Option α) (guard : α → Bool)
    {mkLocal : α → PAKEKeyBundle → PAKEtoAPAKEState} {mkFn : α → PAKEKeyBundle → RealFnState}
    (heq_mk : ∀ r b, realLocalToFn { st with proto := mkLocal r b } = mkFn r b)
    (hinv_mk : ∀ r b, RealLocalFnInv κ C { st with proto := mkLocal r b }) :
    (∀ a st', (a, st') ∈ (if p ∈ C then
          PMF.pure ((.inr (.inl (.ack false)) :
            RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), st)
        else match (generalizing := false) opt with
          | some r =>
            if guard r then
              match extractBundle (fpakeOnInput p (.poll sid) st.pake).1 with
              | some b => PMF.pure (.inr (.inl (.ack true)), { st with proto := mkLocal r b })
              | none => PMF.pure (.inr (.inl (.ack false)), st)
            else PMF.pure (.inr (.inl (.ack false)), st)
          | none => PMF.pure (.inr (.inl (.ack false)), st)).support →
      RealLocalFnInv κ C st') ∧
    (if p ∈ C then
        PMF.pure ((.inr (.inl (.ack false)) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR), st)
      else match (generalizing := false) opt with
        | some r =>
          if guard r then
            match extractBundle (fpakeOnInput p (.poll sid) st.pake).1 with
            | some b => PMF.pure (.inr (.inl (.ack true)), { st with proto := mkLocal r b })
            | none => PMF.pure (.inr (.inl (.ack false)), st)
          else PMF.pure (.inr (.inl (.ack false)), st)
        | none => PMF.pure (.inr (.inl (.ack false)), st)).map
        (fun (a, st') => (a, realLocalToFn st')) =
      if p ∈ C then PMF.pure (.inr (.inl (.ack false)), realLocalToFn st)
      else match (generalizing := false) opt with
        | some r =>
          if guard r then
            match (realLocalToFn st).pake (PAKESessionKey.mk p sid) |>.bind PAKEPartyRecord.key with
            | some b => PMF.pure (.inr (.inl (.ack true)), mkFn r b)
            | none => PMF.pure (.inr (.inl (.ack false)), realLocalToFn st)
          else PMF.pure (.inr (.inl (.ack false)), realLocalToFn st)
        | none => PMF.pure (.inr (.inl (.ack false)), realLocalToFn st) := by
  by_cases hp : p ∈ C
  · simp only [hp, ↓reduceIte]
    exact realLocalToFn_pure_step hinv _
  · simp only [hp, ↓reduceIte]
    cases opt with
    | none => exact realLocalToFn_pure_step hinv _
    | some r =>
      cases hg : guard r
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
        exact realLocalToFn_pure_step hinv _
      · simp only [hg, ↓reduceIte, extractBundle_fpakePoll_eq hinv.1 hp sid]
        cases hkey : (st.pake.getRecord p sid).bind PAKEPartyRecord.key with
        | none =>
          simp only [realLocalToFn, hkey]
          exact realLocalToFn_pure_step hinv _
        | some b =>
          simp only [realLocalToFn, hkey, PMF.pure_map]
          refine ⟨fun _ _ hm => ?_, ?_⟩
          · supp_cases hm
            exact hinv_mk r b
          · exact congrArg PMF.pure (Prod.ext rfl (heq_mk r b))

/-- `deliverSalt` outer-network projection from `realLocalStepOuterNet` to `realFnStepOuterNet`. -/
private theorem realLocalStepOuterNet_deliverSalt_toFn (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : PAKESessionId) (salt : List Bool) (st : RealLocalState) (hinv : RealLocalFnInv κ C st) :
    (∀ a st', (a, st') ∈ (realLocalStepOuterNet outLen κ C (.deliverSalt sid salt) st).support →
      RealLocalFnInv κ C st') ∧
    (realLocalStepOuterNet outLen κ C (.deliverSalt sid salt) st).map
        (fun (a, st') => (a, realLocalToFn st')) =
      realFnStepOuterNet outLen κ C (.deliverSalt sid salt) (realLocalToFn st) := by
  have hinv_self := hinv
  obtain ⟨⟨hsecP, hscP, hccP, _, _, _⟩, _⟩ := hinv
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [realLocalStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
    exact realLocalToFn_pure_step hinv_self _
  · simp only [realLocalStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
    cases hgc : st.proto.getClient sid with
    | none =>
      simp only [realLocalToFn, hgc]
      exact realLocalToFn_pure_step hinv_self _
    | some r =>
      cases hs : r.salt with
      | some _ =>
        simp only [realLocalToFn, hgc, hs]
        exact realLocalToFn_pure_step hinv_self _
      | none =>
        refine ⟨fun _ _ hm => ?_, ?_⟩
        · dsimp only at hm
          rw [hs] at hm
          dsimp only at hm
          rw [PMF.mem_support_map_iff] at hm
          rcases hm with ⟨⟨rw', ro'⟩, _, heq⟩
          cases heq
          exact realLocalFnInv_addPake hinv_self 1 sid rw' _ ⟨hsecP, hscP, hccP⟩ ro'
        · have hgc' : (realLocalToFn st).clients sid = some r := hgc
          rw [hgc']
          dsimp only
          rw [hs]
          dsimp only
          rw [PMF.map_comp]
          refine memoize_map_toFn outLen κ _ st.ro _ _ fun v c => ?_
          dsimp only [Function.comp_apply]
          congr 1
          rw [realLocalToFn_addPake hinv_self.1 1 sid v _ c]
          congr 1
          exact realLocalToFn_setClient { st with ro := c } sid _

/-- Outer-network projection from `realLocalStepOuterNet` to `realFnStepOuterNet`. -/
private theorem realLocalStepOuterNet_toFn (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (nq : PAKEtoAPAKENetQ) (st : RealLocalState) (hinv : RealLocalFnInv κ C st) :
    (∀ a st', (a, st') ∈ (realLocalStepOuterNet outLen κ C nq st).support →
      RealLocalFnInv κ C st') ∧
    (realLocalStepOuterNet outLen κ C nq st).map (fun (a, st') => (a, realLocalToFn st')) =
      realFnStepOuterNet outLen κ C nq (realLocalToFn st) := by
  have hinv_self := hinv
  cases nq with
  | readPwdFile uid =>
    simp only [realLocalStepOuterNet, realFnStepOuterNet]
    exact realLocalToFn_pure_step hinv_self _
  | readServerSalt sid =>
    by_cases h0 : (0 : Fin 2) ∈ C <;>
      (simp only [realLocalStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte]
       exact realLocalToFn_pure_step hinv_self _)
  | deliverSalt sid salt =>
    exact realLocalStepOuterNet_deliverSalt_toFn outLen κ C sid salt st hinv_self
  | readServerConfirm sid =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [realLocalStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte]
      exact realLocalToFn_pure_step hinv_self _
    · simp only [realLocalStepOuterNet, realFnStepOuterNet, h0, ↓reduceIte]
      cases hgs : st.proto.getServer sid with
      | none =>
        simp only [realLocalToFn, hgs]
        exact realLocalToFn_pure_step hinv_self _
      | some _ =>
        simp only [realLocalToFn, hgs, PMF.pure_map, extractBundle_fpakePoll_eq hinv_self.1 h0 sid]
        refine ⟨fun _ _ hm => by
          supp_cases hm
          exact hinv_self, ?_⟩
        cases st.pake.getRecord 0 sid <;> rfl
  | readClientConfirm sid =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [realLocalStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
      exact realLocalToFn_pure_step hinv_self _
    · simp only [realLocalStepOuterNet, realFnStepOuterNet, h1, ↓reduceIte]
      cases hgc : st.proto.getClient sid with
      | none =>
        simp only [realLocalToFn, hgc]
        exact realLocalToFn_pure_step hinv_self _
      | some r =>
        cases hss : r.salt.isSome
        · simp only [realLocalToFn, hgc, hss, Bool.false_eq_true, ↓reduceIte]
          exact realLocalToFn_pure_step hinv_self _
        · simp only [realLocalToFn, hgc, hss, ↓reduceIte, PMF.pure_map,
            extractBundle_fpakePoll_eq hinv_self.1 h1 sid]
          refine ⟨fun _ _ hm => by
            supp_cases hm
            exact hinv_self, ?_⟩
          cases st.pake.getRecord 1 sid <;> rfl
  | deliverServerConfirm sid tagS =>
    have h := realLocalStepOuterNet_deliverConfirm_toFn hinv_self 1 sid (st.proto.getClient sid)
      (fun r => r.salt.isSome && r.outcome.isNone)
      (fun r b => realLocalToFn_setClient st sid
        { r with outcome := some (if tagS = b.kcS then .key b.key else .abort) })
      (fun _ _ => hinv_self)
    dsimp only [realLocalStepOuterNet, realFnStepOuterNet]
    split_ifs at h ⊢ <;> try exact h
    cases hgc : st.proto.getClient sid <;> simp only [realLocalToFn, hgc] at h ⊢ <;> exact h
  | deliverClientConfirm sid tagC =>
    have h := realLocalStepOuterNet_deliverConfirm_toFn hinv_self 0 sid (st.proto.getServer sid)
      (fun r => r.outcome.isNone)
      (fun r b => realLocalToFn_setServer st sid
        { r with outcome := some (if tagC = b.kcC then .key b.key else .abort) })
      (fun _ _ => hinv_self)
    dsimp only [realLocalStepOuterNet, realFnStepOuterNet]
    split_ifs at h ⊢ <;> try exact h
    cases hgs : st.proto.getServer sid <;> simp only [realLocalToFn, hgs] at h ⊢ <;> exact h

private theorem realLocalStepSub_newKey_branch_toFn (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (rec : PAKEPartyRecord PAKEKeyBundle)
    (st : RealLocalState) (hinv : RealLocalFnInv κ C st)
    (hupd : ∀ b : PAKEKeyBundle,
      realLocalToFn { st with pake := st.pake.setRecord p sid { rec with key := some b } } =
      { realLocalToFn st with
        pake := Function.update (realLocalToFn st).pake
          (PAKESessionKey.mk p sid) (some { rec with key := some b }) })
    (fixed : Option PAKEKeyBundle) :
    let body : ProbComp (PAKEBackR × PAKEState PAKEKeyBundle) :=
      match fixed with
      | some b => pure (.keyDelivered (some ({ rec with key := some b }).toView),
          st.pake.setRecord p sid { rec with key := some b })
      | none => do
        let b ← sampleKeyBundle keyLen kcLen st.pake.secParam
        pure (.keyDelivered (some ({ rec with key := some b }).toView),
          st.pake.setRecord p sid { rec with key := some b })
    (∀ a st', (a, st') ∈ (body.eval.map fun (br, pake') =>
        ((.inr (.inr ⟨0, .inr br⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
          { st with pake := pake' })).support → RealLocalFnInv κ C st') ∧
    (body.eval.map fun (br, pake') =>
        ((.inr (.inr ⟨0, .inr br⟩) :
          RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
          { st with pake := pake' })).map (fun (a, st') => (a, realLocalToFn st')) =
      match fixed with
      | some b => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
            (some ({ rec with key := some b }).toView))⟩),
          { realLocalToFn st with
            pake := Function.update (realLocalToFn st).pake
              (PAKESessionKey.mk p sid) (some { rec with key := some b }) })
      | none => (sampleKeyBundle keyLen kcLen κ).eval.map fun b =>
          (.inr (.inr ⟨0, .inr (.keyDelivered
              (some ({ rec with key := some b }).toView))⟩),
            { realLocalToFn st with
              pake := Function.update (realLocalToFn st).pake
                (PAKESessionKey.mk p sid) (some { rec with key := some b }) }) := by
  obtain ⟨⟨hsecP, hscP, hccP, hsecK, hc0K, hc1K⟩, hndK⟩ := hinv
  cases fixed with
  | some b =>
    simp only [ProbComp.eval_pure, PMF.pure_map, hupd b]
    refine ⟨fun _ _ hm => ?_, trivial⟩
    supp_cases hm
    exact ⟨⟨hsecP, hscP, hccP, hsecK, hc0K, hc1K⟩, nodup_map_fst_upsertAssoc _ _ _ hndK⟩
  | none =>
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, hsecK]
    refine ⟨fun _ _ hm => ?_, ?_⟩
    · rw [PMF.mem_support_bind_iff] at hm
      rcases hm with ⟨b, _, hm⟩
      supp_cases hm
      exact ⟨⟨hsecP, hscP, hccP, hsecK, hc0K, hc1K⟩, nodup_map_fst_upsertAssoc _ _ _ hndK⟩
    · rw [← PMF.bind_pure_comp]
      congr 1
      funext b
      dsimp only [Function.comp_apply]
      rw [hupd b]

/-- `fpake.newKey` backdoor projection from `realLocalStepSub` to `realFnStepSub`. -/
private theorem realLocalStepSub_newKey_toFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (chosen? : Option PAKEKeyBundle)
    (st : RealLocalState) (hinv : RealLocalFnInv κ C st) :
    (∀ a st', (a, st') ∈ (realLocalStepSub outLen keyLen kcLen κ C 0
        (.inr (.newKey sid p chosen?)) st).support → RealLocalFnInv κ C st') ∧
    (realLocalStepSub outLen keyLen kcLen κ C 0 (.inr (.newKey sid p chosen?)) st).map
        (fun (a, st') => (a, realLocalToFn st')) =
      realFnStepSub outLen keyLen kcLen κ C 0 (.inr (.newKey sid p chosen?))
        (realLocalToFn st) := by
  simp only [realLocalStepSub, realFnStepSub, fpakeOnBackdoor]
  cases hrec : st.pake.getRecord p sid with
  | none =>
    simp only [realLocalToFn, hrec, ProbComp.eval_pure, PMF.pure_map]
    exact ⟨(realLocalToFn_pure_step hinv _).1, trivial⟩
  | some rec =>
    have hmem : PAKESessionKey.mk p sid ∈ st.pake.sessions.map Prod.fst :=
      List.mem_map_of_mem (f := Prod.fst) (List.mem_of_lookup_eq_some hrec)
    have hrec' : (realLocalToFn st).pake (PAKESessionKey.mk p sid) = some rec := hrec
    rw [hrec']
    dsimp only
    by_cases hsome : rec.key.isSome
    · simp only [hsome, ↓reduceIte, ProbComp.eval_pure, PMF.pure_map]
      exact ⟨(realLocalToFn_pure_step hinv _).1, trivial⟩
    · have hsomeF : rec.key.isSome = false := Bool.eq_false_iff.mpr hsome
      simp only [hsomeF, Bool.false_eq_true, ↓reduceIte]
      have hfpk : st.pake.freshPartnerKey p sid rec.password =
          (realLocalToFn st).freshPartnerKey C p sid rec.password := by
        dsimp only [PAKEState.freshPartnerKey, RealFnState.freshPartnerKey, realLocalToFn]
        rw [realLocalInv_pake_isCorrupt hinv.1 (partner p)]
        by_cases hp : partner p ∈ C
        · simp [hp]
        · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases st.pake.getRecord (partner p) sid <;> simp
      rw [hfpk]
      have hupd : ∀ b : PAKEKeyBundle,
          realLocalToFn { st with pake := st.pake.setRecord p sid { rec with key := some b } } =
          { realLocalToFn st with
            pake := Function.update (realLocalToFn st).pake
              (PAKESessionKey.mk p sid) (some { rec with key := some b }) } := fun b => by
        dsimp only [realLocalToFn]
        congr 1
        · funext k
          simp only [PAKEState.getRecord, PAKEState.setRecord, lookup_upsertAssoc,
            Function.update_apply]
        · exact map_fst_upsertAssoc_of_mem _ _ _ hmem
      have hbranch := realLocalStepSub_newKey_branch_toFn keyLen kcLen κ C sid p rec st hinv hupd
      cases hst : rec.status with
      | compromised =>
        cases chosen? with
        | some b => simpa only [hst] using hbranch (some b)
        | none => simpa only [hst] using hbranch none
      | interrupted => simpa only [hst] using hbranch none
      | fresh =>
        cases hfk : (realLocalToFn st).freshPartnerKey C p sid rec.password with
        | some b => simpa only [hst, hfk] using hbranch (some b)
        | none => simpa only [hst, hfk] using hbranch none

/-- Subroutine-port projection from `realLocalStepSub` to `realFnStepSub`. -/
private theorem realLocalStepSub_toFn (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (j : Fin 2) (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (st : RealLocalState) (hinv : RealLocalFnInv κ C st) :
    (∀ a st', (a, st') ∈ (realLocalStepSub outLen keyLen kcLen κ C j sq st).support →
      RealLocalFnInv κ C st') ∧
    (realLocalStepSub outLen keyLen kcLen κ C j sq st).map
        (fun (a, st') => (a, realLocalToFn st')) =
      realFnStepSub outLen keyLen kcLen κ C j sq (realLocalToFn st) := by
  have hinv_self := hinv
  obtain ⟨⟨hsecP, hscP, hccP, hsecK, hc0K, hc1K⟩, hndK⟩ := hinv
  fin_cases j
  · rcases sq with ⟨i, px⟩ | bq
    · simp only [realLocalStepSub, realFnStepSub, PMF.pure_map]
      exact ⟨fun _ _ hm => by
        supp_cases hm
        exact hinv_self, trivial⟩
    · cases bq with
      | listSessions =>
        simp only [realLocalStepSub, realFnStepSub, fpakeOnBackdoor, ProbComp.eval_pure,
          PMF.pure_map]
        refine ⟨fun _ _ hm => by
          supp_cases hm
          exact hinv_self, ?_⟩
        congr 1
        congr 1
        exact congrArg (fun l =>
            (Sum.inr (Sum.inr ⟨0, Sum.inr (PAKEBackR.sessionList l)⟩) :
              RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
          (Cslib.ForMathlib.List.filterMap_lookup_eq_map_of_nodup
            st.pake.sessions PAKEPartyRecord.toView hndK).symm
      | readSession sid p =>
        simp only [realLocalStepSub, realFnStepSub, fpakeOnBackdoor, ProbComp.eval_pure,
          PMF.pure_map]
        exact ⟨fun _ _ hm => by
          supp_cases hm
          exact hinv_self, rfl⟩
      | testPwd sid p rwGuess =>
        simp only [realLocalStepSub, realFnStepSub, fpakeOnBackdoor, ProbComp.eval_pure,
          PMF.pure_map]
        cases hrec : st.pake.getRecord p sid with
        | none =>
          simp only [realLocalToFn, hrec]
          exact ⟨fun _ _ hm => by
            supp_cases hm
            exact hinv_self, trivial⟩
        | some rec =>
          have hmem : PAKESessionKey.mk p sid ∈ st.pake.sessions.map Prod.fst :=
            List.mem_map_of_mem (f := Prod.fst) (List.mem_of_lookup_eq_some hrec)
          by_cases hfr : (rec.status == .fresh && rec.key.isNone) = true
          · simp only [realLocalToFn, hrec, hfr, ↓reduceIte]
            refine ⟨fun _ _ hm => ?_, ?_⟩
            · supp_cases hm
              exact ⟨⟨hsecP, hscP, hccP, hsecK, hc0K, hc1K⟩,
                nodup_map_fst_upsertAssoc _ _ _ hndK⟩
            · congr 1
              congr 1
              congr 1
              · funext k
                simp only [PAKEState.getRecord, PAKEState.setRecord, lookup_upsertAssoc,
                  Function.update_apply]
              · exact map_fst_upsertAssoc_of_mem _ _ _ hmem
          · have hfrF : (rec.status == .fresh && rec.key.isNone) = false :=
              Bool.eq_false_iff.mpr hfr
            simp only [realLocalToFn, hrec, hfrF, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun _ _ hm => by
              supp_cases hm
              exact hinv_self, trivial⟩
      | newKey sid p chosen? =>
        exact realLocalStepSub_newKey_toFn outLen keyLen kcLen κ C sid p chosen? st hinv_self
  · have hro_wrap : ∀ (hq : PAKEtoAPAKEHashQuery)
        (mk : List Bool → RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR),
        (∀ a st', (a, st') ∈ ((memoize (fun _ => BitString.uniformList (outLen κ)) hq st.ro).map
            fun (v, ro') => (mk v, { st with ro := ro' })).support → RealLocalFnInv κ C st') ∧
        ((memoize (fun _ => BitString.uniformList (outLen κ)) hq st.ro).map
            fun (v, ro') => (mk v, { st with ro := ro' })).map
            (fun (a, st') => (a, realLocalToFn st')) =
          (RandomOracle.answer (fun _ => BitString.uniformList (outLen κ)) hq
              (realLocalToFn st).ro).map fun (v, ro') =>
            (mk v, { realLocalToFn st with ro := ro' }) := by
      intro hq mk
      rw [PMF.map_comp]
      refine ⟨fun _ _ hm => ?_, memoize_map_toFn outLen κ hq st.ro _ _ fun _ _ => rfl⟩
      rw [PMF.mem_support_map_iff] at hm
      rcases hm with ⟨⟨v, ro'⟩, _, heq⟩
      cases heq
      exact hinv_self
    rcases sq with ⟨i, hq⟩ | hq
    · by_cases hi : i ∈ C
      · simpa only [realLocalStepSub, realFnStepSub, hi, ↓reduceIte] using
          hro_wrap hq (fun v => .inr (.inr ⟨1, .inl (some v)⟩))
      · simp only [realLocalStepSub, realFnStepSub, hi, ↓reduceIte, PMF.pure_map]
        exact ⟨fun _ _ hm => by
          supp_cases hm
          exact hinv_self, trivial⟩
    · simpa only [realLocalStepSub, realFnStepSub] using
        hro_wrap hq (fun v => .inr (.inr ⟨1, .inr v⟩))

/-- Exact `0`-error equivalence between `realLocalStep false` and `realFnStep`. -/
theorem eval_realLocal_eq_realFn (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith (realLocalStep false saltLen outLen keyLen kcLen κ C)
      (Z κ z) (realLocalInit κ C)).map Prod.fst =
    (ProbOracleComp.runWith (realFnStep saltLen outLen keyLen kcLen κ C)
      (Z κ z) realFnInit).map Prod.fst := by
  have hstep : ∀ q st, RealLocalFnInv κ C st →
      (∀ a st', (a, st') ∈ (realLocalStep false saltLen outLen keyLen kcLen κ C q st).support →
        RealLocalFnInv κ C st') ∧
      (realLocalStep false saltLen outLen keyLen kcLen κ C q st).map
          (fun (a, st') => (a, realLocalToFn st')) =
        realFnStep saltLen outLen keyLen kcLen κ C q (realLocalToFn st) := by
    intro q st hinv
    rcases q with ⟨i, x⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
    · exact realLocalStepParty_toFn saltLen outLen κ C i x st hinv
    · simp only [realLocalStep, realFnStep, PMF.pure_map]
      exact ⟨fun _ _ hm => by
        supp_cases hm
        exact hinv, trivial⟩
    · exact realLocalStepOuterNet_toFn outLen κ C nq st hinv
    · exact realLocalStepSub_toFn outLen keyLen kcLen κ C j sq st hinv
  have hinit : realLocalToFn (realLocalInit κ C) = realFnInit := rfl
  rw [← hinit]
  exact ProbOracleComp.runWith_map_fst_of_invariant
    (realLocalStep false saltLen outLen keyLen kcLen κ C)
    (realFnStep saltLen outLen keyLen kcLen κ C)
    realLocalToFn (RealLocalFnInv κ C)
    (fun q st h => (hstep q st h).1)
    (fun q st h => (hstep q st h).2)
    (Z κ z) (realLocalInit κ C)
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, List.nodup_nil⟩

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
