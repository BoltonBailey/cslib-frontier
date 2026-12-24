/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealEagerBase
public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalRealMidBase
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 2 (Part B1): Ghost Ideal Game `G₂` and Probabilistic Relation `g2Relate`

This module defines the ghost ideal game (`GhostState`, `ghostInit`, `ghostStep`) whose `.e`
projection evolves identically to `idealEagerStep` (`eval_ghost_eq_idealEager`), together with:
1. the probabilistic deferred-sampling relation `g2Relate : GhostState → PMF MidState` (via
   `samplePendingRO` and `sampleSessionExtras`),
2. the good-state ghost invariant `GhostInv` (holding whenever `saltBad = false`),
3. exact PMF pull/swap lemmas for `samplePendingRO`, `sampleSessionExtras`, and `sampleKeyBundle`.

Together with `Cslib.ProbOracleComp.closeTo_runWith_simulation_untilBad`, this provides the
foundational Hop 2a state, invariant, and deferred-sampling relation consumed by the Hop 2b
assembly (`LocalIdealGhost.lean`, `Realize.lean`), which couples `G₂` to `G₁` (`midStep false`)
until `saltBad` and bounds the bad-event probability for `pakeToApakeStaticProtocol` vs
`fapakeStaticUniform`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.GhostState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostInit`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostEvalRO`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep`: ghost ideal game state and handler.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.GhostInv`: structural invariant on `GhostState` while
  `saltBad = false`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.samplePendingRO`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.sampleSessionExtras`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.buildMidState`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate`: deferred-sampling relation from `GhostState`
  to `MidState`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostEvalRO_of_not_exposed`: uncached non-exposed
  `ghostEvalRO` simplification.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.eval_ghost_eq_idealEager`: exact `0`-error projection
  from `ghostStep` to `idealEagerStep`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_saltBad_monotone`: monotonicity of `saltBad`
  under `ghostStep`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_init`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_det`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.buildMidState_regPw`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.buildMidState_bad_eq`: structural and deterministic
  commutation lemmas for `buildMidState` and `g2Relate`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open scoped ENNReal
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Ghost ideal game state and handler (`G₂`) -/

/-- Ghost ideal state augmenting `EagerIdealState` with bookkeeping for deferred honest RO draws,
active session bundles, and bad-event detectors. Its `.e` component evolves identically to
`idealEagerStep`. -/
structure GhostState : Type where
  /-- Underlying eager ideal state (evolves identically to `idealEagerStep`). -/
  e : EagerIdealState
  /-- Already-sampled honest RO entries (from `storePwdFile` when `0 ∈ C`). -/
  fixedRO : PAKEtoAPAKEHashQuery → Option (List Bool)
  /-- Exact list of all currently honest-only RO keys (matches `MidState.honestROKeys`). -/
  honestKeys : List PAKEtoAPAKEHashQuery
  /-- Distinct session IDs that have completed at least one `fpake.newKey`. -/
  activeSids : List PAKESessionId
  /-- Monotone flag latched when `storePwdFile` samples a salt already in `allROSalts`. -/
  saltBad : Bool
  /-- Monotone flag latched when a fresh `evalEagerRO` or `0 ∈ C` `storePwdFile` output collides
  with existing `knownROOutputs`. -/
  eagerROColl : Bool
  /-- Monotone flag latched when a fresh `evalEagerRO` draw matches a recorded blind guess. -/
  eagerBlindHit : Bool
  /-- Monotone flag latched when a fresh `newKey` draw matches a recorded early confirmation tag. -/
  eagerTagHit : Bool
  /-- Recorded `(hq, rwGuess)` pairs from blind `testPwd` queries. -/
  blindGuesses : List (PAKEtoAPAKEHashQuery × List Bool)
  /-- Recorded `(sid, tagS)` pairs from rejected non-compromised `deliverServerConfirm` calls. -/
  blindTagS : List (PAKESessionId × List Bool)
  /-- Recorded `(sid, tagC)` pairs from rejected non-compromised `deliverClientConfirm` calls. -/
  blindTagC : List (PAKESessionId × List Bool)

/-- Initial state of the ghost ideal game `G₂`. -/
@[expose] def ghostInit : GhostState :=
  { e := eagerIdealInit
    fixedRO := fun _ => none
    honestKeys := []
    activeSids := []
    saltBad := false
    eagerROColl := false
    eagerBlindHit := false
    eagerTagHit := false
    blindGuesses := []
    blindTagS := []
    blindTagC := [] }

/-- All salts appearing in `e.roCache` or `honestKeys` (matches `MidState.allROSalts`). -/
@[expose] def GhostState.allROSalts (g : GhostState) : List (List Bool) :=
  g.e.roCache.map (fun x => x.1.salt) ++ g.honestKeys.map PAKEtoAPAKEHashQuery.salt

/-- Honest RO keys whose output has not yet been sampled (`fixedRO q = none`). -/
@[expose] def GhostState.pendingRO (g : GhostState) : List PAKEtoAPAKEHashQuery :=
  g.honestKeys.filter fun q => (g.fixedRO q).isNone

/-- All RO outputs already sampled in `G₂` (`e.roCache` plus `fixedRO`). -/
@[expose] def GhostState.knownROOutputs (g : GhostState) : List (List Bool) :=
  g.e.roCache.map Prod.snd ++ g.honestKeys.filterMap g.fixedRO

/-- Registered password of `uid` in `g.e.files`. -/
@[expose] def GhostState.regPw (g : GhostState) (uid : APAKEUserId) : Option (List Bool) :=
  (g.e.files uid).map Prod.fst

/-- Client password recorded in `g.e.fSessions (1, sid)`. -/
@[expose] def GhostState.clientPw (g : GhostState) (sid : PAKESessionId) : Option (List Bool) :=
  (g.e.fSessions (PAKESessionKey.mk 1 sid)).bind APAKESessionRecord.password

/-- Whether `sid` is an honest fresh matching session pair with both `fpake` bundles present. -/
@[expose] def GhostState.isFreshMatch (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) : Bool :=
  if (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C then false
  else match g.e.simServers sid, g.e.simClients sid, g.clientPw sid with
    | some sv, some cl, some pw =>
      decide (sv.pakeStatus = .fresh ∧ sv.pakeBundle.isSome ∧
        cl.pakeStatus = .fresh ∧ cl.pakeBundle.isSome ∧
        sv.uid = cl.uid ∧ sv.salt = cl.salt ∧ g.regPw sv.uid = some pw)
    | _, _, _ => false

/-- Ideal server-confirmation acceptance check expressed on `GhostState`. -/
@[expose] def GhostState.idealAcceptServerConfirm (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (cl : SimClientRec) (b₁ : PAKEKeyBundle) (tagS : List Bool) : Bool :=
  match cl.pakeStatus with
  | .compromised => decide (tagS = b₁.kcS)
  | .interrupted => false
  | .fresh =>
    if (0 : Fin 2) ∈ C then false
    else match g.e.simServers sid, g.clientPw sid with
      | some sv, some pw =>
        match sv.pakeBundle with
        | some b₀ =>
          decide (sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧ sv.salt = cl.salt ∧
            g.regPw sv.uid = some pw ∧ tagS = b₀.kcS)
        | none => false
      | _, _ => false

/-- Ideal client-confirmation acceptance check expressed on `GhostState`. -/
@[expose] def GhostState.idealAcceptClientConfirm (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (sv : SimServerRec) (b₀ : PAKEKeyBundle) (tagC : List Bool) : Bool :=
  match sv.pakeStatus with
  | .compromised => decide (tagC = b₀.kcC)
  | .interrupted => false
  | .fresh =>
    if (1 : Fin 2) ∈ C then false
    else match g.e.simClients sid, g.clientPw sid with
      | some cl, some pw =>
        match cl.pakeBundle with
        | some b₁ =>
          decide (cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧ cl.salt = sv.salt ∧
            g.regPw sv.uid = some pw ∧ tagC = b₁.kcC)
        | none => false
      | _, _ => false

/-- Adversary RO evaluation in the ghost game `G₂`. Its `.e` component matches `evalEagerRO`. -/
@[expose] noncomputable def ghostEvalRO (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) : PMF (List Bool × GhostState) :=
  match g.e.roCache.lookup hq with
  | some v => PMF.pure (v, g)
  | none =>
    let exposedRw? : Option (List Bool) :=
      if (0 : Fin 2) ∈ C then
        match g.e.files hq.uid with
        | some (pwReg, sf) => if sf.salt = hq.salt ∧ hq.pw = pwReg then some sf.rw else none
        | none => none
      else none
    match exposedRw? with
    | some rw =>
      PMF.pure (rw,
        { g with
          e := { g.e with roCache := (hq, rw) :: g.e.roCache }
          fixedRO := Function.update g.fixedRO hq none
          honestKeys := g.honestKeys.filter (· != hq) })
    | none =>
      (BitString.uniformList (outLen κ)).map fun v =>
        (v,
          { g with
            e := { g.e with roCache := (hq, v) :: g.e.roCache }
            fixedRO := Function.update g.fixedRO hq none
            honestKeys := g.honestKeys.filter (· != hq)
            eagerROColl := g.eagerROColl || decide (v ∈ g.knownROOutputs)
            eagerBlindHit := g.eagerBlindHit ||
              g.blindGuesses.any (fun p => p.1 == hq && p.2 == v) })

/-- On an uncached query not matching an exposed `0 ∈ C` password file, `ghostEvalRO` samples a
fresh uniform `outLen κ`-bit output. -/
theorem ghostEvalRO_of_not_exposed (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (ha : g.e.roCache.lookup hq = none)
    (hnf : ¬((0 : Fin 2) ∈ C ∧ ∃ pwReg sf, g.e.files hq.uid = some (pwReg, sf) ∧
      sf.salt = hq.salt ∧ hq.pw = pwReg)) :
    ghostEvalRO outLen κ C hq g =
      (BitString.uniformList (outLen κ)).map fun v =>
        (v,
          { g with
            e := { g.e with roCache := (hq, v) :: g.e.roCache }
            fixedRO := Function.update g.fixedRO hq none
            honestKeys := g.honestKeys.filter (· != hq)
            eagerROColl := g.eagerROColl || decide (v ∈ g.knownROOutputs)
            eagerBlindHit := g.eagerBlindHit ||
              g.blindGuesses.any (fun p => p.1 == hq && p.2 == v) }) := by
  dsimp only [ghostEvalRO]
  rw [ha]
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [h0, ↓reduceIte]
    rcases hgf : g.e.files hq.uid with _ | ⟨pwReg, sf⟩
    · rfl
    · have hne : ¬(sf.salt = hq.salt ∧ hq.pw = pwReg) := fun h =>
        hnf ⟨h0, pwReg, sf, hgf, h.1, h.2⟩
      simp [hne]
  · simp [h0]

/-- Single-step `PMF` handler of the ghost ideal game `G₂`. Its `.e` projection is identical to
`idealEagerStep`. -/
@[expose] noncomputable def ghostStep (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (g : GhostState) : PMF (PAKEtoAPAKELocalExecSpec q × GhostState) :=
  match q with
  | .inl (i, x) =>
    if i ∈ C then PMF.pure (none, g)
    else match x with
      | .storePwdFile uid pw =>
        match g.e.files uid with
        | some _ => PMF.pure (none, g)
        | none =>
          (BitString.uniformList (saltLen κ)).bind fun salt =>
            let hq : PAKEtoAPAKEHashQuery := { uid := uid, salt := salt, pw := pw }
            let saltHit := decide (salt ∈ g.allROSalts)
            let known := (g.e.roCache.lookup hq).isSome || decide (hq ∈ g.honestKeys)
            (BitString.uniformList (outLen κ)).map fun rw =>
              let e' := { g.e with
                files := Function.update g.e.files uid (some (pw, { salt := salt, rw := rw })) }
              let addH := !known
              let addFixed := addH && decide ((0 : Fin 2) ∈ C)
              (none,
                { g with
                  e := e'
                  fixedRO := if addFixed then Function.update g.fixedRO hq (some rw) else g.fixedRO
                  honestKeys := if addH then hq :: g.honestKeys else g.honestKeys
                  saltBad := g.saltBad || saltHit
                  eagerROColl := g.eagerROColl ||
                    (addFixed && decide (rw ∈ g.knownROOutputs)) })
      | .compromiseFile _ => PMF.pure (none, g)
      | .serverSession sid uid =>
        if i = 0 then
          match g.e.files uid, g.e.fSessions (PAKESessionKey.mk 0 sid) with
          | some (_, sf), none =>
            let k : PAKESessionKey := PAKESessionKey.mk 0 sid
            let e' : EagerIdealState :=
              { g.e with
                fSessions := Function.update g.e.fSessions k (some { uid := uid, password := none })
                simServers := Function.update g.e.simServers sid
                  (some { uid := uid, salt := sf.salt })
                pakeOrder := if k ∈ g.e.pakeOrder then g.e.pakeOrder else g.e.pakeOrder ++ [k] }
            PMF.pure (none, { g with e := e' })
          | _, _ => PMF.pure (none, g)
        else PMF.pure (none, g)
      | .clientSession sid uid pw =>
        if i = 1 then
          match g.e.fSessions (PAKESessionKey.mk 1 sid) with
          | none =>
            PMF.pure (none,
              { g with e := { g.e with
                  fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
                    (some { uid := uid, password := some pw }) } })
          | some _ => PMF.pure (none, g)
        else PMF.pure (none, g)
      | .poll sid =>
        PMF.pure ((g.e.fSessions (PAKESessionKey.mk i sid)).bind APAKESessionRecord.outcome, g)
  | .inr (.inl _) => PMF.pure (.inl none, g)
  | .inr (.inr (.outer nq)) =>
    match nq with
    | .readPwdFile uid =>
      if (0 : Fin 2) ∈ C then
        PMF.pure (.inr (.inl (.pwdFile ((g.e.files uid).map fun x => (x.2.salt, x.2.rw)))), g)
      else PMF.pure (.inr (.inl (.pwdFile none)), g)
    | .readServerSalt sid =>
      if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.serverSalt none)), g)
      else PMF.pure
        (.inr (.inl (.serverSalt ((g.e.simServers sid).map fun r => (r.uid, r.salt)))), g)
    | .deliverSalt sid salt =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), g)
      else match g.e.simClients sid with
        | some _ => PMF.pure (.inr (.inl (.ack false)), g)
        | none =>
          match g.e.fSessions (PAKESessionKey.mk 1 sid) with
          | some rec =>
            let r : SimClientRec := { uid := rec.uid, salt := salt }
            let k : PAKESessionKey := PAKESessionKey.mk 1 sid
            let hq : PAKEtoAPAKEHashQuery :=
              { uid := rec.uid, salt := salt, pw := rec.password.getD [] }
            let known := (g.e.roCache.lookup hq).isSome || decide (hq ∈ g.honestKeys)
            let e' : EagerIdealState :=
              { g.e with
                simClients := Function.update g.e.simClients sid (some r)
                pakeOrder := if k ∈ g.e.pakeOrder then g.e.pakeOrder else g.e.pakeOrder ++ [k] }
            PMF.pure (.inr (.inl (.ack true)),
              { g with
                e := e'
                honestKeys := if !known then hq :: g.honestKeys else g.honestKeys })
          | none => PMF.pure (.inr (.inl (.ack false)), g)
    | .readServerConfirm sid =>
      if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), g)
      else PMF.pure
        (.inr (.inl (.confirmTag ((g.e.simServers sid).bind fun r =>
          r.pakeBundle.map PAKEKeyBundle.kcS))), g)
    | .readClientConfirm sid =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.confirmTag none)), g)
      else PMF.pure
        (.inr (.inl (.confirmTag ((g.e.simClients sid).bind fun r =>
          r.pakeBundle.map PAKEKeyBundle.kcC))), g)
    | .deliverServerConfirm sid tagS =>
      if (1 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), g)
      else match g.e.simClients sid with
        | none => PMF.pure (.inr (.inl (.ack false)), g)
        | some cl =>
          if cl.confirmed then PMF.pure (.inr (.inl (.ack false)), g)
          else match cl.pakeBundle with
            | none => PMF.pure (.inr (.inl (.ack false)), g)
            | some b₁ =>
              let eMarked := { g.e with simClients := (Function.update g.e.simClients sid
                (some { cl with confirmed := true })) }
              let recordTag : Bool :=
                cl.pakeStatus != .compromised && !g.idealAcceptServerConfirm C sid cl b₁ tagS
              let tagS' := if recordTag then (sid, tagS) :: g.blindTagS else g.blindTagS
              let nextE : PMF EagerIdealState :=
                match cl.pakeStatus with
                | .compromised =>
                  if tagS = b₁.kcS then eMarked.applyNewKey keyLen κ C sid 1 (some b₁.key)
                  else PMF.pure (eMarked.applyAbort sid 1)
                | .interrupted => PMF.pure (eMarked.applyAbort sid 1)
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
                  if accept then eMarked.applyNewKey keyLen κ C sid 1 none
                  else PMF.pure (eMarked.applyAbort sid 1)
              nextE.map fun e' => (.inr (.inl (.ack true)), { g with e := e', blindTagS := tagS' })
    | .deliverClientConfirm sid tagC =>
      if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inl (.ack false)), g)
      else match g.e.simServers sid with
        | none => PMF.pure (.inr (.inl (.ack false)), g)
        | some sv =>
          if sv.confirmed then PMF.pure (.inr (.inl (.ack false)), g)
          else match sv.pakeBundle with
            | none => PMF.pure (.inr (.inl (.ack false)), g)
            | some b₀ =>
              let eMarked := { g.e with simServers := (Function.update g.e.simServers sid
                (some { sv with confirmed := true })) }
              let recordTag : Bool :=
                sv.pakeStatus != .compromised && !g.idealAcceptClientConfirm C sid sv b₀ tagC
              let tagC' := if recordTag then (sid, tagC) :: g.blindTagC else g.blindTagC
              let nextE : PMF EagerIdealState :=
                match sv.pakeStatus with
                | .compromised =>
                  if tagC = b₀.kcC then eMarked.applyNewKey keyLen κ C sid 0 (some b₀.key)
                  else PMF.pure (eMarked.applyAbort sid 0)
                | .interrupted => PMF.pure (eMarked.applyAbort sid 0)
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
                  if accept then eMarked.applyNewKey keyLen κ C sid 0 none
                  else PMF.pure (eMarked.applyAbort sid 0)
              nextE.map fun e' => (.inr (.inl (.ack true)), { g with e := e', blindTagC := tagC' })
  | .inr (.inr (.sub j sq)) =>
    match j, sq with
    | 0, .inl _ => PMF.pure (.inr (.inr ⟨0, .inl none⟩), g)
    | 0, .inr bq =>
      match bq with
      | .listSessions =>
        PMF.pure (.inr (.inr ⟨0, .inr (.sessionList (g.e.pakeOrder.map fun k =>
          (k, g.e.pakeViewOf k)))⟩), g)
      | .readSession sid p =>
        let view? :=
          if p = 0 then
            if (0 : Fin 2) ∈ C then none
            else (g.e.simServers sid).map fun r =>
              { status := r.pakeStatus, completed := r.pakeBundle.isSome }
          else
            (g.e.simClients sid).map fun r =>
              { status := r.pakeStatus, completed := r.pakeBundle.isSome }
        PMF.pure (.inr (.inr ⟨0, .inr (.sessionView view?)⟩), g)
      | .testPwd sid p rwGuess =>
        if p = 0 then
          if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), g)
          else match g.e.simServers sid with
            | none => PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), g)
            | some sv =>
              if sv.pakeStatus == .fresh && sv.pakeBundle.isNone then
                let hq₀ : PAKEtoAPAKEHashQuery :=
                  { uid := sv.uid, salt := sv.salt, pw := (g.regPw sv.uid).getD [] }
                let bg' :=
                  if (g.e.roCache.lookup hq₀).isNone then (hq₀, rwGuess) :: g.blindGuesses
                  else g.blindGuesses
                match findHashPreimage sv.uid sv.salt rwGuess g.e.roCache with
                | some pwGuess =>
                  let (ok, e₁) := g.e.applyTestPwd sid 0 pwGuess
                  let st : PAKEStatus := if ok then .compromised else .interrupted
                  PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
                    { g with
                      e := { e₁ with simServers := (Function.update e₁.simServers sid
                        (some { sv with pakeStatus := st })) }
                      blindGuesses := bg' })
                | none =>
                  PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩),
                    { g with
                      e := { g.e with simServers := (Function.update g.e.simServers sid
                        (some { sv with pakeStatus := .interrupted })) }
                      blindGuesses := bg' })
              else PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), g)
        else
          match g.e.simClients sid with
          | none => PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), g)
          | some cl =>
            if cl.pakeStatus == .fresh && cl.pakeBundle.isNone then
              let pw₁ := (g.clientPw sid).getD []
              let hq₁ : PAKEtoAPAKEHashQuery := { uid := cl.uid, salt := cl.salt, pw := pw₁ }
              let isExposedFile : Bool :=
                if (0 : Fin 2) ∈ C then
                  match g.e.files cl.uid with
                  | some (pwReg, sf) => decide (sf.salt = cl.salt ∧ pwReg = pw₁)
                  | none => false
                else false
              let bg' :=
                if (g.e.roCache.lookup hq₁).isNone && !isExposedFile then
                  (hq₁, rwGuess) :: g.blindGuesses
                else g.blindGuesses
              let useImpersonate : Bool :=
                if (0 : Fin 2) ∈ C then
                  match g.e.files cl.uid with
                  | some (_, sf) => sf.salt == cl.salt && sf.rw == rwGuess
                  | none => false
                else false
              if useImpersonate then
                let (ok, e₁) := g.e.applyImpersonate C sid cl.uid
                let st : PAKEStatus := if ok then .compromised else .interrupted
                PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
                  { g with
                    e := { e₁ with simClients := (Function.update e₁.simClients sid
                      (some { cl with pakeStatus := st })) }
                    blindGuesses := bg' })
              else
                match findHashPreimage cl.uid cl.salt rwGuess g.e.roCache with
                | some pwGuess =>
                  let (ok, e₁) := g.e.applyTestPwd sid 1 pwGuess
                  let st : PAKEStatus := if ok then .compromised else .interrupted
                  PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩),
                    { g with
                      e := { e₁ with simClients := (Function.update e₁.simClients sid
                        (some { cl with pakeStatus := st })) }
                      blindGuesses := bg' })
                | none =>
                  PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩),
                    { g with
                      e := { g.e with simClients := (Function.update g.e.simClients sid
                        (some { cl with pakeStatus := .interrupted })) }
                      blindGuesses := bg' })
            else PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), g)
      | .newKey sid p chosen? =>
        if p = 0 then
          if (0 : Fin 2) ∈ C then PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), g)
          else match g.e.simServers sid with
            | none => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), g)
            | some sv =>
              if sv.pakeBundle.isSome then
                PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
                  (some { status := sv.pakeStatus, completed := true }))⟩), g)
              else
                let sids' := if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids
                let drawB : PMF PAKEKeyBundle := match sv.pakeStatus, chosen? with
                  | .compromised, some c => PMF.pure c
                  | _, _ => (sampleKeyBundle keyLen kcLen κ).eval
                drawB.map fun b =>
                  let hitTag :=
                    (sv.pakeStatus != .compromised) &&
                      g.blindTagS.any (fun p => p.1 == sid && p.2 == b.kcS)
                  (.inr (.inr ⟨0, .inr (.keyDelivered
                    (some { status := sv.pakeStatus, completed := true }))⟩),
                   { g with
                     e := { g.e with simServers := (Function.update g.e.simServers sid
                       (some { sv with pakeBundle := some b })) }
                     activeSids := sids'
                     eagerTagHit := g.eagerTagHit || hitTag })
        else
          match g.e.simClients sid with
          | none => PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered none)⟩), g)
          | some cl =>
            if cl.pakeBundle.isSome then
              PMF.pure (.inr (.inr ⟨0, .inr (.keyDelivered
                (some { status := cl.pakeStatus, completed := true }))⟩), g)
            else
              let sids' := if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids
              let drawB : PMF PAKEKeyBundle := match cl.pakeStatus, chosen? with
                | .compromised, some c => PMF.pure c
                | _, _ => (sampleKeyBundle keyLen kcLen κ).eval
              drawB.map fun b =>
                let hitTag :=
                  (cl.pakeStatus != .compromised) &&
                    g.blindTagC.any (fun p => p.1 == sid && p.2 == b.kcC)
                (.inr (.inr ⟨0, .inr (.keyDelivered
                  (some { status := cl.pakeStatus, completed := true }))⟩),
                 { g with
                   e := { g.e with simClients := (Function.update g.e.simClients sid
                     (some { cl with pakeBundle := some b })) }
                   activeSids := sids'
                   eagerTagHit := g.eagerTagHit || hitTag })
    | 1, .inl (i, hq) =>
      if i ∈ C then
        (ghostEvalRO outLen κ C hq g).map fun (v, g') => (.inr (.inr ⟨1, .inl (some v)⟩), g')
      else PMF.pure (.inr (.inr ⟨1, .inl none⟩), g)
    | 1, .inr hq =>
      (ghostEvalRO outLen κ C hq g).map fun (v, g') => (.inr (.inr ⟨1, .inr v⟩), g')

/-! ### 2. Exact `0`-error projection from `G₂` to `idealEagerStep` -/

private theorem ghostEvalRO_map_e (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) :
    (ghostEvalRO outLen κ C hq g).map (Prod.map id GhostState.e) =
      evalEagerRO outLen κ C hq g.e := by
  dsimp only [ghostEvalRO, evalEagerRO]
  cases g.e.roCache.lookup hq with
  | some _ => simp [PMF.pure_map]
  | none =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp only [h0, ↓reduceIte]
      cases g.e.files hq.uid with
      | none => simp [pmf_norm]
      | some x => by_cases hs : x.2.salt = hq.salt <;> by_cases hp : hq.pw = x.1 <;>
          simp [hs, hp, pmf_norm]
    · simp [h0, pmf_norm]

private theorem map_ite_pure {β : Type} (p : Prop) [Decidable p] (r : β)
    (g₁ : GhostState) (e₁ : EagerIdealState) (hg₁ : g₁.e = e₁)
    (fG : PMF (β × GhostState)) (fE : PMF (β × EagerIdealState))
    (hf : fG.map (Prod.map id GhostState.e) = fE) :
    (if p then PMF.pure (r, g₁) else fG).map (Prod.map id GhostState.e) =
      if p then PMF.pure (r, e₁) else fE := by
  by_cases hp : p <;> simp [hp, PMF.pure_map, hg₁, hf]

private theorem map_ite_pure_pos {β : Type} (p : Prop) [Decidable p] (r : β) (g : GhostState)
    (fG : PMF (β × GhostState)) (fE : PMF (β × EagerIdealState))
    (hf : fG.map (Prod.map id GhostState.e) = fE) :
    (if p then fG else PMF.pure (r, g)).map (Prod.map id GhostState.e) =
      if p then fE else PMF.pure (r, g.e) := by
  by_cases hp : p <;> simp [hp, PMF.pure_map, hf]

private theorem map_confirm_eq {α : Type} (st : PAKEStatus) (c₁ : Prop) [Decidable c₁] (c₂ : Bool)
    (μ₁ μ₂ : PMF EagerIdealState) (eAbort : EagerIdealState) (r : α)
    (mkG : EagerIdealState → GhostState) (hmk : ∀ e', (mkG e').e = e') :
    ((match st with
      | .compromised => if c₁ then μ₁ else PMF.pure eAbort
      | .interrupted => PMF.pure eAbort
      | .fresh => if c₂ then μ₂ else PMF.pure eAbort).map fun e' => (r, mkG e')).map
      (Prod.map id GhostState.e) =
    match st with
    | .compromised => if c₁ then μ₁.map (r, ·) else PMF.pure (r, eAbort)
    | .interrupted => PMF.pure (r, eAbort)
    | .fresh => if c₂ then μ₂.map (r, ·) else PMF.pure (r, eAbort) := by
  cases st with
  | compromised => by_cases hc : c₁ <;> simp [hc, pmf_norm, hmk]
  | interrupted => simp [pmf_norm, hmk]
  | fresh => cases c₂ <;> simp [pmf_norm, hmk]

private theorem map_ghostEvalRO_wrap {β : Type} (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (wrap : List Bool → β) :
    ((ghostEvalRO outLen κ C hq g).map fun x => (wrap x.1, x.2)).map
        (Prod.map id GhostState.e) =
      (evalEagerRO outLen κ C hq g.e).map fun x => (wrap x.1, x.2) := by
  simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq] using
    congrArg (PMF.map fun x => (wrap x.1, x.2)) (ghostEvalRO_map_e outLen κ C hq g)

/-- Exact `0`-error equality between the output distribution of `G₂` (`ghostStep`) and
`idealEagerStep`. -/
theorem eval_ghost_eq_idealEager (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C)
      (Z κ z) ghostInit).map Prod.fst =
      (ProbOracleComp.runWith (idealEagerStep saltLen outLen keyLen kcLen κ C)
        (Z κ z) eagerIdealInit).map Prod.fst := by
  simpa only [PMF.map_comp, Function.comp_def, Prod.map, id_eq, ghostInit] using
    congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_map_state
      (ghostStep saltLen outLen keyLen kcLen κ C) (idealEagerStep saltLen outLen keyLen kcLen κ C)
      GhostState.e (fun q g => by
        rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
        · dsimp only [ghostStep, idealEagerStep]
          refine map_ite_pure (i ∈ C) none g g.e rfl _ _ ?_
          cases x with
          | storePwdFile uid pw =>
            dsimp only
            cases g.e.files uid with | some _ => simp [PMF.pure_map] | none =>
            simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map]
            rfl
          | compromiseFile _ | poll _ => simp [PMF.pure_map]
          | serverSession sid uid =>
            refine map_ite_pure_pos (i = 0) none g _ _ ?_
            cases g.e.files uid <;> cases g.e.fSessions ⟨0, sid⟩ <;> simp [PMF.pure_map]
          | clientSession sid uid pw =>
            refine map_ite_pure_pos (i = 1) none g _ _ ?_
            cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> simp [PMF.pure_map]
        · simp [ghostStep, idealEagerStep, PMF.pure_map]
        · dsimp only [ghostStep, idealEagerStep]
          cases nq with
          | readPwdFile _ | readServerSalt _ | readServerConfirm _ =>
            by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0, PMF.pure_map]
          | readClientConfirm _ =>
            by_cases h1 : (1 : Fin 2) ∈ C <;> simp [h1, PMF.pure_map]
          | deliverSalt sid salt =>
            refine map_ite_pure ((1 : Fin 2) ∈ C) _ g g.e rfl _ _ ?_
            cases g.e.simClients sid with | some _ => simp [PMF.pure_map] | none =>
            cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> simp [PMF.pure_map]
          | deliverServerConfirm sid tagS =>
            refine map_ite_pure ((1 : Fin 2) ∈ C) _ g g.e rfl _ _ ?_
            cases g.e.simClients sid with | none => simp [PMF.pure_map] | some cl =>
            refine map_ite_pure (cl.confirmed = true) _ g g.e rfl _ _ ?_
            cases cl.pakeBundle with | none => simp [PMF.pure_map] | some _ =>
            exact map_confirm_eq cl.pakeStatus _ _ _ _ _ _ _ fun _ => rfl
          | deliverClientConfirm sid tagC =>
            refine map_ite_pure ((0 : Fin 2) ∈ C) _ g g.e rfl _ _ ?_
            cases g.e.simServers sid with | none => simp [PMF.pure_map] | some sv =>
            refine map_ite_pure (sv.confirmed = true) _ g g.e rfl _ _ ?_
            cases sv.pakeBundle with | none => simp [PMF.pure_map] | some _ =>
            exact map_confirm_eq sv.pakeStatus _ _ _ _ _ _ _ fun _ => rfl
        · fin_cases j
          · rcases sq with ⟨_, _⟩ | bq
            · simp [ghostStep, idealEagerStep, PMF.pure_map]
            · dsimp only [ghostStep, idealEagerStep]
              cases bq with
              | listSessions | readSession _ _ => simp [PMF.pure_map]
              | testPwd sid p rw =>
                by_cases hp : p = 0
                · simp only [hp, ↓reduceIte]
                  refine map_ite_pure ((0 : Fin 2) ∈ C) _ g g.e rfl _ _ ?_
                  cases g.e.simServers sid with | none => simp [PMF.pure_map] | some sv =>
                  refine map_ite_pure_pos _ _ g _ _ ?_
                  cases findHashPreimage sv.uid sv.salt rw g.e.roCache <;> simp [PMF.pure_map]
                · simp only [hp, ↓reduceIte]
                  cases g.e.simClients sid with | none => simp [PMF.pure_map] | some cl =>
                  refine map_ite_pure_pos _ _ g _ _ (map_ite_pure _ _ _ _ rfl _ _ ?_)
                  cases findHashPreimage cl.uid cl.salt rw g.e.roCache <;> simp [PMF.pure_map]
              | newKey sid p chosen? =>
                by_cases hp : p = 0
                · simp only [hp, ↓reduceIte]
                  refine map_ite_pure ((0 : Fin 2) ∈ C) _ g g.e rfl _ _ ?_
                  cases g.e.simServers sid with | none => simp [PMF.pure_map] | some sv =>
                  refine map_ite_pure _ _ g g.e rfl _ _ ?_
                  cases sv.pakeStatus <;> cases chosen? <;> simp [pmf_norm]
                · simp only [hp, ↓reduceIte]
                  cases g.e.simClients sid with | none => simp [PMF.pure_map] | some cl =>
                  refine map_ite_pure _ _ g g.e rfl _ _ ?_
                  cases cl.pakeStatus <;> cases chosen? <;> simp [pmf_norm]
          · rcases sq with ⟨i, hq⟩ | hq
            · dsimp only [ghostStep, idealEagerStep]
              refine map_ite_pure_pos (i ∈ C) _ g _ _ (map_ghostEvalRO_wrap
                (β := PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 1 (.inl (i, hq))))))
                outLen κ C hq g fun v => .inr (.inr ⟨1, .inl (some v)⟩))
            · dsimp only [ghostStep, idealEagerStep]
              exact map_ghostEvalRO_wrap
                (β := PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 1 (.inr hq)))))
                outLen κ C hq g fun v => .inr (.inr ⟨1, .inr v⟩)
      ) (Z κ z) ghostInit)

/-! ### 3. Deferred-sampling relation `g2Relate : GhostState → PMF MidState` -/

/-- Sample independent uniform `outLen κ`-bit outputs for every pending honest RO key in `qs`. -/
@[expose] noncomputable def samplePendingRO (outLen : ℕ → ℕ) (κ : ℕ) :
    List PAKEtoAPAKEHashQuery → PMF (PAKEtoAPAKEHashQuery → Option (List Bool))
  | [] => PMF.pure (fun _ => none)
  | q :: rest =>
    (BitString.uniformList (outLen κ)).bind fun v =>
      (samplePendingRO outLen κ rest).map fun f =>
        Function.update f q (some v)

/-- Default placeholder `PAKEKeyBundle` for inactive sessions outside `activeSids`. -/
@[expose] def emptyKeyBundle : PAKEKeyBundle :=
  { key := [], kcS := [], kcC := [] }

/-- Sample an independent pair `(ex0, ex1)` of fresh `PAKEKeyBundle`s for every active session ID
in `sids`. -/
@[expose] noncomputable def sampleSessionExtras (keyLen kcLen : ℕ → ℕ) (κ : ℕ) :
    List PAKESessionId → PMF (PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
  | [] => PMF.pure (fun _ => (emptyKeyBundle, emptyKeyBundle))
  | sid :: rest =>
    (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
      (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex1 =>
        (sampleSessionExtras keyLen kcLen κ rest).map fun f =>
          Function.update f sid (ex0, ex1)

/-- Deterministically assemble a `MidState` from `g : GhostState`, a sampled pending-RO map `roFn`,
and a sampled session-extras map `extras`. -/
@[expose] def buildMidState (C : Finset (Fin 2)) (g : GhostState)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) : MidState :=
  let honestRO : PAKEtoAPAKEHashQuery → Option (List Bool) := fun q => (g.fixedRO q).or (roFn q)
  let roLookup : PAKEtoAPAKEHashQuery → Option (List Bool) :=
    fun q => (g.e.roCache.lookup q).or (honestRO q)
  let files : APAKEUserId → Option (List Bool × SimFileRec) := fun u =>
    (g.e.files u).map fun (pw, sf) =>
      if (0 : Fin 2) ∈ C then (pw, sf)
      else (pw, SimFileRec.mk sf.salt
        ((roLookup { uid := u, salt := sf.salt, pw := pw }).getD sf.rw))
  let sharedKey (sid : PAKESessionId) : List Bool :=
    match (g.e.fSessions (PAKESessionKey.mk 0 sid)).bind APAKESessionRecord.outcome with
    | some (.key k) => k
    | _ =>
      match (g.e.fSessions (PAKESessionKey.mk 1 sid)).bind APAKESessionRecord.outcome with
      | some (.key k) => k
      | _ => (extras sid).1.key
  let svrBundle (sid : PAKESessionId) (sv : SimServerRec) : Option PAKEKeyBundle :=
    sv.pakeBundle.map fun b₀ =>
      match sv.pakeStatus with
      | .compromised => b₀
      | _ =>
        if g.isFreshMatch C sid then
          let kcC := ((g.e.simClients sid).bind SimClientRec.pakeBundle).elim
            (extras sid).1.kcC PAKEKeyBundle.kcC
          { key := sharedKey sid, kcS := b₀.kcS, kcC := kcC }
        else { key := (extras sid).1.key, kcS := b₀.kcS, kcC := (extras sid).1.kcC }
  let clBundle (sid : PAKESessionId) (cl : SimClientRec) : Option PAKEKeyBundle :=
    cl.pakeBundle.map fun b₁ =>
      match cl.pakeStatus with
      | .compromised => b₁
      | _ =>
        if g.isFreshMatch C sid then
          let kcS := ((g.e.simServers sid).bind SimServerRec.pakeBundle).elim
            (extras sid).2.kcS PAKEKeyBundle.kcS
          { key := sharedKey sid, kcS := kcS, kcC := b₁.kcC }
        else { key := (extras sid).2.key, kcS := (extras sid).2.kcS, kcC := b₁.kcC }
  let servers : PAKESessionId → Option MidServerRec := fun sid =>
    (g.e.simServers sid).map fun sv =>
      { uid := sv.uid
        salt := sv.salt
        rw := ((files sv.uid).map fun x => x.2.rw).getD []
        pakeStatus := sv.pakeStatus
        pakeBundle := svrBundle sid sv
        outcome := (g.e.fSessions (PAKESessionKey.mk 0 sid)).bind APAKESessionRecord.outcome }
  let clients : PAKESessionId → Option MidClientRec := fun sid =>
    (g.e.fSessions (PAKESessionKey.mk 1 sid)).map fun rec =>
      let pw := rec.password.getD []
      match g.e.simClients sid with
      | none => { uid := rec.uid, pw := pw }
      | some cl =>
        { uid := rec.uid
          pw := pw
          salt := some cl.salt
          rw := roLookup { uid := rec.uid, salt := cl.salt, pw := pw }
          pakeStatus := cl.pakeStatus
          pakeBundle := clBundle sid cl
          outcome := rec.outcome }
  let allROOutputs : List (List Bool) :=
    g.e.roCache.map Prod.snd ++ g.honestKeys.filterMap honestRO
  let roColl : Bool := !decide allROOutputs.Nodup
  let blindHit : Bool := g.blindGuesses.any fun (hq, rwG) => roLookup hq == some rwG
  let tagSHit : Bool := g.blindTagS.any fun (sid, tagS) =>
    match (g.e.simClients sid).bind (clBundle sid) with
    | some b => b.kcS == tagS
    | none => false
  let tagCHit : Bool := g.blindTagC.any fun (sid, tagC) =>
    match (g.e.simServers sid).bind (svrBundle sid) with
    | some b => b.kcC == tagC
    | none => false
  { files := files
    advRO := g.e.roCache
    honestRO := honestRO
    honestROKeys := g.honestKeys
    servers := servers
    clients := clients
    pakeOrder := g.e.pakeOrder
    bad := g.saltBad || roColl || blindHit || tagSHit || tagCHit }

/-- Probabilistic deferred-sampling relation from `GhostState` to `MidState`. -/
@[expose] noncomputable def g2Relate (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) : PMF MidState :=
  (samplePendingRO outLen κ g.pendingRO).bind fun roFn =>
    (sampleSessionExtras keyLen kcLen κ g.activeSids).map fun extras =>
      buildMidState C g roFn extras

/-! ### 4. `samplePendingRO` and `sampleSessionExtras` pull/swap lemmas -/

/-- Every RO map in the support of `samplePendingRO outLen κ qs` returns `none` outside `qs`. -/
theorem samplePendingRO_apply_of_notMem (outLen : ℕ → ℕ) (κ : ℕ)
    (qs : List PAKEtoAPAKEHashQuery) (f : PAKEtoAPAKEHashQuery → Option (List Bool))
    (hf : f ∈ (samplePendingRO outLen κ qs).support) (q : PAKEtoAPAKEHashQuery) (hq : q ∉ qs) :
    f q = none := by
  induction qs generalizing f with
  | nil =>
    supp_cases hf [samplePendingRO]
    rfl
  | cons hd tl ih =>
    supp_cases hf [samplePendingRO]
    grind

/-- Every RO map in the support of `samplePendingRO outLen κ qs` assigns `some _` to each key in
`qs`. -/
theorem samplePendingRO_isSome_of_mem (outLen : ℕ → ℕ) (κ : ℕ)
    (qs : List PAKEtoAPAKEHashQuery) (f : PAKEtoAPAKEHashQuery → Option (List Bool))
    (hf : f ∈ (samplePendingRO outLen κ qs).support) (q : PAKEtoAPAKEHashQuery) (hq : q ∈ qs) :
    (f q).isSome = true := by
  induction qs generalizing f with
  | nil => cases hq
  | cons hd tl ih =>
    supp_cases hf [samplePendingRO]
    grind

/-- Generic list-indexed independent sampling into `Function.update`, unifying `samplePendingRO`
and `sampleSessionExtras`. -/
private noncomputable def sampleUpdateList {ι α : Type} [DecidableEq ι] (base : ι → α)
    (μ : PMF α) : List ι → PMF (ι → α)
  | [] => PMF.pure base
  | k :: rest => μ.bind fun v => (sampleUpdateList base μ rest).map (Function.update · k v)

private theorem sampleUpdateList_pull {ι α : Type} [DecidableEq ι] (base : ι → α) (μ : PMF α)
    (l : List ι) (k : ι) (hmem : k ∈ l) :
    sampleUpdateList base μ l =
      μ.bind fun v =>
        (sampleUpdateList base μ (l.filter (· != k))).map (Function.update · k v) := by
  induction l with
  | nil => cases hmem
  | cons hd tl ih =>
    by_cases heq : hd = k
    · subst heq
      simp only [sampleUpdateList, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte]
      refine PMF.bind_congr_on_support _ _ _ fun v _ => ?_
      clear ih hmem
      induction tl with
      | nil => rfl
      | cons x xs ihx =>
        by_cases hx : x = hd
        · subst hx
          simp only [sampleUpdateList, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
            ↓reduceIte, pmf_norm, Function.update_idem, PMF.bind_const, ihx]
        · simp only [sampleUpdateList, List.filter_cons, bne_iff_ne.mpr hx, ↓reduceIte, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun w _ => ?_
          have hstep := congrArg (PMF.map (Function.update · x w)) ihx
          simp only [pmf_norm] at hstep
          exact (PMF.map_congr_on_support _ _ _ fun f _ => Function.update_comm hx w v f).trans
            (hstep.trans (PMF.map_congr_on_support _ _ _ fun f _ =>
              (Function.update_comm hx w v f).symm))
    · have htl : k ∈ tl := (List.mem_cons.mp hmem).resolve_left (Ne.symm heq)
      simp only [sampleUpdateList, List.filter_cons, bne_iff_ne.mpr heq, ↓reduceIte, ih htl,
        pmf_norm]
      rw [PMF.bind_comm]
      exact PMF.bind_congr_on_support _ _ _ fun v _ =>
        PMF.bind_congr_on_support _ _ _ fun w _ =>
          PMF.map_congr_on_support _ _ _ fun f _ => Function.update_comm (Ne.symm heq) v w f

private theorem samplePendingRO_eq_sampleUpdateList (outLen : ℕ → ℕ) (κ : ℕ)
    (qs : List PAKEtoAPAKEHashQuery) :
    samplePendingRO outLen κ qs =
      sampleUpdateList (fun _ => none) ((BitString.uniformList (outLen κ)).map some) qs := by
  induction qs with
  | nil => rfl
  | cons hd tl ih => simp only [samplePendingRO, sampleUpdateList, ih, pmf_norm]

private theorem sampleSessionExtras_eq_sampleUpdateList (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (sids : List PAKESessionId) :
    sampleSessionExtras keyLen kcLen κ sids =
      sampleUpdateList (fun _ => (emptyKeyBundle, emptyKeyBundle))
        ((sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
          (sampleKeyBundle keyLen kcLen κ).eval.map (ex0, ·)) sids := by
  induction sids with
  | nil => rfl
  | cons hd tl ih => simp only [sampleSessionExtras, sampleUpdateList, ih, pmf_norm]

/-- Pulls the independent uniform draw for a key `hq ∈ qs` out to the front of
`samplePendingRO outLen κ qs`. -/
theorem samplePendingRO_pull (outLen : ℕ → ℕ) (κ : ℕ)
    (qs : List PAKEtoAPAKEHashQuery) (hq : PAKEtoAPAKEHashQuery) (hmem : hq ∈ qs) :
    samplePendingRO outLen κ qs =
      (BitString.uniformList (outLen κ)).bind fun v =>
        (samplePendingRO outLen κ (qs.filter (· != hq))).map fun f =>
          Function.update f hq (some v) := by
  rw [samplePendingRO_eq_sampleUpdateList, sampleUpdateList_pull _ _ qs hq hmem]
  simp only [← samplePendingRO_eq_sampleUpdateList, pmf_norm]

/-- Pulls the independent pair of `sampleKeyBundle` draws for `sid ∈ sids` out to the front of
`sampleSessionExtras keyLen kcLen κ sids`. -/
theorem sampleSessionExtras_pull (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (sids : List PAKESessionId) (sid : PAKESessionId) (hmem : sid ∈ sids) :
    sampleSessionExtras keyLen kcLen κ sids =
      (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
        (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex1 =>
          (sampleSessionExtras keyLen kcLen κ (sids.filter (· != sid))).map fun f =>
            Function.update f sid (ex0, ex1) := by
  rw [sampleSessionExtras_eq_sampleUpdateList, sampleUpdateList_pull _ _ sids sid hmem]
  simp only [← sampleSessionExtras_eq_sampleUpdateList, pmf_norm]

/-- Unfold `(sampleKeyBundle keyLen kcLen κ).eval` into three independent uniform bitstring
draws. -/
theorem eval_sampleKeyBundle (keyLen kcLen : ℕ → ℕ) (κ : ℕ) :
    (sampleKeyBundle keyLen kcLen κ).eval =
      (BitString.uniformList (keyLen κ)).bind fun key =>
        (BitString.uniformList (kcLen κ)).bind fun kcS =>
          (BitString.uniformList (kcLen κ)).map fun kcC =>
            PAKEKeyBundle.mk key kcS kcC := by
  simp only [sampleKeyBundle, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_uniformBits,
    pmf_norm]
  rfl

/-- Swapping `key` between a fresh `PAKEKeyBundle` and a fresh `U(keyLen κ)` preserves the joint
distribution. -/
theorem sampleKeyBundle_swap_key (keyLen kcLen : ℕ → ℕ) (κ : ℕ) :
    ((sampleKeyBundle keyLen kcLen κ).eval.bind fun b =>
      (BitString.uniformList (keyLen κ)).map fun k => (b, k)) =
    ((sampleKeyBundle keyLen kcLen κ).eval.bind fun b =>
      (BitString.uniformList (keyLen κ)).map fun k => ({ b with key := k }, b.key)) := by
  simp only [eval_sampleKeyBundle, pmf_norm]
  pmf_swap

/-! ### 5. Structural invariant `GhostInv` (while `saltBad = false`) -/

/-- Structural invariant maintained by `ghostStep` while `g.saltBad = false`. -/
structure GhostInv (C : Finset (Fin 2)) (g : GhostState) : Prop where
  /-- Adversary RO cache has duplicate-free keys. -/
  nodupCache : (g.e.roCache.map Prod.fst).Nodup
  /-- Honest-only RO key list is duplicate-free. -/
  nodupHonest : g.honestKeys.Nodup
  /-- Adversary RO keys and honest RO keys are disjoint. -/
  disjRO : ∀ q, (g.e.roCache.lookup q).isSome → q ∉ g.honestKeys
  /-- Every `fixedRO` key appears in `honestKeys`. -/
  fixedSub : ∀ q, (g.fixedRO q).isSome → q ∈ g.honestKeys
  /-- Every `fixedRO` entry comes from a registered file under `0 ∈ C`. -/
  fixedFile : ∀ q v, g.fixedRO q = some v → (0 : Fin 2) ∈ C ∧
    ∃ pwReg sf, g.e.files q.uid = some (pwReg, sf) ∧ sf.salt = q.salt ∧ q.pw = pwReg ∧ sf.rw = v
  /-- Every registered file's hash query is in `roCache` or `honestKeys`. -/
  fileRO : ∀ u pw sf, g.e.files u = some (pw, sf) →
    let hq : PAKEtoAPAKEHashQuery := { uid := u, salt := sf.salt, pw := pw }
    (g.e.roCache.lookup hq).isSome ∨ hq ∈ g.honestKeys
  /-- Under `0 ∈ C`, every registered file's `rw` matches `roCache` or `fixedRO`. -/
  fileFixed : ∀ u pw sf, (0 : Fin 2) ∈ C → g.e.files u = some (pw, sf) →
    let hq : PAKEtoAPAKEHashQuery := { uid := u, salt := sf.salt, pw := pw }
    g.e.roCache.lookup hq = some sf.rw ∨ g.fixedRO hq = some sf.rw
  /-- Honest server session invariant. -/
  simSvr : ∀ sid sv, g.e.simServers sid = some sv →
    (0 : Fin 2) ∉ C ∧
    (∃ pw sf, g.e.files sv.uid = some (pw, sf) ∧ sv.salt = sf.salt) ∧
    (∃ rec, g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec ∧ rec.uid = sv.uid ∧
      rec.password = none ∧
      (sv.pakeStatus = .fresh → rec.status = .fresh) ∧
      (sv.pakeStatus = .compromised → rec.status = .compromised) ∧
      (sv.confirmed = true ↔ rec.outcome.isSome) ∧
      (sv.pakeBundle = none → rec.outcome = none)) ∧
    (sv.pakeBundle.isSome → sid ∈ g.activeSids)
  /-- Every `fSessions (0, sid)` has a matching `simServers sid`. -/
  fSvr : ∀ sid rec, g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec →
    (g.e.simServers sid).isSome
  /-- Every `fSessions (1, sid)` has `1 ∉ C`, a password, and fresh/unconfirmed state until
  `simClients sid` exists. -/
  fCl : ∀ sid rec, g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec →
    (1 : Fin 2) ∉ C ∧ rec.password.isSome ∧
    (g.e.simClients sid = none → rec.status = .fresh ∧ rec.outcome = none)
  /-- Honest client session invariant (post-`deliverSalt`). -/
  simCl : ∀ sid cl, g.e.simClients sid = some cl →
    (1 : Fin 2) ∉ C ∧
    (∃ rec pw, g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec ∧ rec.uid = cl.uid ∧
      rec.password = some pw ∧
      let hq : PAKEtoAPAKEHashQuery := { uid := cl.uid, salt := cl.salt, pw := pw }
      ((g.e.roCache.lookup hq).isSome ∨ hq ∈ g.honestKeys) ∧
      (cl.pakeStatus = .fresh → rec.status = .fresh) ∧
      (cl.pakeStatus = .compromised → rec.status = .compromised) ∧
      (cl.confirmed = true ↔ rec.outcome.isSome) ∧
      (cl.pakeBundle = none → rec.outcome = none)) ∧
    (cl.pakeBundle.isSome → sid ∈ g.activeSids)
  /-- Active session ID list is duplicate-free. -/
  nodupActive : g.activeSids.Nodup
  /-- On a fresh matching pair, if both parties output keys, those keys agree. -/
  freshKeyAgree : ∀ sid rec0 rec1 k0 k1, g.isFreshMatch C sid = true →
    g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0 →
    g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1 →
    rec0.outcome = some (.key k0) → rec1.outcome = some (.key k1) → k0 = k1
  /-- A fresh server only outputs a key when `isFreshMatch` holds. -/
  freshSvrKey : ∀ sid sv rec0 k0, g.e.simServers sid = some sv → sv.pakeStatus = .fresh →
    g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0 → rec0.outcome = some (.key k0) →
    g.isFreshMatch C sid = true
  /-- A fresh client only outputs a key when `isFreshMatch` holds. -/
  freshClKey : ∀ sid cl rec1 k1, g.e.simClients sid = some cl → cl.pakeStatus = .fresh →
    g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1 → rec1.outcome = some (.key k1) →
    g.isFreshMatch C sid = true
  /-- Every key in `pakeOrder` corresponds to an active `simServers` or `simClients` entry. -/
  pakeOrderMem : ∀ k ∈ g.e.pakeOrder,
    (k.party = 0 → (g.e.simServers k.sid).isSome) ∧
    (k.party ≠ 0 → (g.e.simClients k.sid).isSome)
  /-- While `eagerROColl = false`, `knownROOutputs` is duplicate-free. -/
  knownNodup : g.eagerROColl = false → g.knownROOutputs.Nodup
  /-- Every recorded blind guess has `fixedRO hq = none`, known key, and misses `roCache` while
  `eagerBlindHit = false`. -/
  blindGuessesInv : ∀ hq rwG, (hq, rwG) ∈ g.blindGuesses →
    g.fixedRO hq = none ∧ ((g.e.roCache.lookup hq).isSome ∨ hq ∈ g.honestKeys) ∧
    (g.eagerBlindHit = false → g.e.roCache.lookup hq ≠ some rwG)
  /-- Every recorded `blindTagS` entry belongs to an active non-compromised client and misses
  `b₀.kcS` on fresh matches while `eagerTagHit = false`. -/
  blindTagSInv : ∀ sid tagS, (sid, tagS) ∈ g.blindTagS →
    sid ∈ g.activeSids ∧
    (∃ cl, g.e.simClients sid = some cl ∧ cl.pakeBundle.isSome ∧ cl.pakeStatus ≠ .compromised) ∧
    (g.eagerTagHit = false → g.isFreshMatch C sid = true →
      ∀ sv b₀, g.e.simServers sid = some sv → sv.pakeBundle = some b₀ → tagS ≠ b₀.kcS)
  /-- Every recorded `blindTagC` entry belongs to an active non-compromised server and misses
  `b₁.kcC` on fresh matches while `eagerTagHit = false`. -/
  blindTagCInv : ∀ sid tagC, (sid, tagC) ∈ g.blindTagC →
    sid ∈ g.activeSids ∧
    (∃ sv, g.e.simServers sid = some sv ∧ sv.pakeBundle.isSome ∧ sv.pakeStatus ≠ .compromised) ∧
    (g.eagerTagHit = false → g.isFreshMatch C sid = true →
      ∀ cl b₁, g.e.simClients sid = some cl → cl.pakeBundle = some b₁ → tagC ≠ b₁.kcC)

/-- Initial state `ghostInit` satisfies `GhostInv`. -/
theorem ghostInv_init (C : Finset (Fin 2)) : GhostInv C ghostInit where
  nodupCache := List.nodup_nil
  nodupHonest := List.nodup_nil
  disjRO := fun _ h => by simp [ghostInit, eagerIdealInit] at h
  fixedSub := fun _ h => by simp [ghostInit] at h
  fixedFile := fun _ _ h => by simp [ghostInit] at h
  fileRO := fun _ _ _ h => by simp [ghostInit, eagerIdealInit] at h
  fileFixed := fun _ _ _ _ h => by simp [ghostInit, eagerIdealInit] at h
  simSvr := fun _ _ h => by simp [ghostInit, eagerIdealInit] at h
  fSvr := fun _ _ h => by simp [ghostInit, eagerIdealInit] at h
  fCl := fun _ _ h => by simp [ghostInit, eagerIdealInit] at h
  simCl := fun _ _ h => by simp [ghostInit, eagerIdealInit] at h
  nodupActive := List.nodup_nil
  freshKeyAgree := fun _ _ _ _ _ _ h => by simp [ghostInit, eagerIdealInit] at h
  freshSvrKey := fun _ _ _ _ h => by simp [ghostInit, eagerIdealInit] at h
  freshClKey := fun _ _ _ _ h => by simp [ghostInit, eagerIdealInit] at h
  pakeOrderMem := fun _ h => by simp [ghostInit, eagerIdealInit] at h
  knownNodup := fun _ => List.nodup_nil
  blindGuessesInv := fun _ _ h => by simp [ghostInit] at h
  blindTagSInv := fun _ _ h => by simp [ghostInit] at h
  blindTagCInv := fun _ _ h => by simp [ghostInit] at h

/-- Key-length invariant for `G₂`: every session key stored in `g.e.fSessions` has exact
length `keyLen κ`. -/
@[expose] def GhostKeyLenInv (keyLen : ℕ → ℕ) (κ : ℕ) (g : GhostState) : Prop :=
  ∀ k rec outKey, g.e.fSessions k = some rec → rec.outcome = some (.key outKey) →
    outKey.length = keyLen κ

/-- `ghostInit` vacuously satisfies `GhostKeyLenInv`. -/
theorem ghostKeyLenInv_init (keyLen : ℕ → ℕ) (κ : ℕ) : GhostKeyLenInv keyLen κ ghostInit :=
  fun _ _ _ h => by simp [ghostInit, eagerIdealInit] at h

private theorem fSessions_update_keyLen {keyLen : ℕ → ℕ} {κ : ℕ}
    {f : PAKESessionKey → Option (APAKESessionRecord (List Bool))}
    (hf : ∀ k rec outKey, f k = some rec → rec.outcome = some (.key outKey) →
      outKey.length = keyLen κ)
    (k₀ : PAKESessionKey) (r₀ : APAKESessionRecord (List Bool))
    (hr : ∀ outKey, r₀.outcome = some (.key outKey) → outKey.length = keyLen κ) :
    ∀ k rec outKey, Function.update f k₀ (some r₀) k = some rec →
      rec.outcome = some (.key outKey) → outKey.length = keyLen κ := by
  intro k rec outKey hget hout
  rcases eq_or_ne k k₀ with rfl | hne
  · simp only [Function.update_self, Option.some.injEq] at hget
    exact hr outKey (hget ▸ hout)
  · simp only [Function.update_of_ne hne] at hget
    exact hf k rec outKey hget hout

private theorem applyNewKey_preserves_keyLen {keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {e e' : EagerIdealState} {sid : PAKESessionId} {p : Fin 2} {chosen? : Option (List Bool)}
    (hm : e' ∈ (e.applyNewKey keyLen κ C sid p chosen?).support)
    (he : ∀ k rec outKey, e.fSessions k = some rec → rec.outcome = some (.key outKey) →
      outKey.length = keyLen κ) :
    ∀ k rec outKey, e'.fSessions k = some rec → rec.outcome = some (.key outKey) →
      outKey.length = keyLen κ := by
  dsimp only [EagerIdealState.applyNewKey] at hm
  split at hm
  · supp_cases hm
    exact he
  · split at hm
    · supp_cases hm
      exact he
    · split at hm
      · rename_i hfo
        supp_cases hm
        refine fSessions_update_keyLen he _ _ fun outKey hout => ?_
        cases hout
        dsimp only [EagerIdealState.freshPartnerOutcome] at hfo
        repeat' split at hfo
        all_goals cases hfo
        · assumption
        · exact he _ _ _ ‹_› ‹_›
      · supp_cases hm
        refine fSessions_update_keyLen he _ _ fun outKey hout => ?_
        cases hout
        exact BitString.length_of_mem_support_uniformList ‹_›

private theorem applyTestPwd_preserves_keyLen {keyLen : ℕ → ℕ} {κ : ℕ} {e : EagerIdealState}
    (he : ∀ k rec outKey, e.fSessions k = some rec → rec.outcome = some (.key outKey) →
      outKey.length = keyLen κ) (sid : PAKESessionId) (p : Fin 2) (pwG : List Bool) :
    ∀ k rec outKey, (e.applyTestPwd sid p pwG).2.fSessions k = some rec →
      rec.outcome = some (.key outKey) → outKey.length = keyLen κ := by
  dsimp only [EagerIdealState.applyTestPwd]
  cases hrec : e.fSessions (PAKESessionKey.mk p sid) with
  | none => exact he
  | some rec =>
    dsimp only
    repeat' split
    all_goals first
      | exact he
      | exact fSessions_update_keyLen he _ _ (fun k hk => he _ rec k hrec hk)

private theorem applyImpersonate_preserves_keyLen {keyLen : ℕ → ℕ} {κ : ℕ} {e : EagerIdealState}
    (he : ∀ k rec outKey, e.fSessions k = some rec → rec.outcome = some (.key outKey) →
      outKey.length = keyLen κ) (C : Finset (Fin 2)) (sid : PAKESessionId) (uid : APAKEUserId) :
    ∀ k rec outKey, (e.applyImpersonate C sid uid).2.fSessions k = some rec →
      rec.outcome = some (.key outKey) → outKey.length = keyLen κ := by
  dsimp only [EagerIdealState.applyImpersonate]
  cases e.files uid with
  | none => exact he
  | some _ =>
    cases hrec : e.fSessions (PAKESessionKey.mk 1 sid) with
    | none => exact he
    | some rec =>
      dsimp only
      repeat' split
      all_goals first
        | exact he
        | exact fSessions_update_keyLen he _ _ (fun k hk => he _ rec k hrec hk)

private theorem applyAbort_preserves_keyLen {keyLen : ℕ → ℕ} {κ : ℕ} {e : EagerIdealState}
    {sid : PAKESessionId} {p : Fin 2}
    (he : ∀ k rec outKey, e.fSessions k = some rec → rec.outcome = some (.key outKey) →
      outKey.length = keyLen κ) :
    ∀ k rec outKey, (e.applyAbort sid p).fSessions k = some rec →
      rec.outcome = some (.key outKey) → outKey.length = keyLen κ := by
  dsimp only [EagerIdealState.applyAbort]
  repeat' split
  all_goals first | exact he | exact fSessions_update_keyLen he _ _ (fun _ h => by cases h)

private theorem ghostEvalRO_preserves_keyLen {outLen keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {hq : PAKEtoAPAKEHashQuery} {g : GhostState} (hkl : GhostKeyLenInv keyLen κ g)
    {v : List Bool} {g' : GhostState}
    (hm : (v, g') ∈ (ghostEvalRO outLen κ C hq g).support) :
    GhostKeyLenInv keyLen κ g' := by
  dsimp only [ghostEvalRO] at hm
  repeat' split at hm
  all_goals
    supp_cases hm
    exact hkl

/-- `ghostStep` preserves `GhostKeyLenInv` on every transition. -/
theorem ghostStep_preserves_ghostKeyLenInv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (g : GhostState) (hkl : GhostKeyLenInv keyLen κ g)
    (a : PAKEtoAPAKELocalExecSpec q) (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C q g).support) :
    GhostKeyLenInv keyLen κ g' := by
  rcases q with ⟨i, inp⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
  · cases inp <;> dsimp only [ghostStep] at hm
    all_goals repeat' split at hm
    all_goals
      supp_cases hm
      first | exact hkl | exact fSessions_update_keyLen hkl _ _ (fun _ h => by cases h)
  · supp_cases hm [ghostStep]
    exact hkl
  · cases nq <;> dsimp only [ghostStep] at hm
    all_goals repeat' split at hm
    all_goals supp_cases hm
    all_goals
      first
      | exact hkl
      | refine applyAbort_preserves_keyLen ?_
        exact hkl
      | exact applyNewKey_preserves_keyLen ‹_› (by exact hkl)
  · fin_cases j
    · rcases sq with ⟨_, _⟩ | bq
      · supp_cases hm [ghostStep]
        exact hkl
      · cases bq <;> dsimp only [ghostStep] at hm
        all_goals repeat' split at hm
        all_goals
          supp_cases hm
          first
          | exact hkl
          | exact applyTestPwd_preserves_keyLen hkl _ _ _
          | exact applyImpersonate_preserves_keyLen hkl _ _ _
    · dsimp only [ghostStep] at hm
      rcases sq with ⟨i, hq⟩ | hq
      · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hm
        · supp_cases hm
          exact ghostEvalRO_preserves_keyLen hkl ‹_›
        · supp_cases hm
          exact hkl
      · supp_cases hm
        exact ghostEvalRO_preserves_keyLen hkl ‹_›

/-- Every sampled `extras` map in the support of `sampleSessionExtras keyLen kcLen κ sids` gives
each `sid ∈ sids` a first bundle whose key has length `keyLen κ`. -/
theorem sampleSessionExtras_fst_key_length (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (sids : List PAKESessionId) (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (hex : extras ∈ (sampleSessionExtras keyLen kcLen κ sids).support)
    (sid : PAKESessionId) (hmem : sid ∈ sids) :
    (extras sid).1.key.length = keyLen κ := by
  induction sids generalizing extras with
  | nil => cases hmem
  | cons hd tl ih =>
    supp_cases hex [sampleSessionExtras]
    rcases eq_or_ne sid hd with rfl | hne
    · simp only [Function.update_self]
      rename_i ex0 hex0 _ _ _ _
      rw [eval_sampleKeyBundle] at hex0
      supp_cases hex0
      exact BitString.length_of_mem_support_uniformList ‹_›
    · simp only [Function.update_of_ne hne]
      exact ih _ ‹_› ((List.mem_cons.mp hmem).resolve_left hne)

private theorem ghostEvalRO_saltBad_monotone (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (hb : g.saltBad = true)
    (x : List Bool × GhostState) (hm : x ∈ (ghostEvalRO outLen κ C hq g).support) :
    x.2.saltBad = true := by
  dsimp only [ghostEvalRO] at hm
  repeat' split at hm
  all_goals
    supp_cases hm
    exact hb

private def PreservesSaltBad {α : Type} (μ : PMF (α × GhostState)) : Prop :=
  ∀ y ∈ μ.support, y.2.saltBad = true

@[local grind .] private theorem preservesSaltBad_pure {α : Type} {a : α} {g : GhostState}
    (h : g.saltBad = true) : PreservesSaltBad (PMF.pure (a, g)) := fun _ hy => by
  supp_cases hy
  exact h

@[local grind <=] private theorem preservesSaltBad_map {α β : Type} {μ : PMF β}
    {f : β → α × GhostState} (h : ∀ b, (f b).2.saltBad = true) :
    PreservesSaltBad (μ.map f) := fun _ hy => by
  supp_cases hy
  exact h _

@[local grind <=] private theorem preservesSaltBad_bind {α β : Type} {μ : PMF β}
    {f : β → PMF (α × GhostState)} (h : ∀ b, PreservesSaltBad (f b)) :
    PreservesSaltBad (μ.bind f) := fun _ hy => by
  supp_cases hy
  exact h _ _ ‹_›

private theorem preservesSaltBad_map_ghostEvalRO {α : Type}
    (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (g : GhostState)
    (hb : g.saltBad = true) (f : List Bool → α) :
    PreservesSaltBad ((ghostEvalRO outLen κ C hq g).map fun x => (f x.1, x.2)) := fun _ hy => by
  supp_cases hy
  exact ghostEvalRO_saltBad_monotone outLen κ C hq g hb _ ‹_›

/-- `saltBad = true` is absorbing under `ghostStep`. -/
theorem ghostStep_saltBad_monotone (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (g : GhostState) (hb : g.saltBad = true)
    (x : PAKEtoAPAKELocalExecSpec q × GhostState)
    (hm : x ∈ (ghostStep saltLen outLen keyLen kcLen κ C q g).support) :
    x.2.saltBad = true := by
  suffices PreservesSaltBad (ghostStep saltLen outLen keyLen kcLen κ C q g) from this x hm
  rcases q with ⟨i, inp⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
  · cases inp <;> dsimp only [ghostStep] <;> grind
  · exact preservesSaltBad_pure hb
  · cases nq <;> dsimp only [ghostStep] <;> grind
  · fin_cases j
    · rcases sq with ⟨_, _⟩ | bq
      · exact preservesSaltBad_pure hb
      · cases bq <;> dsimp only [ghostStep] <;> grind
    · dsimp only [ghostStep]
      rcases sq with ⟨i, hq⟩ | hq
      · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
        · exact preservesSaltBad_map_ghostEvalRO outLen κ C hq g hb
            (fun v => (.inr (.inr ⟨1, .inl (some v)⟩) :
              PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 1 (.inl (i, hq)))))))
        · exact preservesSaltBad_pure hb
      · exact preservesSaltBad_map_ghostEvalRO outLen κ C hq g hb
          (fun v => (.inr (.inr ⟨1, .inr v⟩) :
            PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 1 (.inr hq))))))

/-! ### 6. Structural `MidState`, `buildMidState`, and `g2Relate` lemmas -/

/-- When `g.isFreshMatch C sid = true`, both `simServers sid` and `simClients sid` exist with
`.fresh` PAKE status and populated key bundles. -/
theorem isFreshMatch_status {C : Finset (Fin 2)} {g : GhostState} {sid : PAKESessionId}
    (hfm : g.isFreshMatch C sid = true) :
    (∃ sv, g.e.simServers sid = some sv ∧ sv.pakeStatus = .fresh ∧ sv.pakeBundle.isSome) ∧
    (∃ cl, g.e.simClients sid = some cl ∧ cl.pakeStatus = .fresh ∧ cl.pakeBundle.isSome) := by
  unfold GhostState.isFreshMatch at hfm
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C
  · simp [hC] at hfm
  · simp only [hC, ↓reduceIte] at hfm
    cases hss : g.e.simServers sid with | none => simp [hss] at hfm | some sv =>
    cases hsc : g.e.simClients sid with | none => simp [hss, hsc] at hfm | some cl =>
    cases hcp : g.clientPw sid with | none => simp [hss, hsc, hcp] at hfm | some pw1 =>
    simp only [hss, hsc, hcp, decide_eq_true_eq] at hfm
    rcases hfm with ⟨hsv_fr, hsv_bn, hcl_fr, hcl_bn, _⟩
    exact ⟨⟨sv, rfl, hsv_fr, hsv_bn⟩, ⟨cl, rfl, hcl_fr, hcl_bn⟩⟩

/-- `g2Relate` maps `ghostInit` deterministically to `midInit`. -/
theorem g2Relate_init (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    g2Relate outLen keyLen kcLen κ C ghostInit = PMF.pure midInit := by
  simp only [g2Relate, GhostState.pendingRO, ghostInit, eagerIdealInit, List.filter_nil,
    samplePendingRO, sampleSessionExtras, PMF.pure_bind, PMF.pure_map]
  congr 1

/-- Deterministic step commutation helper for `g2Relate`. -/
theorem g2Relate_comm_det {α : Type} (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g g' : GhostState) (a : α) (f : MidState → PMF (α × MidState))
    (hpend : g'.pendingRO = g.pendingRO) (hact : g'.activeSids = g.activeSids)
    (hstep : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support,
      ∀ extras ∈ (sampleSessionExtras keyLen kcLen κ g.activeSids).support,
        f (buildMidState C g roFn extras) = PMF.pure (a, buildMidState C g' roFn extras)) :
    (PMF.pure (a, g')).bind (fun (x, st) => (g2Relate outLen keyLen kcLen κ C st).map (x, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind f := by
  simp only [g2Relate, hpend, hact, pmf_norm, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun roFn hro => ?_
  rw [← PMF.bind_pure_comp]
  refine PMF.bind_congr_on_support _ _ _ fun extras hex => ?_
  exact (hstep roFn hro extras hex).symm

/-- The registered password view of `buildMidState` agrees with `g.regPw`. -/
@[scoped grind =]
theorem buildMidState_regPw (C : Finset (Fin 2)) (g : GhostState)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) (u : APAKEUserId) :
    (buildMidState C g roFn extras).regPw u = g.regPw u := by
  dsimp only [MidState.regPw, GhostState.regPw, buildMidState]
  cases g.e.files u with
  | none => rfl
  | some x => by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0]

/-- Under `0 ∈ C`, `files` of `buildMidState` equals `g.e.files`. -/
@[scoped grind =]
theorem buildMidState_files_of_mem (C : Finset (Fin 2)) (g : GhostState) (h0 : (0 : Fin 2) ∈ C)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) (u : APAKEUserId) :
    (buildMidState C g roFn extras).files u = g.e.files u := by
  dsimp only [buildMidState]
  cases g.e.files u with
  | none => rfl
  | some x => simp [h0]

/-- Express `(buildMidState C g roFn extras).bad` directly in terms of its `MidState` fields
(`allROOutputs`, `roLookup`, `servers`, and `clients`). -/
theorem buildMidState_bad_eq (C : Finset (Fin 2)) (g : GhostState) (hinv : GhostInv C g)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :
    (buildMidState C g roFn extras).bad =
      (g.saltBad || !decide (buildMidState C g roFn extras).allROOutputs.Nodup ||
        g.blindGuesses.any (fun (hq, rwG) =>
          (buildMidState C g roFn extras).roLookup hq == some rwG) ||
        g.blindTagS.any (fun (sid, tagS) =>
          match ((buildMidState C g roFn extras).clients sid).bind MidClientRec.pakeBundle with
          | some b => b.kcS == tagS
          | none => false) ||
        g.blindTagC.any (fun (sid, tagC) =>
          match ((buildMidState C g roFn extras).servers sid).bind MidServerRec.pakeBundle with
          | some b => b.kcC == tagC
          | none => false)) := by
  dsimp only [buildMidState, MidState.allROOutputs, MidState.roLookup]
  congr 1
  · congr 1
    refine List.any_congr rfl fun ⟨sid, tagS⟩ => ?_
    dsimp only
    cases hsc : g.e.simClients sid with
    | none => cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> rfl
    | some cl =>
      obtain ⟨_, ⟨_, _, hfs, _⟩, _⟩ := hinv.simCl sid cl hsc
      simp only [hfs]
      rfl
  · refine List.any_congr rfl fun ⟨sid, tagC⟩ => ?_
    dsimp only
    cases g.e.simServers sid <;> rfl

/-- `idealAcceptServerConfirm` on `buildMidState` agrees with
`GhostState.idealAcceptServerConfirm`. -/
theorem buildMidState_idealAcceptServerConfirm (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (sid : PAKESessionId) (cl : SimClientRec) (b₁ : PAKEKeyBundle) (tagS : List Bool)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = some b₁)
    (mcl : MidClientRec) (mb₁ : PAKEKeyBundle)
    (hmcl : (buildMidState C g roFn extras).clients sid = some mcl)
    (hmb : mcl.pakeBundle = some mb₁) :
    (buildMidState C g roFn extras).idealAcceptServerConfirm C sid mcl cl.salt mb₁ tagS =
      g.idealAcceptServerConfirm C sid cl b₁ tagS := by
  obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, _, _, _, _, _⟩, _⟩ := hinv.simCl sid cl hsc
  dsimp only [buildMidState] at hmcl
  simp only [hfs1, hsc, Option.map_some, Option.some.injEq] at hmcl
  subst hmcl
  dsimp only [MidState.idealAcceptServerConfirm, GhostState.idealAcceptServerConfirm]
  cases hst : cl.pakeStatus with
  | compromised =>
    simp only [hst, hbn, Option.map_some, Option.some.injEq] at hmb
    subst hmb
    rfl
  | interrupted => rfl
  | fresh =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · simp [h0]
    · simp only [h0, ↓reduceIte, GhostState.clientPw, hfs1, hpw1, Option.bind_some,
        Option.getD_some, huid1, buildMidState_regPw]
      dsimp only [buildMidState]
      rcases g.e.simServers sid with _ | ⟨_, _, _ | _ | _, _ | _, _⟩ <;> try rfl
      by_cases hfm : g.isFreshMatch C sid = true <;> simp [hfm]

/-- `idealAcceptClientConfirm` on `buildMidState` agrees with
`GhostState.idealAcceptClientConfirm`. -/
theorem buildMidState_idealAcceptClientConfirm (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (sid : PAKESessionId) (sv : SimServerRec) (b₀ : PAKEKeyBundle) (tagC : List Bool)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = some b₀)
    (msv : MidServerRec) (mb₀ : PAKEKeyBundle)
    (hmsv : (buildMidState C g roFn extras).servers sid = some msv)
    (hmb : msv.pakeBundle = some mb₀) :
    (buildMidState C g roFn extras).idealAcceptClientConfirm C sid msv mb₀ tagC =
      g.idealAcceptClientConfirm C sid sv b₀ tagC := by
  dsimp only [buildMidState] at hmsv
  simp only [hss, Option.map_some, Option.some.injEq] at hmsv
  subst hmsv
  dsimp only [MidState.idealAcceptClientConfirm, GhostState.idealAcceptClientConfirm]
  cases hst : sv.pakeStatus with
  | compromised =>
    simp only [hst, hbn, Option.map_some, Option.some.injEq] at hmb
    subst hmb
    rfl
  | interrupted => rfl
  | fresh =>
    by_cases h1 : (1 : Fin 2) ∈ C
    · simp [h1]
    · simp only [h1, ↓reduceIte, buildMidState_regPw]
      dsimp only [buildMidState]
      cases hsc : g.e.simClients sid with
      | none => cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> rfl
      | some cl =>
        obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, _, _, _, _, _⟩, _⟩ := hinv.simCl sid cl hsc
        simp only [hfs1, Option.map_some, GhostState.clientPw, hpw1, Option.bind_some,
          Option.getD_some, huid1]
        rcases cl with ⟨_, _, _ | _ | _, _ | _, _⟩ <;> try rfl
        by_cases hfm : g.isFreshMatch C sid = true <;> simp [hfm]

/-- Once either party on a fresh matching session `sid` has produced a key outcome, `buildMidState`
is independent of the first extra bundle's `.key` field at `sid`. -/
theorem buildMidState_extras_fst_key_indep (C : Finset (Fin 2)) (g' : GhostState)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (sid : PAKESessionId) (ex0 ex1 : PAKEKeyBundle) (k₁ : List Bool)
    (hfm : g'.isFreshMatch C sid = true)
    (hhasKey : (∃ k, (g'.e.fSessions (PAKESessionKey.mk 0 sid)).bind
        APAKESessionRecord.outcome = some (.key k)) ∨
      (∃ k, (g'.e.fSessions (PAKESessionKey.mk 1 sid)).bind
        APAKESessionRecord.outcome = some (.key k))) :
    buildMidState C g' roFn (Function.update fRest sid ({ ex0 with key := k₁ }, ex1)) =
    buildMidState C g' roFn (Function.update fRest sid (ex0, ex1)) := by
  have hsk :
      (match (g'.e.fSessions (PAKESessionKey.mk 0 sid)).bind APAKESessionRecord.outcome with
        | some (APAKEOutput.key k) => k
        | _ => match (g'.e.fSessions (PAKESessionKey.mk 1 sid)).bind APAKESessionRecord.outcome with
          | some (APAKEOutput.key k) => k | _ => k₁) =
      (match (g'.e.fSessions (PAKESessionKey.mk 0 sid)).bind APAKESessionRecord.outcome with
        | some (APAKEOutput.key k) => k
        | _ => match (g'.e.fSessions (PAKESessionKey.mk 1 sid)).bind APAKESessionRecord.outcome with
          | some (APAKEOutput.key k) => k | _ => ex0.key) := by
    grind
  refine MidState.ext rfl rfl rfl rfl ?_ ?_ rfl ?_
  · funext s'
    dsimp only [buildMidState]
    by_cases hs : s' = sid
    · subst hs
      simp only [Function.update_self, hfm, ↓reduceIte]
      rcases g'.e.simServers s' with _ | ⟨_, _, _ | _ | _, _ | _, _⟩ <;>
        first
        | rfl
        | (simp only [Option.map_some, Option.some.injEq, MidServerRec.mk.injEq,
            PAKEKeyBundle.mk.injEq, true_and, and_true]
           exact hsk)
    · simp only [Function.update_of_ne hs]
  · funext s'
    dsimp only [buildMidState]
    by_cases hs : s' = sid
    · subst hs
      simp only [Function.update_self, hfm, ↓reduceIte]
      cases hfs1 : g'.e.fSessions (PAKESessionKey.mk 1 s') with
      | none => rfl
      | some _ =>
        simp only [hfs1, Option.bind_some] at hsk
        rcases g'.e.simClients s' with _ | ⟨_, _, _ | _ | _, _ | _, _⟩ <;>
          first
          | rfl
          | (simp only [Option.map_some, Option.some.injEq, MidClientRec.mk.injEq,
              PAKEKeyBundle.mk.injEq, true_and, and_true]
             exact hsk)
    · simp only [Function.update_of_ne hs]
  · dsimp only [buildMidState]
    congr 1
    · congr 1
      exact List.any_congr rfl fun ⟨s', _⟩ => by
        dsimp only
        by_cases hs : s' = sid
        · subst hs
          simp only [Function.update_self, hfm, ↓reduceIte]
          rcases g'.e.simClients s' with _ | ⟨_, _, _ | _ | _, _ | _, _⟩ <;> rfl
        · simp only [Function.update_of_ne hs]
    · exact List.any_congr rfl fun ⟨s', _⟩ => by
        dsimp only
        by_cases hs : s' = sid
        · subst hs
          simp only [Function.update_self, hfm, ↓reduceIte]
          rcases g'.e.simServers s' with _ | ⟨_, _, _ | _ | _, _ | _, _⟩ <;> rfl
        · simp only [Function.update_of_ne hs]

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
