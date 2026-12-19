/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostBase
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Hop 2 (Part B2a): Per-Operation Ghost Invariant Preservation and `buildMidState` Lemmas

Proves that `ghostEvalRO` and every per-operation branch of `ghostStep` (`storePwdFile`,
`serverSession`, `clientSession`, `deliverSalt`, `deliverServerConfirm`, `deliverClientConfirm`,
`testPwd`, `newKey`) preserve `GhostInv` while `saltBad = false`, and establishes the structural
projections of `buildMidState` (`roLookup`, `allROOutputs` permutation).

`LocalIdealGhostInvBack.lean` dispatches these per-operation lemmas into
`ghostStep_preserves_ghostInv`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostEvalRO_preserves_ghostInv`: preservation of
  `GhostInv` across `ghostEvalRO`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostInv_storePwdFile_fresh`: `GhostInv` preservation
  when inserting a fresh password file whose salt avoids `g.allROSalts`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_storePwdFile_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_serverSession_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_clientSession_inv`: party-input preservation.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_deliverSalt_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_deliverServerConfirm_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_deliverClientConfirm_inv`: outer-network
  preservation.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_testPwd_server_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_testPwd_client_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_newKey_server_inv`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.ghostStep_newKey_client_inv`: `fpake` backdoor
  preservation.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.buildMidState_roLookup_isSome_iff`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.buildMidState_allROOutputs_perm`: structural identities
  relating `GhostState` and `buildMidState`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Shared domain helpers -/

private theorem pakeKey_ne_party {p₁ p₂ : Fin 2} (hp : p₁ ≠ p₂) (sid₁ sid₂ : PAKESessionId) :
    PAKESessionKey.mk p₁ sid₁ ≠ PAKESessionKey.mk p₂ sid₂ :=
  fun h => hp (congrArg PAKESessionKey.party h)

private theorem pakeKey_ne_of_ne {p : Fin 2} {sid₁ sid₂ : PAKESessionId} (h : sid₁ ≠ sid₂) :
    PAKESessionKey.mk p sid₁ ≠ PAKESessionKey.mk p sid₂ :=
  fun heq => h (congrArg PAKESessionKey.sid heq)

private theorem ghostInv_of_pure_self {C : Finset (Fin 2)} {g g' : GhostState}
    (hinv : GhostInv C g) {α : Type} {a a₀ : α}
    (hm : (a, g') ∈ (PMF.pure (a₀, g)).support) : GhostInv C g' := by
  supp_cases hm
  exact hinv

private theorem ghostInv_of_ite_pure_self {C : Finset (Fin 2)} {g g' : GhostState}
    {P : Prop} [Decidable P] {α : Type} {a a₀ : α} {f : PMF (α × GhostState)}
    (hinv : GhostInv C g) (hm : (a, g') ∈ (if P then PMF.pure (a₀, g) else f).support)
    (hneg : ¬ P → (a, g') ∈ f.support → GhostInv C g') : GhostInv C g' := by
  by_cases h : P
  · simp only [h, ↓reduceIte] at hm
    exact ghostInv_of_pure_self hinv hm
  · simp only [h, ↓reduceIte] at hm
    exact hneg h hm

/-- A salt absent from `g.allROSalts` cannot appear in either `g.e.roCache` or `g.honestKeys`. -/
theorem notMem_ro_of_notMem_allROSalts {g : GhostState} {hq : PAKEtoAPAKEHashQuery}
    (h : hq.salt ∉ g.allROSalts) :
    g.e.roCache.lookup hq = none ∧ hq ∉ g.honestKeys := by
  refine ⟨?_, fun hm => h (List.mem_append_right _ (List.mem_map.mpr ⟨hq, hm, rfl⟩))⟩
  cases hlk : g.e.roCache.lookup hq with
  | none => rfl
  | some v =>
    exact (h (List.mem_append_left _
      (List.mem_map.mpr ⟨(hq, v), List.mem_of_lookup_eq_some hlk, rfl⟩))).elim

/-- Moving a cached RO output `(hq, v)` from `g.honestKeys.filterMap f` to the head of
`g.e.roCache.map Prod.snd` preserves the output list up to permutation. -/
theorem ghost_roOutputs_move_perm (g : GhostState) (hnd : g.honestKeys.Nodup)
    (f : PAKEtoAPAKEHashQuery → Option (List Bool)) (hq : PAKEtoAPAKEHashQuery) (v : List Bool)
    (hm : hq ∈ g.honestKeys) (hf : f hq = some v) :
    List.Perm
      (v :: g.e.roCache.map Prod.snd ++
        (g.honestKeys.filter (· != hq)).filterMap (Function.update f hq none))
      (g.e.roCache.map Prod.snd ++ g.honestKeys.filterMap f) := by
  have hcongr : (g.honestKeys.filter (· != hq)).filterMap (Function.update f hq none) =
      (g.honestKeys.filter (· != hq)).filterMap f :=
    List.filterMap_congr rfl fun x hx => by
      rw [Function.update_of_ne (bne_iff_ne.mp (List.mem_filter.mp hx).2)]
  have herase : g.honestKeys.filter (· != hq) = g.honestKeys.erase hq :=
    (List.Nodup.erase_eq_filter hnd hq).symm
  have hp : List.Perm
      (v :: (g.honestKeys.filter (· != hq)).filterMap (Function.update f hq none))
      (g.honestKeys.filterMap f) := by
    rw [hcongr, herase]
    simpa only [List.filterMap_cons, hf] using (List.perm_cons_erase hm).symm.filterMap f
  exact List.perm_middle.symm.trans (List.Perm.append_left _ hp)

private theorem isFreshMatch_unpack {C : Finset (Fin 2)} {g : GhostState} {sid : PAKESessionId}
    {sv : SimServerRec} {cl : SimClientRec} (hfm : g.isFreshMatch C sid = true)
    (hsv : g.e.simServers sid = some sv) (hsc : g.e.simClients sid = some cl) :
    (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ sv.pakeStatus = .fresh ∧ cl.pakeStatus = .fresh ∧
    sv.uid = cl.uid ∧ sv.salt = cl.salt ∧
    ∃ pw, g.clientPw sid = some pw ∧ g.regPw sv.uid = some pw := by
  unfold GhostState.isFreshMatch at hfm
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C
  · simp [hC] at hfm
  · simp only [hC, ↓reduceIte, hsv, hsc] at hfm
    cases hcp : g.clientPw sid with
    | none => simp [hcp] at hfm
    | some pw =>
      simp only [hcp, decide_eq_true_eq] at hfm
      rcases hfm with ⟨hsv_fr, _, hcl_fr, _, huid, hsalt, hreg⟩
      exact ⟨fun h => hC (Or.inl h), fun h => hC (Or.inr h), hsv_fr, hcl_fr, huid, hsalt,
        pw, rfl, hreg⟩

private theorem ghostInv_cons_honestKey {C : Finset (Fin 2)} {g : GhostState} (hinv : GhostInv C g)
    {hq : PAKEtoAPAKEHashQuery} (ha_none : g.e.roCache.lookup hq = none)
    (hk_nm : hq ∉ g.honestKeys) :
    GhostInv C { g with honestKeys := hq :: g.honestKeys } := by
  have hfx_none : g.fixedRO hq = none := Option.eq_none_iff_forall_ne_some.mpr fun _ hfx =>
    hk_nm (hinv.fixedSub hq (by simp [hfx]))
  exact
    { nodupCache := hinv.nodupCache, nodupHonest := List.nodup_cons.mpr ⟨hk_nm, hinv.nodupHonest⟩
      fixedSub := fun q hq' => List.mem_cons_of_mem _ (hinv.fixedSub q hq')
      fixedFile := hinv.fixedFile
      fileRO := fun u pw sf hf => (hinv.fileRO u pw sf hf).imp id (List.mem_cons_of_mem _)
      fileFixed := hinv.fileFixed, simSvr := hinv.simSvr, fSvr := hinv.fSvr, fCl := hinv.fCl
      nodupActive := hinv.nodupActive, freshKeyAgree := hinv.freshKeyAgree
      freshSvrKey := hinv.freshSvrKey, freshClKey := hinv.freshClKey
      pakeOrderMem := hinv.pakeOrderMem
      blindTagSInv := hinv.blindTagSInv, blindTagCInv := hinv.blindTagCInv
      disjRO := fun q hq' hmem => (List.mem_cons.mp hmem).elim
        (fun h => by subst h; simp [ha_none] at hq') (hinv.disjRO q hq')
      simCl := fun sid cl hcl => by
        obtain ⟨h1, ⟨rec, pw, hfs, huid, hpw, hmem, hfr, hco, hcf, hbn⟩, hact⟩ :=
          hinv.simCl sid cl hcl
        exact ⟨h1, ⟨rec, pw, hfs, huid, hpw, hmem.imp id (List.mem_cons_of_mem _),
          hfr, hco, hcf, hbn⟩, hact⟩
      knownNodup := fun hnc => by
        simpa only [GhostState.knownROOutputs, List.filterMap_cons, hfx_none] using
          hinv.knownNodup hnc
      blindGuessesInv := fun q' rwG hbg =>
        (hinv.blindGuessesInv q' rwG hbg).imp id fun ⟨hm', hms⟩ =>
          ⟨hm'.imp id (List.mem_cons_of_mem _), hms⟩ }

private theorem pakeOrder_append_mem {po : List PAKESessionKey} {k k₀ : PAKESessionKey}
    (hk : k ∈ if k₀ ∈ po then po else po ++ [k₀]) : k ∈ po ∨ k = k₀ := by
  split_ifs at hk
  · exact Or.inl hk
  · simpa [List.mem_append, List.mem_singleton] using hk

private theorem blindTag_cons_mem {cond : Bool} {a b : PAKESessionId × List Bool}
    {l : List (PAKESessionId × List Bool)}
    (hm : a ∈ if cond then b :: l else l) : (a = b ∧ cond = true) ∨ a ∈ l := by
  split_ifs at hm with hc
  · exact (List.mem_cons.mp hm).imp (fun h => ⟨h, hc⟩) id
  · exact Or.inr hm

/-- Updating `files` at an unregistered user leaves `GhostState.isFreshMatch` unchanged. -/
theorem GhostState.isFreshMatch_update_files_of_none {C : Finset (Fin 2)} {g : GhostState}
    (hinv : GhostInv C g) {uid : APAKEUserId} (hgf : g.e.files uid = none)
    (pw : List Bool) (sf : SimFileRec) (fx : PAKEtoAPAKEHashQuery → Option (List Bool))
    (hk : List PAKEtoAPAKEHashQuery) (sb rc : Bool) (sid : PAKESessionId) :
    GhostState.isFreshMatch C
      { g with
        e := { g.e with files := Function.update g.e.files uid (some (pw, sf)) }
        fixedRO := fx, honestKeys := hk, saltBad := sb, eagerROColl := rc } sid =
      g.isFreshMatch C sid := by
  unfold GhostState.isFreshMatch GhostState.regPw GhostState.clientPw
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C
  · simp [hC]
  · simp only [hC, ↓reduceIte]
    cases hss : g.e.simServers sid with
    | none => rfl
    | some sv =>
      obtain ⟨_, ⟨_, _, hfs, _⟩, _, _⟩ := hinv.simSvr sid sv hss
      have hne : sv.uid ≠ uid := fun h => by cases (h ▸ hgf).symm.trans hfs
      cases g.e.simClients sid <;>
        cases (g.e.fSessions (PAKESessionKey.mk 1 sid)).bind APAKESessionRecord.password
      all_goals try rfl
      dsimp only
      simp only [Function.update_of_ne hne]

private theorem confirm_dispatch_out {keyLen : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {g : GhostState} {eMarked e' : EagerIdealState} {p pOther : Fin 2} {sid : PAKESessionId}
    {rec : APAKESessionRecord (List Bool)} {st : PAKEStatus} {conf : Bool}
    {key : List Bool} {compCond : Prop} [Decidable compCond]
    {γ : Type} {pRec : Option γ} {getB : γ → Option PAKEKeyBundle}
    {P : γ → PAKEKeyBundle → Prop} [∀ r b, Decidable (P r b)]
    (hpO : pOther = partner p)
    (hfs : eMarked.fSessions (PAKESessionKey.mk p sid) = some rec)
    (hcf : conf = true ↔ rec.outcome.isSome = true) (hc : conf ≠ true)
    (hfr : st = .fresh → rec.status = .fresh)
    (hco : st = .compromised → rec.status = .compromised)
    (he' : e' ∈ (match st with
      | .compromised => if compCond then eMarked.applyNewKey keyLen κ C sid p (some key)
        else PMF.pure (eMarked.applyAbort sid p)
      | .interrupted => PMF.pure (eMarked.applyAbort sid p)
      | .fresh => if (if pOther ∈ C then false
        else match pRec with
          | some r => match getB r with | some b => decide (P r b) | none => false
          | none => false) then eMarked.applyNewKey keyLen κ C sid p none
        else PMF.pure (eMarked.applyAbort sid p)).support)
    (hfresh : st = .fresh → pOther ∉ C → ∀ r b, pRec = some r → getB r = some b → P r b →
      ∃ partnerRec pw,
        eMarked.fSessions (PAKESessionKey.mk (partner p) sid) = some partnerRec ∧
        eMarked.sessionPassword p rec = some pw ∧
        partnerRec.uid = rec.uid ∧ partnerRec.status = .fresh ∧
        ((eMarked.sessionPassword (partner p) partnerRec == some pw) = true →
          g.isFreshMatch C sid = true)) :
    ∃ out : APAKEOutput (List Bool),
      e' = { eMarked with
        fSessions := Function.update eMarked.fSessions (PAKESessionKey.mk p sid)
          (some { rec with outcome := some out }) } ∧
      (∀ k, out = .key k → st = .fresh →
        g.isFreshMatch C sid = true ∧
        ∀ partnerRec kP, eMarked.fSessions (PAKESessionKey.mk (partner p) sid) = some partnerRec →
          partnerRec.outcome = some (.key kP) → kP = k) := by
  subst hpO
  have hout : rec.outcome = none := Option.eq_none_iff_forall_ne_some.mpr fun _ ho =>
    hc (hcf.mpr (by simp [ho]))
  have habort : e' ∈ (PMF.pure (eMarked.applyAbort sid p)).support →
      ∃ out : APAKEOutput (List Bool),
        e' = { eMarked with
          fSessions := Function.update eMarked.fSessions (PAKESessionKey.mk p sid)
            (some { rec with outcome := some out }) } ∧
        (∀ k, out = .key k → st = .fresh →
          g.isFreshMatch C sid = true ∧
          ∀ partnerRec kP, eMarked.fSessions (PAKESessionKey.mk (partner p) sid) = some partnerRec →
            partnerRec.outcome = some (.key kP) → kP = k) := fun h => by
    simp only [EagerIdealState.applyAbort, hfs, hout, Option.isNone_none, ↓reduceIte] at h
    supp_cases h
    exact ⟨.abort, rfl, fun _ hk _ => by cases hk⟩
  cases st with
  | interrupted => exact habort he'
  | compromised =>
    have hco' := hco rfl
    dsimp only at he'
    by_cases htag : compCond
    · simp only [htag, ↓reduceIte, EagerIdealState.applyNewKey, hfs, hout, Option.isSome_none,
        Bool.false_eq_true, hco', Option.elim_some] at he'
      supp_cases he'
      exact ⟨.key key, by simp [hco'], fun _ _ h => by cases h⟩
    · simp only [htag, ↓reduceIte] at he'
      exact habort he'
  | fresh =>
    have hfr' := hfr rfl
    dsimp only at he'
    by_cases hpartC : partner p ∈ C
    · simp only [hpartC, ↓reduceIte, Bool.false_eq_true] at he'
      exact habort he'
    · simp only [hpartC, ↓reduceIte] at he'
      cases hr : pRec with
      | none =>
        simp only [hr, Bool.false_eq_true, ↓reduceIte] at he'
        exact habort he'
      | some r =>
        cases hb : getB r with
        | none =>
          simp only [hr, hb, Bool.false_eq_true, ↓reduceIte] at he'
          exact habort he'
        | some b =>
          by_cases hP : P r b
          · simp only [hr, hb, hP, decide_true, ↓reduceIte] at he'
            obtain ⟨partnerRec, pw, hfsP, hpw_self, huidP, hfrP, hfm_of_pw⟩ :=
              hfresh rfl hpartC r b hr hb hP
            simp only [EagerIdealState.applyNewKey, hfs, hout, Option.isSome_none,
              Bool.false_eq_true, hfr', EagerIdealState.freshPartnerOutcome, hpartC, ↓reduceIte,
              hfsP, hpw_self, huidP, beq_self_eq_true, hfrP, Bool.true_and] at he'
            by_cases hpw : (eMarked.sessionPassword (partner p) partnerRec == some pw) = true
            · simp only [hpw, ↓reduceIte] at he'
              have hfm := hfm_of_pw hpw
              cases ho : partnerRec.outcome with
              | some o =>
                cases o with
                | key k0 =>
                  simp only [ho] at he'
                  supp_cases he'
                  refine ⟨.key k0, by simp [hfr'], fun k hk _ => ⟨hfm, fun rP kP hrP hkP => ?_⟩⟩
                  cases Option.some.inj (hfsP.symm.trans hrP)
                  exact (APAKEOutput.key.inj (Option.some.inj (ho.symm.trans hkP))).symm.trans
                    (APAKEOutput.key.inj hk)
                | abort =>
                  simp only [ho] at he'
                  supp_cases he' with ⟨k, _, rfl⟩
                  refine ⟨.key k, by simp [hfr'], fun _ _ _ => ⟨hfm, fun rP _ hrP hkP => ?_⟩⟩
                  cases Option.some.inj (hfsP.symm.trans hrP)
                  cases ho.symm.trans hkP
              | none =>
                simp only [ho] at he'
                supp_cases he' with ⟨k, _, rfl⟩
                refine ⟨.key k, by simp [hfr'], fun _ _ _ => ⟨hfm, fun rP _ hrP hkP => ?_⟩⟩
                cases Option.some.inj (hfsP.symm.trans hrP)
                cases ho.symm.trans hkP
            · simp only [Bool.eq_false_iff.mpr hpw, Bool.false_eq_true, ↓reduceIte] at he'
              supp_cases he'
              exact ⟨.abort, by simp [hfr'], fun _ hk _ => by cases hk⟩
          · simp only [hr, hb, hP, decide_false, Bool.false_eq_true, ↓reduceIte] at he'
            exact habort he'

private theorem blindGuessesInv_cons_ite {C : Finset (Fin 2)} {g : GhostState}
    (hinv : GhostInv C g) {cond : Bool} {hq : PAKEtoAPAKEHashQuery} {rwG : List Bool}
    (hnew : cond = true →
      g.fixedRO hq = none ∧ ((g.e.roCache.lookup hq).isSome ∨ hq ∈ g.honestKeys) ∧
      (g.eagerBlindHit = false → g.e.roCache.lookup hq ≠ some rwG)) :
    ∀ q' v, (q', v) ∈ (if cond then (hq, rwG) :: g.blindGuesses else g.blindGuesses) →
      g.fixedRO q' = none ∧ ((g.e.roCache.lookup q').isSome ∨ q' ∈ g.honestKeys) ∧
      (g.eagerBlindHit = false → g.e.roCache.lookup q' ≠ some v) := by
  intro q' v hm
  by_cases hc : cond = true
  · simp only [hc, ↓reduceIte, List.mem_cons] at hm
    rcases hm with heq | hold
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hnew hc
    · exact hinv.blindGuessesInv q' v hold
  · simp only [hc] at hm
    exact hinv.blindGuessesInv q' v hm

private theorem mem_activeSids_insert {sids : List PAKESessionId} {sid s' : PAKESessionId}
    (hs' : s' ∈ sids) : s' ∈ (if sid ∈ sids then sids else sid :: sids) := by
  split_ifs <;> simp [hs']

private theorem nodup_activeSids_insert {sids : List PAKESessionId} {sid : PAKESessionId}
    (hnd : sids.Nodup) : (if sid ∈ sids then sids else sid :: sids).Nodup := by
  split_ifs with hm
  · exact hnd
  · exact List.nodup_cons.mpr ⟨hm, hnd⟩

private theorem ghostInv_server_step {C : Finset (Fin 2)} {g : GhostState} (hinv : GhostInv C g)
    (sid : PAKESessionId) {rec0' : APAKESessionRecord (List Bool)} {sv' : SimServerRec}
    {po' : List PAKESessionKey} {act' : List PAKESessionId}
    {bg' : List (PAKEtoAPAKEHashQuery × List Bool)} {tagC' : List (PAKESessionId × List Bool)}
    {th' : Bool}
    (hpo : ∀ k ∈ po', k ∈ g.e.pakeOrder ∨ k = PAKESessionKey.mk 0 sid)
    (hact_nd : act'.Nodup) (hact_sub : ∀ s ∈ g.activeSids, s ∈ act')
    (hth : th' = false → g.eagerTagHit = false)
    (hbg : ∀ q' rwG, (q', rwG) ∈ bg' →
      g.fixedRO q' = none ∧ ((g.e.roCache.lookup q').isSome ∨ q' ∈ g.honestKeys) ∧
      (g.eagerBlindHit = false → g.e.roCache.lookup q' ≠ some rwG))
    (hsimSvr_self : (0 : Fin 2) ∉ C ∧
      (∃ pw sf, g.e.files sv'.uid = some (pw, sf) ∧ sv'.salt = sf.salt) ∧
      (rec0'.uid = sv'.uid ∧ rec0'.password = none ∧
        (sv'.pakeStatus = .fresh → rec0'.status = .fresh) ∧
        (sv'.pakeStatus = .compromised → rec0'.status = .compromised) ∧
        (sv'.confirmed = true ↔ rec0'.outcome.isSome = true) ∧
        (sv'.pakeBundle = none → rec0'.outcome = none)) ∧
      (sv'.pakeBundle.isSome = true → sid ∈ act'))
    (hfka_self : ∀ rec1 k0 k1,
      GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid) (some rec0')
          simServers := Function.update g.e.simServers sid (some sv')
          pakeOrder := po' }
        activeSids := act', blindGuesses := bg', blindTagC := tagC'
        eagerTagHit := th' } sid = true →
      g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1 →
      rec0'.outcome = some (.key k0) → rec1.outcome = some (.key k1) → k0 = k1)
    (hfsk_self : ∀ k0, sv'.pakeStatus = .fresh → rec0'.outcome = some (.key k0) →
      GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid) (some rec0')
          simServers := Function.update g.e.simServers sid (some sv')
          pakeOrder := po' }
        activeSids := act', blindGuesses := bg', blindTagC := tagC'
        eagerTagHit := th' } sid = true)
    (hfck_self : ∀ cl rec1 k1, g.e.simClients sid = some cl → cl.pakeStatus = .fresh →
      g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1 → rec1.outcome = some (.key k1) →
      GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid) (some rec0')
          simServers := Function.update g.e.simServers sid (some sv')
          pakeOrder := po' }
        activeSids := act', blindGuesses := bg', blindTagC := tagC'
        eagerTagHit := th' } sid = true)
    (htagS_self : ∀ tagS b₀, (sid, tagS) ∈ g.blindTagS → th' = false →
      GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid) (some rec0')
          simServers := Function.update g.e.simServers sid (some sv')
          pakeOrder := po' }
        activeSids := act', blindGuesses := bg', blindTagC := tagC'
        eagerTagHit := th' } sid = true →
      sv'.pakeBundle = some b₀ → tagS ≠ b₀.kcS)
    (htagC : (∀ sid', sid' ≠ sid → GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid) (some rec0')
          simServers := Function.update g.e.simServers sid (some sv')
          pakeOrder := po' }
        activeSids := act', blindGuesses := bg', blindTagC := tagC'
        eagerTagHit := th' } sid' = g.isFreshMatch C sid') →
      ∀ sid' tagC, (sid', tagC) ∈ tagC' →
      sid' ∈ act' ∧
      (∃ sv, Function.update g.e.simServers sid (some sv') sid' = some sv ∧
        sv.pakeBundle.isSome = true ∧ sv.pakeStatus ≠ .compromised) ∧
      (th' = false →
        GhostState.isFreshMatch C { g with
          e := { g.e with
            fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid) (some rec0')
            simServers := Function.update g.e.simServers sid (some sv')
            pakeOrder := po' }
          activeSids := act', blindGuesses := bg', blindTagC := tagC'
          eagerTagHit := th' } sid' = true →
        ∀ cl b₁, g.e.simClients sid' = some cl → cl.pakeBundle = some b₁ → tagC ≠ b₁.kcC)) :
    GhostInv C { g with
      e := { g.e with
        fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid) (some rec0')
        simServers := Function.update g.e.simServers sid (some sv')
        pakeOrder := po' }
      activeSids := act', blindGuesses := bg', blindTagC := tagC', eagerTagHit := th' } := by
  have hne10 : ∀ sid', PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 0 sid :=
    fun sid' => pakeKey_ne_party (by decide) sid' sid
  have hfm_ne : ∀ sid', sid' ≠ sid → GhostState.isFreshMatch C { g with
      e := { g.e with
        fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid) (some rec0')
        simServers := Function.update g.e.simServers sid (some sv')
        pakeOrder := po' }
      activeSids := act', blindGuesses := bg', blindTagC := tagC', eagerTagHit := th' } sid' =
      g.isFreshMatch C sid' := fun sid' hne => by
    unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
    simp only [Function.update_of_ne (hne10 sid'), Function.update_of_ne hne]
  exact
    { nodupCache := hinv.nodupCache, nodupHonest := hinv.nodupHonest
      disjRO := hinv.disjRO, fixedSub := hinv.fixedSub, fixedFile := hinv.fixedFile
      fileRO := hinv.fileRO, fileFixed := hinv.fileFixed, nodupActive := hact_nd
      knownNodup := hinv.knownNodup, blindGuessesInv := hbg, blindTagCInv := htagC hfm_ne
      simSvr := fun sid' sv hsv => by
        dsimp only at hsv ⊢
        rcases eq_or_ne sid' sid with rfl | hsid
        · rcases Option.some.inj (by simpa using hsv) with rfl
          obtain ⟨h0, hfile, hrec, hact⟩ := hsimSvr_self
          exact ⟨h0, hfile, ⟨rec0', by simp, hrec⟩, hact⟩
        · obtain ⟨h0, hfile, hrec, hact⟩ :=
            hinv.simSvr sid' sv (by simpa only [Function.update_of_ne hsid] using hsv)
          exact ⟨h0, hfile,
            by simpa only [Function.update_of_ne (pakeKey_ne_of_ne hsid)] using hrec,
            fun h => hact_sub _ (hact h)⟩
      fSvr := fun sid' rec' hrec' => by
        dsimp only at hrec' ⊢
        rcases eq_or_ne sid' sid with rfl | hsid
        · simp
        · have hne := pakeKey_ne_of_ne (p := 0) hsid
          update_simp at hrec' ⊢
          exact hinv.fSvr sid' rec' hrec'
      fCl := fun sid' rec' hrec' => by
        simp only [Function.update_of_ne (hne10 sid')] at hrec'
        exact hinv.fCl sid' rec' hrec'
      simCl := fun sid' cl' hcl' => by
        obtain ⟨h1, hrec, hact⟩ := hinv.simCl sid' cl' hcl'
        exact ⟨h1, by simpa only [Function.update_of_ne (hne10 sid')] using hrec,
          fun h => hact_sub _ (hact h)⟩
      freshKeyAgree := fun sid' r0 r1 k0 k1 hfm h0' h1' ho0 ho1 => by
        simp only [Function.update_of_ne (hne10 sid')] at h1'
        rcases eq_or_ne sid' sid with rfl | hsid
        · rcases Option.some.inj (by simpa using h0') with rfl
          exact hfka_self r1 k0 k1 hfm h1' ho0 ho1
        · exact hinv.freshKeyAgree sid' r0 r1 k0 k1 (hfm_ne sid' hsid ▸ hfm)
            (by simpa only [Function.update_of_ne (pakeKey_ne_of_ne hsid)] using h0') h1' ho0 ho1
      freshSvrKey := fun sid' sv r0 k0 hsv hfr' h0' ho0 => by
        rcases eq_or_ne sid' sid with rfl | hsid
        · rcases Option.some.inj (by simpa using hsv) with rfl
          rcases Option.some.inj (by simpa using h0') with rfl
          exact hfsk_self k0 hfr' ho0
        · rw [hfm_ne sid' hsid]
          exact hinv.freshSvrKey sid' sv r0 k0
            (by simpa only [Function.update_of_ne hsid] using hsv) hfr'
            (by simpa only [Function.update_of_ne (pakeKey_ne_of_ne hsid)] using h0') ho0
      freshClKey := fun sid' cl r1 k1 hcl hfr' h1' ho1 => by
        simp only [Function.update_of_ne (hne10 sid')] at h1'
        rcases eq_or_ne sid' sid with rfl | hsid
        · exact hfck_self cl r1 k1 hcl hfr' h1' ho1
        · rw [hfm_ne sid' hsid]
          exact hinv.freshClKey sid' cl r1 k1 hcl hfr' h1' ho1
      pakeOrderMem := fun k hk => by
        rcases hpo k hk with hk' | rfl
        · obtain ⟨h0', h1'⟩ := hinv.pakeOrderMem k hk'
          refine ⟨fun hp0 => ?_, h1'⟩
          rcases eq_or_ne k.sid sid with heq | hsid
          · simp [heq]
          · simpa only [Function.update_of_ne hsid] using h0' hp0
        · exact ⟨fun _ => by simp, fun h => by simp at h⟩
      blindTagSInv := fun sid' tag' hts => by
        obtain ⟨hact, hcl, hmiss⟩ := hinv.blindTagSInv sid' tag' hts
        refine ⟨hact_sub _ hact, hcl, fun hnt hfm sv b₀ hsv hbn => ?_⟩
        rcases eq_or_ne sid' sid with rfl | hsid
        · rcases Option.some.inj (by simpa using hsv) with rfl
          exact htagS_self tag' b₀ hts hnt hfm hbn
        · exact hmiss (hth hnt) (hfm_ne sid' hsid ▸ hfm) sv b₀
            (by simpa only [Function.update_of_ne hsid] using hsv) hbn }

private theorem ghostInv_client_step {C : Finset (Fin 2)} {g : GhostState} (hinv : GhostInv C g)
    (sid : PAKESessionId) {rec1' : APAKESessionRecord (List Bool)} {scVal : Option SimClientRec}
    {po' : List PAKESessionKey} {hk' : List PAKEtoAPAKEHashQuery} {act' : List PAKESessionId}
    {bg' : List (PAKEtoAPAKEHashQuery × List Bool)} {tagS' : List (PAKESessionId × List Bool)}
    {th' : Bool}
    (hsc_none : scVal = none → g.e.simClients sid = none)
    (hhk_nd : hk'.Nodup) (hhk_sub : ∀ q ∈ g.honestKeys, q ∈ hk')
    (hhk_disj : ∀ q, (g.e.roCache.lookup q).isSome = true → q ∉ hk')
    (hhk_known : g.eagerROColl = false →
      (g.e.roCache.map Prod.snd ++ hk'.filterMap g.fixedRO).Nodup)
    (hpo : ∀ k ∈ po', k ∈ g.e.pakeOrder ∨ (k = PAKESessionKey.mk 1 sid ∧ scVal.isSome = true))
    (hact_nd : act'.Nodup) (hact_sub : ∀ s ∈ g.activeSids, s ∈ act')
    (hth : th' = false → g.eagerTagHit = false)
    (hbg : ∀ q' rwG, (q', rwG) ∈ bg' →
      g.fixedRO q' = none ∧ ((g.e.roCache.lookup q').isSome ∨ q' ∈ hk') ∧
      (g.eagerBlindHit = false → g.e.roCache.lookup q' ≠ some rwG))
    (hfCl_self : (1 : Fin 2) ∉ C ∧ rec1'.password.isSome = true ∧
      (scVal = none → rec1'.status = .fresh ∧ rec1'.outcome = none))
    (hsimCl_self : ∀ cl, scVal = some cl →
      (1 : Fin 2) ∉ C ∧
      (∃ pw, rec1'.uid = cl.uid ∧ rec1'.password = some pw ∧
        ((g.e.roCache.lookup { uid := cl.uid, salt := cl.salt, pw := pw }).isSome = true ∨
          { uid := cl.uid, salt := cl.salt, pw := pw } ∈ hk') ∧
        (cl.pakeStatus = .fresh → rec1'.status = .fresh) ∧
        (cl.pakeStatus = .compromised → rec1'.status = .compromised) ∧
        (cl.confirmed = true ↔ rec1'.outcome.isSome = true) ∧
        (cl.pakeBundle = none → rec1'.outcome = none)) ∧
      (cl.pakeBundle.isSome = true → sid ∈ act'))
    (hfka_self : ∀ rec0 k0 k1,
      GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid) (some rec1')
          simClients := Function.update g.e.simClients sid scVal
          pakeOrder := po' }
        honestKeys := hk', activeSids := act', blindGuesses := bg', blindTagS := tagS'
        eagerTagHit := th' } sid = true →
      g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0 →
      rec0.outcome = some (.key k0) → rec1'.outcome = some (.key k1) → k0 = k1)
    (hfsk_self : ∀ sv rec0 k0, g.e.simServers sid = some sv → sv.pakeStatus = .fresh →
      g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0 → rec0.outcome = some (.key k0) →
      GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid) (some rec1')
          simClients := Function.update g.e.simClients sid scVal
          pakeOrder := po' }
        honestKeys := hk', activeSids := act', blindGuesses := bg', blindTagS := tagS'
        eagerTagHit := th' } sid = true)
    (hfck_self : ∀ cl k1, scVal = some cl → cl.pakeStatus = .fresh →
      rec1'.outcome = some (.key k1) →
      GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid) (some rec1')
          simClients := Function.update g.e.simClients sid scVal
          pakeOrder := po' }
        honestKeys := hk', activeSids := act', blindGuesses := bg', blindTagS := tagS'
        eagerTagHit := th' } sid = true)
    (htagS : (∀ sid', sid' ≠ sid → GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid) (some rec1')
          simClients := Function.update g.e.simClients sid scVal
          pakeOrder := po' }
        honestKeys := hk', activeSids := act', blindGuesses := bg', blindTagS := tagS'
        eagerTagHit := th' } sid' = g.isFreshMatch C sid') →
      ∀ sid' tagS, (sid', tagS) ∈ tagS' →
      sid' ∈ act' ∧
      (∃ cl, Function.update g.e.simClients sid scVal sid' = some cl ∧
        cl.pakeBundle.isSome = true ∧ cl.pakeStatus ≠ .compromised) ∧
      (th' = false →
        GhostState.isFreshMatch C { g with
          e := { g.e with
            fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid) (some rec1')
            simClients := Function.update g.e.simClients sid scVal
            pakeOrder := po' }
          honestKeys := hk', activeSids := act', blindGuesses := bg', blindTagS := tagS'
          eagerTagHit := th' } sid' = true →
        ∀ sv b₀, g.e.simServers sid' = some sv → sv.pakeBundle = some b₀ → tagS ≠ b₀.kcS))
    (htagC_self : ∀ tagC cl b₁, (sid, tagC) ∈ g.blindTagC → th' = false →
      GhostState.isFreshMatch C { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid) (some rec1')
          simClients := Function.update g.e.simClients sid scVal
          pakeOrder := po' }
        honestKeys := hk', activeSids := act', blindGuesses := bg', blindTagS := tagS'
        eagerTagHit := th' } sid = true →
      scVal = some cl → cl.pakeBundle = some b₁ → tagC ≠ b₁.kcC) :
    GhostInv C { g with
      e := { g.e with
        fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid) (some rec1')
        simClients := Function.update g.e.simClients sid scVal
        pakeOrder := po' }
      honestKeys := hk', activeSids := act', blindGuesses := bg', blindTagS := tagS'
      eagerTagHit := th' } := by
  have hne01 : ∀ sid', PAKESessionKey.mk 0 sid' ≠ PAKESessionKey.mk 1 sid :=
    fun sid' => pakeKey_ne_party (by decide) sid' sid
  have hfm_ne : ∀ sid', sid' ≠ sid → GhostState.isFreshMatch C { g with
      e := { g.e with
        fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid) (some rec1')
        simClients := Function.update g.e.simClients sid scVal
        pakeOrder := po' }
      honestKeys := hk', activeSids := act', blindGuesses := bg', blindTagS := tagS'
      eagerTagHit := th' } sid' = g.isFreshMatch C sid' := fun sid' hne => by
    unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
    simp only [Function.update_of_ne hne, Function.update_of_ne (pakeKey_ne_of_ne hne)]
  exact
    { nodupCache := hinv.nodupCache, nodupHonest := hhk_nd, disjRO := hhk_disj
      fixedSub := fun q hq => hhk_sub q (hinv.fixedSub q hq), fixedFile := hinv.fixedFile
      fileRO := fun u pw sf hf => (hinv.fileRO u pw sf hf).imp id (hhk_sub _)
      fileFixed := hinv.fileFixed, nodupActive := hact_nd, knownNodup := hhk_known
      blindGuessesInv := hbg, blindTagSInv := htagS hfm_ne
      simSvr := fun sid' sv' hsv' => by
        obtain ⟨h0, hfile, hrec, hact⟩ := hinv.simSvr sid' sv' hsv'
        exact ⟨h0, hfile, by simpa only [Function.update_of_ne (hne01 sid')] using hrec,
          fun h => hact_sub _ (hact h)⟩
      fSvr := fun sid' rec' hrec' => by
        simp only [Function.update_of_ne (hne01 sid')] at hrec'
        exact hinv.fSvr sid' rec' hrec'
      fCl := fun sid' rec' hrec' => by
        dsimp only at hrec' ⊢
        rcases eq_or_ne sid' sid with rfl | hsid
        · rcases Option.some.inj (by simpa using hrec') with rfl
          simpa only [Function.update_self] using hfCl_self
        · simpa only [Function.update_of_ne hsid] using
            hinv.fCl sid' rec'
              (by simpa only [Function.update_of_ne (pakeKey_ne_of_ne hsid)] using hrec')
      simCl := fun sid' cl' hcl' => by
        dsimp only at hcl' ⊢
        rcases eq_or_ne sid' sid with rfl | hsid
        · obtain ⟨h1, ⟨pw, hrec⟩, hact⟩ := hsimCl_self cl' (by simpa using hcl')
          exact ⟨h1, ⟨rec1', pw, by simp, hrec⟩, hact⟩
        · obtain ⟨h1, ⟨rec, pw, hfs, huid, hpw, hmem, hfr, hco, hcf, hbo⟩, hact⟩ :=
            hinv.simCl sid' cl' (by simpa only [Function.update_of_ne hsid] using hcl')
          exact ⟨h1, ⟨rec, pw,
            by simpa only [Function.update_of_ne (pakeKey_ne_of_ne hsid)] using hfs,
            huid, hpw, hmem.imp id (hhk_sub _), hfr, hco, hcf, hbo⟩, fun h => hact_sub _ (hact h)⟩
      freshKeyAgree := fun sid' r0 r1 k0 k1 hfm h0' h1' ho0 ho1 => by
        simp only [Function.update_of_ne (hne01 sid')] at h0'
        rcases eq_or_ne sid' sid with rfl | hsid
        · rcases Option.some.inj (by simpa using h1') with rfl
          exact hfka_self r0 k0 k1 hfm h0' ho0 ho1
        · exact hinv.freshKeyAgree sid' r0 r1 k0 k1 (hfm_ne sid' hsid ▸ hfm) h0'
            (by simpa only [Function.update_of_ne (pakeKey_ne_of_ne hsid)] using h1') ho0 ho1
      freshSvrKey := fun sid' sv r0 k0 hsv hfr' h0' ho0 => by
        simp only [Function.update_of_ne (hne01 sid')] at h0'
        rcases eq_or_ne sid' sid with rfl | hsid
        · exact hfsk_self sv r0 k0 hsv hfr' h0' ho0
        · rw [hfm_ne sid' hsid]
          exact hinv.freshSvrKey sid' sv r0 k0 hsv hfr' h0' ho0
      freshClKey := fun sid' cl r1 k1 hcl hfr' h1' ho1 => by
        rcases eq_or_ne sid' sid with rfl | hsid
        · rcases Option.some.inj (by simpa using h1') with rfl
          exact hfck_self cl k1 (by simpa using hcl) hfr' ho1
        · rw [hfm_ne sid' hsid]
          exact hinv.freshClKey sid' cl r1 k1 (by simpa only [Function.update_of_ne hsid] using hcl)
            hfr' (by simpa only [Function.update_of_ne (pakeKey_ne_of_ne hsid)] using h1') ho1
      pakeOrderMem := fun k hk => by
        rcases hpo k hk with hk' | ⟨rfl, hsome⟩
        · obtain ⟨h0', h1'⟩ := hinv.pakeOrderMem k hk'
          refine ⟨h0', fun hp1 => ?_⟩
          rcases eq_or_ne k.sid sid with heq | hsid
          · simp only [heq, Function.update_self]
            cases hscv : scVal with
            | some _ => rfl
            | none => exact absurd (h1' hp1) (by simp [heq, hsc_none hscv])
          · simpa only [Function.update_of_ne hsid] using h1' hp1
        · exact ⟨fun h => by simp at h, fun _ => by simp [hsome]⟩
      blindTagCInv := fun sid' tag' htc => by
        obtain ⟨hact, hsv, hmiss⟩ := hinv.blindTagCInv sid' tag' htc
        refine ⟨hact_sub _ hact, hsv, fun hnt hfm cl b₁ hcl hbn => ?_⟩
        rcases eq_or_ne sid' sid with rfl | hsid
        · exact htagC_self tag' cl b₁ htc hnt hfm (by simpa using hcl) hbn
        · exact hmiss (hth hnt) (hfm_ne sid' hsid ▸ hfm) cl b₁
            (by simpa only [Function.update_of_ne hsid] using hcl) hbn }

/-! ### 2. `ghostEvalRO` preserves `GhostInv` -/

private theorem ghostInv_ro_move (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (v : List Bool)
    (g : GhostState) (hinv : GhostInv C g) (ha : g.e.roCache.lookup hq = none)
    (ec eb : Bool)
    (hfileFixed : ∀ u pw sf', (0 : Fin 2) ∈ C → g.e.files u = some (pw, sf') →
      ((hq, v) :: g.e.roCache).lookup { uid := u, salt := sf'.salt, pw := pw } = some sf'.rw ∨
      Function.update g.fixedRO hq none { uid := u, salt := sf'.salt, pw := pw } = some sf'.rw)
    (hknownNodup : ec = false →
      (((hq, v) :: g.e.roCache).map Prod.snd ++
        (g.honestKeys.filter (· != hq)).filterMap (Function.update g.fixedRO hq none)).Nodup)
    (hblind : ∀ q' rwG, (q', rwG) ∈ g.blindGuesses →
      Function.update g.fixedRO hq none q' = none ∧
      ((((hq, v) :: g.e.roCache).lookup q').isSome ∨ q' ∈ g.honestKeys.filter (· != hq)) ∧
      (eb = false → ((hq, v) :: g.e.roCache).lookup q' ≠ some rwG)) :
    GhostInv C
      { g with
        e := { g.e with roCache := (hq, v) :: g.e.roCache }
        fixedRO := Function.update g.fixedRO hq none
        honestKeys := g.honestKeys.filter (· != hq)
        eagerROColl := ec, eagerBlindHit := eb } := by
  have hnmA : hq ∉ g.e.roCache.map Prod.fst := by
    intro hm
    rcases List.mem_map.mp hm with ⟨⟨q', v'⟩, hmem, rfl⟩
    exact absurd rfl (bne_iff_ne.mp (List.lookup_eq_none_iff.mp ha (q', v') hmem))
  have hroMemPres : ∀ q, ((g.e.roCache.lookup q).isSome ∨ q ∈ g.honestKeys) →
      ((((hq, v) :: g.e.roCache).lookup q).isSome ∨ q ∈ g.honestKeys.filter (· != hq)) := by
    intro q hq'
    by_cases hqk : q = hq
    · subst hqk
      exact Or.inl (by simp)
    · rcases hq' with hl | hr
      · exact Or.inl (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] using hl)
      · exact Or.inr (List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr hqk⟩)
  exact
    { nodupCache := List.nodup_cons.mpr ⟨hnmA, hinv.nodupCache⟩
      nodupHonest := hinv.nodupHonest.filter _
      disjRO := fun q hq' hmem => by
        obtain ⟨hmk, hne⟩ := List.mem_filter.mp hmem
        rw [bne_iff_ne] at hne
        simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hne] at hq'
        exact hinv.disjRO q hq' hmk
      fixedSub := fun q hq' => by
        by_cases hqk : q = hq
        · subst hqk
          simp at hq'
        · simp only [Function.update_of_ne hqk] at hq'
          exact List.mem_filter.mpr ⟨hinv.fixedSub q hq', bne_iff_ne.mpr hqk⟩
      fixedFile := fun q val hw => by
        by_cases hqk : q = hq
        · subst hqk
          simp at hw
        · simp only [Function.update_of_ne hqk] at hw
          exact hinv.fixedFile q val hw
      fileRO := fun u pw sf' hf => hroMemPres _ (hinv.fileRO u pw sf' hf)
      fileFixed := hfileFixed, simSvr := hinv.simSvr, fSvr := hinv.fSvr, fCl := hinv.fCl
      simCl := fun sid cl hcl => by
        obtain ⟨h1, ⟨rec, pw, hfs, huid, hpw', hmem, hfr, hco, hcf, hbn⟩, hact⟩ :=
          hinv.simCl sid cl hcl
        exact ⟨h1, ⟨rec, pw, hfs, huid, hpw', hroMemPres _ hmem, hfr, hco, hcf, hbn⟩, hact⟩
      nodupActive := hinv.nodupActive, freshKeyAgree := hinv.freshKeyAgree
      freshSvrKey := hinv.freshSvrKey, freshClKey := hinv.freshClKey
      pakeOrderMem := hinv.pakeOrderMem, knownNodup := hknownNodup
      blindGuessesInv := hblind, blindTagSInv := hinv.blindTagSInv
      blindTagCInv := hinv.blindTagCInv }

/-- `ghostEvalRO` preserves `GhostInv`. -/
theorem ghostEvalRO_preserves_ghostInv (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (hinv : GhostInv C g)
    (v : List Bool) (g' : GhostState)
    (hm : (v, g') ∈ (ghostEvalRO outLen κ C hq g).support) :
    GhostInv C g' := by
  cases ha : g.e.roCache.lookup hq with
  | some w => exact ghostInv_of_pure_self hinv (by simpa only [ghostEvalRO, ha] using hm)
  | none =>
    by_cases hmf : (0 : Fin 2) ∈ C ∧ ∃ pwReg sf, g.e.files hq.uid = some (pwReg, sf) ∧
        sf.salt = hq.salt ∧ hq.pw = pwReg
    · rcases hmf with ⟨h0, pwReg, sf, hgf, hsalt, hpw⟩
      simp only [ghostEvalRO, ha, h0, ↓reduceIte, hgf, hsalt, hpw, and_self] at hm
      supp_cases hm
      have hqeq : ({ uid := hq.uid, salt := sf.salt, pw := pwReg } : PAKEtoAPAKEHashQuery) = hq :=
        by cases hq; dsimp only at hsalt hpw; simp [hsalt, hpw]
      have hfix : g.fixedRO hq = some sf.rw := by
        simpa [hqeq, ha] using hinv.fileFixed hq.uid pwReg sf h0 hgf
      have hqK : hq ∈ g.honestKeys := hinv.fixedSub hq (by simp [hfix])
      refine ghostInv_ro_move C hq sf.rw g hinv ha g.eagerROColl g.eagerBlindHit ?_ ?_ ?_
      · intro u pw sf' h0' hf
        by_cases hqk : ({ uid := u, salt := sf'.salt, pw := pw } : PAKEtoAPAKEHashQuery) = hq
        · rcases congrArg PAKEtoAPAKEHashQuery.uid hqk with rfl
          rcases Prod.mk.inj (Option.some.inj (hgf.symm.trans hf)) with ⟨rfl, rfl⟩
          exact Or.inl (by simp [hqk])
        · exact (hinv.fileFixed u pw sf' h0' hf).imp
            (fun hl => by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] using hl)
            (fun hr => by simpa [Function.update_of_ne hqk] using hr)
      · intro hnc
        exact (ghost_roOutputs_move_perm g hinv.nodupHonest g.fixedRO hq sf.rw hqK
          hfix).nodup_iff.mpr (hinv.knownNodup hnc)
      · intro q' rwG hbg
        obtain ⟨hfx, hmem, hmiss⟩ := hinv.blindGuessesInv q' rwG hbg
        have hne : q' ≠ hq := fun h => by subst h; rw [hfx] at hfix; cases hfix
        refine ⟨by simp only [Function.update_of_ne hne]; exact hfx,
          hmem.imp (fun hl => by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hne] using hl)
            (fun hr => List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr hne⟩),
          fun hnb => by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hne] using hmiss hnb⟩
    · rw [ghostEvalRO_of_not_exposed outLen κ C hq g ha hmf] at hm
      supp_cases hm with ⟨w, _, rfl, rfl⟩
      have hfix_none : g.fixedRO hq = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun val hfx => by
          obtain ⟨h0, pw', sf', hf', hs', hp', _⟩ := hinv.fixedFile hq val hfx
          exact hmf ⟨h0, pw', sf', hf', hs', hp'⟩
      refine ghostInv_ro_move C hq w g hinv ha _ _ ?_ ?_ ?_
      · intro u pw sf' h0' hf
        have hne : ({ uid := u, salt := sf'.salt, pw := pw } : PAKEtoAPAKEHashQuery) ≠ hq :=
          fun heq => by
            rcases congrArg PAKEtoAPAKEHashQuery.uid heq with rfl
            exact hmf ⟨h0', pw, sf', hf, congrArg PAKEtoAPAKEHashQuery.salt heq,
              (congrArg PAKEtoAPAKEHashQuery.pw heq).symm⟩
        exact (hinv.fileFixed u pw sf' h0' hf).imp
          (fun hl => by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hne] using hl)
          (fun hr => by simpa [Function.update_of_ne hne] using hr)
      · intro hnc
        rcases Bool.or_eq_false_iff.mp hnc with ⟨hnc1, hnc2⟩
        have hcongr :
            (g.honestKeys.filter (· != hq)).filterMap (Function.update g.fixedRO hq none) =
            g.honestKeys.filterMap g.fixedRO := by
          induction g.honestKeys with
          | nil => rfl
          | cons hd tl ih =>
            rcases eq_or_ne hd hq with rfl | heq
            · simp [hfix_none, ih]
            · simp [bne_iff_ne.mpr heq, List.filterMap_cons, Function.update_of_ne heq, ih]
        rw [hcongr]
        simpa only [List.map_cons, List.cons_append, List.nodup_cons] using
          ⟨decide_eq_false_iff_not.mp hnc2, hinv.knownNodup hnc1⟩
      · intro q' rwG hbg
        obtain ⟨hfx, hmem, hmiss⟩ := hinv.blindGuessesInv q' rwG hbg
        rcases eq_or_ne q' hq with rfl | hqk
        · refine ⟨by simp, Or.inl (by simp), fun hnb heq => ?_⟩
          rcases Bool.or_eq_false_iff.mp hnb with ⟨_, hnb2⟩
          rcases Option.some.inj (by simpa [List.lookup_cons] using heq) with rfl
          have htr : (g.blindGuesses.any fun p => p.1 == q' && p.2 == w) = true :=
            List.any_eq_true.mpr ⟨(q', w), hbg, by simp⟩
          exact Bool.false_ne_true (hnb2.symm.trans htr)
        · refine ⟨by simp only [Function.update_of_ne hqk]; exact hfx,
            hmem.imp (fun hl => by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] using hl)
              (fun hr => List.mem_filter.mpr ⟨hr, bne_iff_ne.mpr hqk⟩),
            fun hnb => by
              simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] using
                hmiss (Bool.or_eq_false_iff.mp hnb).1⟩

/-! ### 3. Party-input `ghostStep` preserves `GhostInv` -/

/-- Inserting a fresh password file for an unregistered `uid` with `salt ∉ g.allROSalts` preserves
`GhostInv C` for any resulting `saltBad` flag `sb'`. -/
theorem ghostInv_storePwdFile_fresh (C : Finset (Fin 2)) (uid : APAKEUserId)
    (pw salt rw_e rw : List Bool) (g : GhostState) (hinv : GhostInv C g)
    (hgf : g.e.files uid = none) (hhit : salt ∉ g.allROSalts)
    (h0eq : (0 : Fin 2) ∈ C → rw_e = rw) (sb' : Bool) :
    let hq : PAKEtoAPAKEHashQuery := { uid := uid, salt := salt, pw := pw }
    GhostInv C
      { g with
        e := { g.e with files := Function.update g.e.files uid (some (pw, { salt, rw := rw_e })) }
        fixedRO := if (0 : Fin 2) ∈ C then Function.update g.fixedRO hq (some rw) else g.fixedRO
        honestKeys := hq :: g.honestKeys
        saltBad := sb'
        eagerROColl := g.eagerROColl ||
          (decide ((0 : Fin 2) ∈ C) && decide (rw ∈ g.knownROOutputs)) } := by
  intro hq
  obtain ⟨ha_none, hk_nm⟩ := notMem_ro_of_notMem_allROSalts (hq := hq) hhit
  have hinv1 := ghostInv_cons_honestKey hinv ha_none hk_nm
  have hne_uid (u pw' sf') (hf : g.e.files u = some (pw', sf')) : u ≠ uid :=
    fun hu => by cases (hu ▸ hgf).symm.trans hf
  set g1 : GhostState :=
    { g with
      e := { g.e with files := Function.update g.e.files uid (some (pw, { salt, rw := rw_e })) }
      fixedRO := if (0 : Fin 2) ∈ C then Function.update g.fixedRO hq (some rw) else g.fixedRO
      honestKeys := hq :: g.honestKeys, saltBad := sb'
      eagerROColl := g.eagerROColl ||
        (decide ((0 : Fin 2) ∈ C) && decide (rw ∈ g.knownROOutputs)) }
  have hfm_eq := GhostState.isFreshMatch_update_files_of_none hinv hgf pw { salt, rw := rw_e }
    g1.fixedRO g1.honestKeys sb' g1.eagerROColl
  exact
    ({ nodupCache := hinv1.nodupCache, nodupHonest := hinv1.nodupHonest, disjRO := hinv1.disjRO
       fSvr := hinv1.fSvr, fCl := hinv1.fCl, simCl := hinv1.simCl
       nodupActive := hinv1.nodupActive, pakeOrderMem := hinv1.pakeOrderMem
       fixedSub := fun q hq' => by
         rcases eq_or_ne q hq with rfl | hqk
         · exact List.mem_cons_self ..
         · dsimp only [g1] at hq'
           split_ifs at hq' <;>
             exact hinv1.fixedSub q (by simpa [Function.update_of_ne hqk] using hq')
       fixedFile := fun q val hv => by
         dsimp only [g1] at hv ⊢
         split_ifs at hv with h0
         · rcases eq_or_ne q hq with rfl | hqk
           · exact ⟨h0, pw, { salt, rw := rw_e }, by simp [hq], rfl, rfl,
               by simpa [h0eq h0] using hv⟩
           · obtain ⟨_, pwR, sfR, hfR, hsR, hpR, hrR⟩ :=
               hinv.fixedFile q val (by rwa [Function.update_of_ne hqk] at hv)
             exact ⟨h0, pwR, sfR, by rwa [Function.update_of_ne (hne_uid q.uid _ _ hfR)],
               hsR, hpR, hrR⟩
         · exact absurd (hinv.fixedFile q val hv).1 h0
       fileRO := fun u pw' sf' hf => by
         rcases eq_or_ne u uid with rfl | hu
         · rcases Prod.mk.inj (Option.some.inj (by simpa [g1] using hf)) with ⟨rfl, rfl⟩
           exact Or.inr (List.mem_cons_self ..)
         · exact hinv1.fileRO u pw' sf' (by simpa [g1, Function.update_of_ne hu] using hf)
       fileFixed := fun u pw' sf' h0 hf => by
         simp only [g1, h0, ↓reduceIte] at hf ⊢
         rcases eq_or_ne u uid with rfl | hu
         · rcases Prod.mk.inj (Option.some.inj (by simpa using hf)) with ⟨rfl, rfl⟩
           exact Or.inr (by simp [hq, h0eq h0])
         · have hne : ({ uid := u, salt := sf'.salt, pw := pw' } : PAKEtoAPAKEHashQuery) ≠ hq :=
             fun h => hu (congrArg PAKEtoAPAKEHashQuery.uid h)
           exact (hinv.fileFixed u pw' sf' h0 (by rwa [Function.update_of_ne hu] at hf)).imp id
             fun hr => by rwa [Function.update_of_ne hne]
       simSvr := fun sid sv hsv => by
         obtain ⟨h0, ⟨pw', sf', hfs, hs'⟩, hrec, hact⟩ := hinv.simSvr sid sv hsv
         exact ⟨h0, ⟨pw', sf', by simp [g1, Function.update_of_ne (hne_uid sv.uid _ _ hfs), hfs],
           hs'⟩, hrec, hact⟩
       freshKeyAgree := fun sid r0 r1 k0 k1 hfm =>
         hinv.freshKeyAgree sid r0 r1 k0 k1 (hfm_eq sid ▸ hfm)
       freshSvrKey := fun sid sv r0 k0 hsv hfr h0 ho =>
         (hfm_eq sid).symm ▸ hinv.freshSvrKey sid sv r0 k0 hsv hfr h0 ho
       freshClKey := fun sid cl r1 k1 hcl hfr h1 ho =>
         (hfm_eq sid).symm ▸ hinv.freshClKey sid cl r1 k1 hcl hfr h1 ho
       knownNodup := fun hnc => by
         by_cases h0 : (0 : Fin 2) ∈ C
         · simp only [g1, GhostState.knownROOutputs, h0, decide_true, ↓reduceIte, Bool.true_and,
             Bool.or_eq_false_iff, List.filterMap_cons, Function.update_self] at hnc ⊢
           rw [List.filterMap_congr rfl fun x hx =>
             Function.update_of_ne (show x ≠ hq from fun h => hk_nm (h ▸ hx)) _ _]
           exact List.perm_middle.nodup_iff.mpr
             (List.nodup_cons.mpr ⟨decide_eq_false_iff_not.mp hnc.2, hinv.knownNodup hnc.1⟩)
         · simpa [GhostState.knownROOutputs, g1, h0] using
             hinv1.knownNodup (by simpa [g1, h0] using hnc)
       blindGuessesInv := fun q' rwG hbg => by
         obtain ⟨hfx, hmem, hmiss⟩ := hinv1.blindGuessesInv q' rwG hbg
         have hne : q' ≠ hq := fun h =>
           ((h ▸ hinv.blindGuessesInv q' rwG hbg).2.1).elim (by simp [ha_none]) hk_nm
         exact ⟨by simp only [g1]; update_simp [hne]; exact hfx, hmem, hmiss⟩
       blindTagSInv := fun sid tagS hts => (hinv.blindTagSInv sid tagS hts).imp id fun ⟨hcl, m⟩ =>
         ⟨hcl, fun hnt hfm => m hnt (hfm_eq sid ▸ hfm)⟩
       blindTagCInv := fun sid tagC htc => (hinv.blindTagCInv sid tagC htc).imp id fun ⟨hsv, m⟩ =>
         ⟨hsv, fun hnt hfm => m hnt (hfm_eq sid ▸ hfm)⟩ } : GhostInv C g1)

/-- `storePwdFile` preserves `GhostInv` while `saltBad` remains `false`. -/
theorem ghostStep_storePwdFile_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (uid : APAKEUserId) (pw : List Bool)
    (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inl (i, .storePwdFile uid pw))) (g' : GhostState)
    (hm : (a, g') ∈
      (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, .storePwdFile uid pw)) g).support)
    (hgood' : g'.saltBad = false) :
    GhostInv C g' := by
  dsimp only [ghostStep] at hm
  refine ghostInv_of_ite_pure_self hinv hm fun _ hm => ?_
  cases hgf : g.e.files uid with
  | some _ => exact ghostInv_of_pure_self hinv (by simpa only [hgf] using hm)
  | none =>
    simp only [hgf] at hm
    supp_cases hm with ⟨salt, _, rw, _, rfl, rfl⟩
    have hsalt_nm : salt ∉ g.allROSalts :=
      decide_eq_false_iff_not.mp (Bool.or_eq_false_iff.mp hgood').2
    obtain ⟨ha_none, hk_nm⟩ :=
      notMem_ro_of_notMem_allROSalts (hq := { uid := uid, salt := salt, pw := pw }) hsalt_nm
    have hinv' := ghostInv_storePwdFile_fresh C uid pw salt rw rw g hinv hgf hsalt_nm
      (fun _ => rfl) (g.saltBad || decide (salt ∈ g.allROSalts))
    by_cases h0 : (0 : Fin 2) ∈ C <;> simpa [ha_none, hk_nm, h0] using hinv'

/-- `serverSession` preserves `GhostInv`. -/
theorem ghostStep_serverSession_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (sid : PAKESessionId) (uid : APAKEUserId)
    (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inl (i, .serverSession sid uid))) (g' : GhostState)
    (hm : (a, g') ∈
      (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, .serverSession sid uid)) g).support) :
    GhostInv C g' := by
  dsimp only [ghostStep] at hm
  refine ghostInv_of_ite_pure_self hinv hm fun hi hm => ?_
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte] at hm
    cases hgf : g.e.files uid with
    | none => exact ghostInv_of_pure_self hinv (by simpa only [hgf] using hm)
    | some x =>
      rcases x with ⟨pw, sf⟩
      cases hfs : g.e.fSessions (PAKESessionKey.mk 0 sid) with
      | some _ => exact ghostInv_of_pure_self hinv (by simpa only [hgf, hfs] using hm)
      | none =>
        simp only [hgf, hfs] at hm
        supp_cases hm
        have hss_none : g.e.simServers sid = none :=
          Option.eq_none_iff_forall_ne_some.mpr fun sv hss => by
            obtain ⟨_, _, ⟨rec, hfr, _⟩, _⟩ := hinv.simSvr sid sv hss
            rw [hfs] at hfr
            cases hfr
        exact ghostInv_server_step hinv sid (fun _ => pakeOrder_append_mem)
          hinv.nodupActive (fun _ => id) id hinv.blindGuessesInv
          ⟨hi, ⟨pw, sf, hgf, rfl⟩, ⟨rfl, rfl, (fun _ => rfl), (fun h => by cases h),
            (by simp), (fun _ => rfl)⟩, (fun h => by simp at h)⟩
          (fun _ _ _ _ _ ho0 _ => by simp at ho0)
          (fun _ _ ho0 => by simp at ho0)
          (fun cl r1 k1 hcl hfr h1 ho1 => by
            obtain ⟨⟨sv, hsv, _⟩, _⟩ :=
              isFreshMatch_status (hinv.freshClKey sid cl r1 k1 hcl hfr h1 ho1)
            rw [hss_none] at hsv
            cases hsv)
          (fun _ _ _ _ _ hbn => by simp at hbn)
          (fun hfm_ne sid' tagC htc => by
            obtain ⟨hact, ⟨sv', hsv', hbn, hnc⟩, hmiss⟩ := hinv.blindTagCInv sid' tagC htc
            have hne : sid' ≠ sid := fun h => by rw [h, hss_none] at hsv'; cases hsv'
            exact ⟨hact, ⟨sv', by rw [Function.update_of_ne hne]; exact hsv', hbn, hnc⟩,
              fun hnt hfm => hmiss hnt (hfm_ne sid' hne ▸ hfm)⟩)
  · exact ghostInv_of_pure_self hinv (by simpa only [hi0, ↓reduceIte] using hm)

/-- `clientSession` preserves `GhostInv`. -/
theorem ghostStep_clientSession_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (sid : PAKESessionId) (uid : APAKEUserId)
    (pw : List Bool) (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inl (i, .clientSession sid uid pw))) (g' : GhostState)
    (hm : (a, g') ∈
      (ghostStep saltLen outLen keyLen kcLen κ C
        (.inl (i, .clientSession sid uid pw)) g).support) :
    GhostInv C g' := by
  dsimp only [ghostStep] at hm
  refine ghostInv_of_ite_pure_self hinv hm fun hi hm => ?_
  by_cases hi1 : i = 1
  · subst hi1
    simp only [↓reduceIte] at hm
    cases hfs : g.e.fSessions (PAKESessionKey.mk 1 sid) with
    | some _ => exact ghostInv_of_pure_self hinv (by simpa only [hfs] using hm)
    | none =>
      simp only [hfs] at hm
      supp_cases hm
      have hsc_none : g.e.simClients sid = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun cl hsc => by
          obtain ⟨_, ⟨rec, _, hfr, _⟩, _⟩ := hinv.simCl sid cl hsc
          rw [hfs] at hfr
          cases hfr
      have hsc_upd : Function.update g.e.simClients sid none = g.e.simClients :=
        Function.update_eq_self_iff.mpr hsc_none.symm
      have hres := ghostInv_client_step hinv sid (scVal := none)
        (rec1' := { uid := uid, password := some pw }) (po' := g.e.pakeOrder)
        (hk' := g.honestKeys) (act' := g.activeSids) (bg' := g.blindGuesses)
        (tagS' := g.blindTagS) (th' := g.eagerTagHit)
        (fun _ => hsc_none) hinv.nodupHonest (fun _ => id) hinv.disjRO hinv.knownNodup
        (fun _ hk => Or.inl hk) hinv.nodupActive (fun _ => id) id hinv.blindGuessesInv
        ⟨hi, by simp, fun _ => ⟨rfl, rfl⟩⟩ (fun _ h => by cases h)
        (fun _ _ _ _ _ _ ho1 => by simp at ho1)
        (fun sv r0 k0 hsv hfr h0 ho0 => by
          obtain ⟨_, cl, hcl, _⟩ :=
            isFreshMatch_status (hinv.freshSvrKey sid sv r0 k0 hsv hfr h0 ho0)
          rw [hsc_none] at hcl
          cases hcl)
        (fun _ _ h => by cases h)
        (fun hfm_ne sid' tagS hts => by
          obtain ⟨hact, ⟨cl', hcl', hbn, hnc⟩, hmiss⟩ := hinv.blindTagSInv sid' tagS hts
          have hne : sid' ≠ sid := fun h => by rw [h, hsc_none] at hcl'; cases hcl'
          exact ⟨hact, ⟨cl', by rw [Function.update_of_ne hne]; exact hcl', hbn, hnc⟩,
            fun hnt hfm => hmiss hnt (hfm_ne sid' hne ▸ hfm)⟩)
        (fun _ _ _ _ _ _ h => by cases h)
      simpa only [hsc_upd] using hres
  · exact ghostInv_of_pure_self hinv (by simpa only [hi1, ↓reduceIte] using hm)

/-! ### 4. Outer-network `ghostStep` preserves `GhostInv` -/

/-- `deliverSalt` preserves `GhostInv`. -/
theorem ghostStep_deliverSalt_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (salt : List Bool)
    (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inr (.inr (.outer (.deliverSalt sid salt))))) (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.outer (.deliverSalt sid salt)))) g).support) :
    GhostInv C g' := by
  dsimp only [ghostStep] at hm
  refine ghostInv_of_ite_pure_self hinv hm fun h1 hm => ?_
  cases hsc : g.e.simClients sid with
  | some _ => exact ghostInv_of_pure_self hinv (by simpa only [hsc] using hm)
  | none =>
    simp only [hsc] at hm
    cases hfs : g.e.fSessions (PAKESessionKey.mk 1 sid) with
    | none => exact ghostInv_of_pure_self hinv (by simpa only [hfs] using hm)
    | some rec =>
      simp only [hfs] at hm
      supp_cases hm
      obtain ⟨_, hpws, hfr_rec⟩ := hinv.fCl sid rec hfs
      obtain ⟨hrec_st, hrec_out⟩ := hfr_rec hsc
      rcases Option.isSome_iff_exists.mp hpws with ⟨pw, hpw⟩
      set hq : PAKEtoAPAKEHashQuery :=
        { uid := rec.uid, salt := salt, pw := rec.password.getD [] }
      have hq_eq : hq = { uid := rec.uid, salt := salt, pw := pw } := by simp [hq, hpw]
      set g1 : GhostState :=
        { g with honestKeys := if !((g.e.roCache.lookup hq).isSome || decide (hq ∈ g.honestKeys))
            then hq :: g.honestKeys else g.honestKeys }
      have hinv1 : GhostInv C g1 := by
        dsimp only [g1]
        split_ifs with hk
        · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Option.isSome_eq_false_iff,
            Option.isNone_iff_eq_none, decide_eq_false_iff_not] at hk
          exact ghostInv_cons_honestKey hinv hk.1 hk.2
        · exact hinv
      have hhq_mem : (g1.e.roCache.lookup hq).isSome ∨ hq ∈ g1.honestKeys := by
        dsimp only [g1]
        by_cases hk : ((g.e.roCache.lookup hq).isSome || decide (hq ∈ g.honestKeys)) = true
        · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simpa [Bool.or_eq_true] using hk
        · simp only [Bool.eq_false_iff.mpr hk, Bool.not_false, ↓reduceIte]
          exact Or.inr (List.mem_cons_self ..)
      have hfs_upd : Function.update g1.e.fSessions (PAKESessionKey.mk 1 sid) (some rec) =
          g1.e.fSessions := Function.update_eq_self_iff.mpr hfs.symm
      have hres := ghostInv_client_step hinv1 sid
        (scVal := some { uid := rec.uid, salt := salt }) (rec1' := rec)
        (po' := if PAKESessionKey.mk 1 sid ∈ g.e.pakeOrder then g.e.pakeOrder
          else g.e.pakeOrder ++ [PAKESessionKey.mk 1 sid])
        (hk' := g1.honestKeys) (act' := g.activeSids) (bg' := g.blindGuesses)
        (tagS' := g.blindTagS) (th' := g.eagerTagHit) (fun h => by cases h)
        hinv1.nodupHonest (fun _ => id) hinv1.disjRO hinv1.knownNodup
        (fun _ hk => (pakeOrder_append_mem hk).imp id fun h => ⟨h, rfl⟩)
        hinv1.nodupActive (fun _ => id) id hinv1.blindGuessesInv
        ⟨h1, hpws, fun h => by cases h⟩
        (fun cl hcl => by
          cases hcl
          exact ⟨h1, ⟨pw, rfl, hpw, hq_eq ▸ hhq_mem, (fun _ => hrec_st), (fun h => by cases h),
            (by simp [hrec_out]), (fun _ => hrec_out)⟩, fun h => by simp at h⟩)
        (fun _ _ _ _ _ _ ho1 => by rw [hrec_out] at ho1; cases ho1)
        (fun sv r0 k0 hsv hfr h0 ho0 => by
          obtain ⟨_, cl, hcl, _⟩ :=
            isFreshMatch_status (hinv1.freshSvrKey sid sv r0 k0 hsv hfr h0 ho0)
          rw [hsc] at hcl
          cases hcl)
        (fun _ _ _ _ ho1 => by rw [hrec_out] at ho1; cases ho1)
        (fun hfm_ne sid' tagS hts => by
          obtain ⟨hact, ⟨cl', hcl', hbn, hnc⟩, hmiss⟩ := hinv1.blindTagSInv sid' tagS hts
          have hne : sid' ≠ sid := fun h => by rw [h, hsc] at hcl'; cases hcl'
          exact ⟨hact, ⟨cl', by rw [Function.update_of_ne hne]; exact hcl', hbn, hnc⟩,
            fun hnt hfm => hmiss hnt (hfm_ne sid' hne ▸ hfm)⟩)
        (fun _ cl _ _ _ _ hcl hbn => by cases hcl; simp at hbn)
      simpa only [hfs_upd, g1] using hres

private theorem blindTag_confirm_cons_inv {R : Type} {C : Finset (Fin 2)} {g : GhostState}
    {sid : PAKESessionId} {tag : List Bool} {cond : Bool}
    {oldList : List (PAKESessionId × List Bool)} {recMap : PAKESessionId → Option R}
    {r rNew : R} {pakeBundle : R → Option PAKEKeyBundle} {pakeStatus : R → PAKEStatus}
    {isFreshMatch' : PAKESessionId → Bool} {missProp : PAKESessionId → List Bool → Prop}
    (hfm_eq : ∀ s', isFreshMatch' s' = g.isFreshMatch C s')
    (hrec : recMap sid = some r) (hbnd : pakeBundle rNew = pakeBundle r)
    (hst : pakeStatus rNew = pakeStatus r) (hact_new : cond = true → sid ∈ g.activeSids)
    (hbn_new : cond = true → (pakeBundle r).isSome = true ∧ pakeStatus r ≠ .compromised)
    (hmiss_new : cond = true → g.eagerTagHit = false → isFreshMatch' sid = true → missProp sid tag)
    (hold_inv : ∀ s' t', (s', t') ∈ oldList →
      s' ∈ g.activeSids ∧
      (∃ r', recMap s' = some r' ∧ (pakeBundle r').isSome = true ∧ pakeStatus r' ≠ .compromised) ∧
      (g.eagerTagHit = false → g.isFreshMatch C s' = true → missProp s' t')) :
    ∀ s' t', (s', t') ∈ (if cond then (sid, tag) :: oldList else oldList) →
      s' ∈ g.activeSids ∧
      (∃ r', Function.update recMap sid (some rNew) s' = some r' ∧
        (pakeBundle r').isSome = true ∧ pakeStatus r' ≠ .compromised) ∧
      (g.eagerTagHit = false → isFreshMatch' s' = true → missProp s' t') := by
  intro s' t' hmem
  rcases blindTag_cons_mem hmem with ⟨heq, hcond⟩ | hold
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    obtain ⟨hbn, hnc⟩ := hbn_new hcond
    exact ⟨hact_new hcond, ⟨rNew, by simp, hbnd ▸ hbn, hst ▸ hnc⟩, hmiss_new hcond⟩
  · obtain ⟨hact, ⟨r', hr', hbn', hnc'⟩, hmiss⟩ := hold_inv s' t' hold
    refine ⟨hact, ?_, fun hnt hfm => hmiss hnt (hfm_eq s' ▸ hfm)⟩
    rcases eq_or_ne s' sid with rfl | hne
    · cases Option.some.inj (hrec.symm.trans hr')
      exact ⟨rNew, by simp, hbnd ▸ hbn', hst ▸ hnc'⟩
    · exact ⟨r', by rwa [Function.update_of_ne hne], hbn', hnc'⟩

/-- `deliverServerConfirm` preserves `GhostInv`. -/
theorem ghostStep_deliverServerConfirm_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagS : List Bool)
    (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inr (.inr (.outer (.deliverServerConfirm sid tagS)))))
    (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.outer (.deliverServerConfirm sid tagS)))) g).support) :
    GhostInv C g' := by
  dsimp only [ghostStep] at hm
  refine ghostInv_of_ite_pure_self hinv hm fun h1 hm => ?_
  cases hsc : g.e.simClients sid with
  | none => exact ghostInv_of_pure_self hinv (by simpa only [hsc] using hm)
  | some cl =>
    simp only [hsc] at hm
    refine ghostInv_of_ite_pure_self hinv hm fun hc hm => ?_
    cases hbn : cl.pakeBundle with
    | none => exact ghostInv_of_pure_self hinv (by simpa only [hbn] using hm)
    | some b₁ =>
      simp only [hbn] at hm
      supp_cases hm with ⟨e', he', rfl, rfl⟩
      obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, hmem1, hfr1, hco1, hcf1, _⟩, hact1⟩ :=
        hinv.simCl sid cl hsc
      let eMarked : EagerIdealState := { g.e with
        simClients := Function.update g.e.simClients sid (some { cl with confirmed := true }) }
      obtain ⟨out, rfl, hout_prop⟩ := confirm_dispatch_out (g := g) (eMarked := eMarked)
        (pOther := 0) (key := b₁.key) (compCond := tagS = b₁.kcS) (pRec := g.e.simServers sid)
        (getB := SimServerRec.pakeBundle)
        (P := fun sv b₀ => sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧ sv.salt = cl.salt ∧
          tagS = b₀.kcS)
        (by decide) hfs1 hcf1 hc hfr1 hco1
        (by cases hst : cl.pakeStatus
            · rcases hss : g.e.simServers sid with _ | ⟨_, _, _, _ | _, _⟩ <;>
                simpa only [hst, hss, eMarked, hbn] using he'
            · simpa only [hst, eMarked, hbn] using he'
            · simpa only [hst, eMarked, hbn] using he')
        fun hst h0 sv b₀ hss hsb ⟨hacc_fr, hacc_u, hacc_s, _⟩ => by
          obtain ⟨_, _, ⟨rec0, hfs0, hru0, _, hr0_fr, _⟩, _⟩ := hinv.simSvr sid sv hss
          refine ⟨rec0, pw1, by simpa [partner, eMarked] using hfs0,
            by simp [EagerIdealState.sessionPassword, hpw1],
            hru0.trans (hacc_u.trans huid1.symm), hr0_fr hacc_fr, fun hpw_eq => ?_⟩
          simp only [partner, show (1 : Fin 2) - 1 = 0 by decide,
            EagerIdealState.sessionPassword, eMarked, hru0, hacc_u, ↓reduceIte] at hpw_eq
          simp [GhostState.isFreshMatch, GhostState.clientPw, GhostState.regPw, h0, h1, hss,
            hsc, hfs1, hpw1, hacc_fr, hsb, hst, hbn, hacc_u, hacc_s, beq_iff_eq.mp hpw_eq]
      have hfm_eq : ∀ sid', GhostState.isFreshMatch C { g with
          e := { eMarked with
            fSessions := Function.update eMarked.fSessions (PAKESessionKey.mk 1 sid)
              (some { rec1 with outcome := some out }) }
          blindTagS := if cl.pakeStatus != .compromised &&
              !g.idealAcceptServerConfirm C sid cl b₁ tagS
            then (sid, tagS) :: g.blindTagS else g.blindTagS } sid' =
          g.isFreshMatch C sid' := fun sid' => by
        unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
        by_cases hsid : sid' = sid
        · subst hsid
          cases g.e.simServers sid' <;> simp [eMarked, hsc, hfs1, hpw1]
        · simp only [eMarked, Function.update_of_ne hsid,
            Function.update_of_ne (pakeKey_ne_of_ne hsid)]
      exact ghostInv_client_step hinv sid (fun h => by cases h)
        hinv.nodupHonest (fun _ => id) hinv.disjRO hinv.knownNodup
        (fun _ hk => Or.inl hk) hinv.nodupActive (fun _ => id) id hinv.blindGuessesInv
        ⟨h1, by simp [hpw1], fun h => by cases h⟩
        (fun cl' hcl' => by
          cases hcl'
          exact ⟨h1, ⟨pw1, huid1, hpw1, hmem1, hfr1, hco1, by simp,
            fun h => by simp [hbn] at h⟩, hact1⟩)
        (fun r0 k0 k1 hfm h0 ho0 ho1 => by
          obtain ⟨_, cl', hcl', hcl_fr, _⟩ := isFreshMatch_status (hfm_eq sid ▸ hfm)
          cases Option.some.inj (hsc.symm.trans hcl')
          exact (hout_prop k1 (Option.some.inj ho1) hcl_fr).2 r0 k0
            (by simpa [partner, eMarked] using h0) ho0)
        (fun sv r0 k0 hsv hfr h0 ho0 =>
          (hfm_eq sid).symm ▸ hinv.freshSvrKey sid sv r0 k0 hsv hfr h0 ho0)
        (fun cl' k1 hcl' hfr ho1 => by
          cases hcl'
          exact (hfm_eq sid).symm ▸ (hout_prop k1 (Option.some.inj ho1) hfr).1)
        (fun _ => blindTag_confirm_cons_inv
          (cond := cl.pakeStatus != .compromised && !g.idealAcceptServerConfirm C sid cl b₁ tagS)
          hfm_eq hsc rfl rfl (fun _ => hact1 (by simp [hbn]))
          (fun hr => ⟨by simp [hbn], bne_iff_ne.mp ((Bool.and_eq_true _ _).mp hr).1⟩)
          (fun hr _ hfm sv b₀ hsv hsb heq' => by
            obtain ⟨h0, _, hsv_fr, hcl_fr, huid, hsalt, pw, hcp, hreg⟩ :=
              isFreshMatch_unpack (hfm_eq sid ▸ hfm) hsv hsc
            simp [GhostState.idealAcceptServerConfirm, hcl_fr, h0, hsv, hsb, hsv_fr, huid, hsalt,
              heq', hcp, huid ▸ hreg] at hr)
          hinv.blindTagSInv)
        (fun tagC cl' b₁' htc hnt hfm hcl' hbn' => by
          cases hcl'
          exact (hinv.blindTagCInv sid tagC htc).2.2 hnt (hfm_eq sid ▸ hfm) cl b₁' hsc hbn')

/-- `deliverClientConfirm` preserves `GhostInv`. -/
theorem ghostStep_deliverClientConfirm_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (tagC : List Bool)
    (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inr (.inr (.outer (.deliverClientConfirm sid tagC)))))
    (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.outer (.deliverClientConfirm sid tagC)))) g).support) :
    GhostInv C g' := by
  dsimp only [ghostStep] at hm
  refine ghostInv_of_ite_pure_self hinv hm fun h0 hm => ?_
  cases hss : g.e.simServers sid with
  | none => exact ghostInv_of_pure_self hinv (by simpa only [hss] using hm)
  | some sv =>
    simp only [hss] at hm
    refine ghostInv_of_ite_pure_self hinv hm fun hc hm => ?_
    cases hbn : sv.pakeBundle with
    | none => exact ghostInv_of_pure_self hinv (by simpa only [hbn] using hm)
    | some b₀ =>
      simp only [hbn] at hm
      supp_cases hm with ⟨e', he', rfl, rfl⟩
      obtain ⟨_, ⟨pw0, sf0, hgf0, hsalt0⟩, ⟨rec0, hfs0, huid0, hpw0, hfr0, hco0, hcf0, _⟩,
        hact0⟩ := hinv.simSvr sid sv hss
      let eMarked : EagerIdealState := { g.e with
        simServers := Function.update g.e.simServers sid (some { sv with confirmed := true }) }
      obtain ⟨out, rfl, hout_prop⟩ := confirm_dispatch_out (g := g) (eMarked := eMarked)
        (p := 0) (pOther := 1) (key := b₀.key) (compCond := tagC = b₀.kcC)
        (pRec := g.e.simClients sid) (getB := SimClientRec.pakeBundle)
        (P := fun cl b₁ => cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧ cl.salt = sv.salt ∧
          tagC = b₁.kcC)
        (by decide) hfs0 hcf0 hc hfr0 hco0
        (by cases hst : sv.pakeStatus
            · rcases hsc : g.e.simClients sid with _ | ⟨_, _, _, _ | _, _⟩ <;>
                simpa only [hst, hsc, eMarked, hbn] using he'
            · simpa only [hst, eMarked, hbn] using he'
            · simpa only [hst, eMarked, hbn] using he')
        fun hst h1 cl b₁ hsc hcb ⟨hacc_fr, hacc_u, hacc_s, _⟩ => by
          obtain ⟨_, ⟨rec1, pw1, hfs1, hru1, hpw1, _, hr1_fr, _⟩, _⟩ := hinv.simCl sid cl hsc
          refine ⟨rec1, pw0, by simpa [partner, eMarked] using hfs1,
            by simp [EagerIdealState.sessionPassword, eMarked, huid0, hgf0],
            hru1.trans (hacc_u.trans huid0.symm), hr1_fr hacc_fr, fun hpw_eq => ?_⟩
          simp only [partner, show (1 : Fin 2) - 0 = 1 by decide,
            EagerIdealState.sessionPassword, hpw1, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
            at hpw_eq
          have hpw_eq' : pw0 = pw1 := (Option.some.inj (beq_iff_eq.mp hpw_eq)).symm
          simp [GhostState.isFreshMatch, GhostState.clientPw, GhostState.regPw, h0, h1, hss,
            hsc, hfs1, hpw1, hst, hbn, hacc_fr, hcb, hacc_u, hacc_s, hgf0, hpw_eq']
      have hfm_eq : ∀ sid', GhostState.isFreshMatch C { g with
          e := { eMarked with
            fSessions := Function.update eMarked.fSessions (PAKESessionKey.mk 0 sid)
              (some { rec0 with outcome := some out }) }
          blindTagC := if sv.pakeStatus != .compromised &&
              !g.idealAcceptClientConfirm C sid sv b₀ tagC
            then (sid, tagC) :: g.blindTagC else g.blindTagC } sid' =
          g.isFreshMatch C sid' := fun sid' => by
        unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
        simp only [eMarked,
          Function.update_of_ne (pakeKey_ne_party (show (1 : Fin 2) ≠ 0 by decide) sid' sid)]
        rcases eq_or_ne sid' sid with rfl | hsid
        · cases g.e.simClients sid' <;>
            cases (g.e.fSessions (PAKESessionKey.mk 1 sid')).bind APAKESessionRecord.password <;>
            simp [hss]
        · simp only [Function.update_of_ne hsid]
      exact ghostInv_server_step hinv sid (fun _ hk => Or.inl hk) hinv.nodupActive
        (fun _ => id) id hinv.blindGuessesInv
        ⟨h0, ⟨pw0, sf0, hgf0, hsalt0⟩, ⟨huid0, hpw0, hfr0, hco0, by simp,
          fun h => by simp [hbn] at h⟩, hact0⟩
        (fun r1 k0 k1 hfm h1 ho0 ho1 => by
          obtain ⟨⟨sv', hsv', hsv_fr, _⟩, _⟩ := isFreshMatch_status (hfm_eq sid ▸ hfm)
          cases Option.some.inj (hss.symm.trans hsv')
          exact ((hout_prop k0 (Option.some.inj ho0) hsv_fr).2 r1 k1
            (by simpa [partner, eMarked] using h1) ho1).symm)
        (fun k0 hfr ho0 => (hfm_eq sid).symm ▸ (hout_prop k0 (Option.some.inj ho0) hfr).1)
        (fun cl r1 k1 hcl hfr h1 ho1 =>
          (hfm_eq sid).symm ▸ hinv.freshClKey sid cl r1 k1 hcl hfr h1 ho1)
        (fun tagS b₀' hts hnt hfm hbn' =>
          (hinv.blindTagSInv sid tagS hts).2.2 hnt (hfm_eq sid ▸ hfm) sv b₀' hss hbn')
        (fun _ => blindTag_confirm_cons_inv
          (cond := sv.pakeStatus != .compromised && !g.idealAcceptClientConfirm C sid sv b₀ tagC)
          hfm_eq hss rfl rfl (fun _ => hact0 (by simp [hbn]))
          (fun hr => ⟨by simp [hbn], bne_iff_ne.mp ((Bool.and_eq_true _ _).mp hr).1⟩)
          (fun hr _ hfm cl b₁ hcl hcb heq' => by
            obtain ⟨_, h1, hsv_fr, hcl_fr, huid, hsalt, pw, hcp, hreg⟩ :=
              isFreshMatch_unpack (hfm_eq sid ▸ hfm) hss hcl
            simp [GhostState.idealAcceptClientConfirm, hsv_fr, h1, hcl, hcb, hcl_fr, huid.symm,
              hsalt.symm, hcp, hreg, heq'] at hr)
          hinv.blindTagCInv)

/-! ### 5. `fpake` backdoor `testPwd` and `newKey` preserve `GhostInv` -/

/-- Server (`p = 0`) `testPwd` preserves `GhostInv`. -/
theorem ghostStep_testPwd_server_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (rwGuess : List Bool)
    (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess))))))
    (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess))))) g).support) :
    GhostInv C g' := by
  dsimp only [ghostStep] at hm
  simp only [↓reduceIte] at hm
  refine ghostInv_of_ite_pure_self hinv hm fun h0 hm => ?_
  cases hss : g.e.simServers sid with
  | none => exact ghostInv_of_pure_self hinv (by simpa only [hss] using hm)
  | some sv =>
    simp only [hss] at hm
    by_cases hfr : (sv.pakeStatus == .fresh && sv.pakeBundle.isNone) = true
    · simp only [hfr, ↓reduceIte] at hm
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hfr
      rcases hfr with ⟨hsv_fr, hbn⟩
      obtain ⟨_, ⟨pw0, sf0, hgf0, hsalt0⟩, ⟨rec0, hfs0, huid0, hpw0, hfr0, _, hcf0,
        hbo0⟩, _⟩ := hinv.simSvr sid sv hss
      have hout0 : rec0.outcome = none := hbo0 hbn
      have hreg0 : g.regPw sv.uid = some pw0 := by simp [GhostState.regPw, hgf0]
      let hq₀ : PAKEtoAPAKEHashQuery :=
        { uid := sv.uid, salt := sv.salt, pw := (g.regPw sv.uid).getD [] }
      have hq₀_eq : hq₀ = { uid := sv.uid, salt := sf0.salt, pw := pw0 } := by
        simp [hq₀, hreg0, hsalt0]
      have hbg_inv := blindGuessesInv_cons_ite hinv (cond := (g.e.roCache.lookup hq₀).isNone)
        (hq := hq₀) (rwG := rwGuess) fun hnone =>
        ⟨Option.eq_none_iff_forall_ne_some.mpr fun val hfx =>
            absurd (hinv.fixedFile hq₀ val hfx).1 h0,
          by rw [hq₀_eq]; exact hinv.fileRO sv.uid pw0 sf0 hgf0,
          fun _ => by simp [Option.isNone_iff_eq_none.mp hnone]⟩
      have hupd : ∀ (st rst : PAKEStatus), (st = .fresh → False) →
          (st = .compromised → rst = .compromised) →
          GhostInv C { g with
            e := { g.e with
              fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
                (some { rec0 with status := rst })
              simServers := Function.update g.e.simServers sid
                (some { sv with pakeStatus := st }) }
            blindGuesses := if (g.e.roCache.lookup hq₀).isNone then
              (hq₀, rwGuess) :: g.blindGuesses else g.blindGuesses } := fun st rst hst_nf hst_c =>
        ghostInv_server_step hinv sid (fun _ hk => Or.inl hk) hinv.nodupActive (fun _ => id)
          id hbg_inv
          ⟨h0, ⟨pw0, sf0, hgf0, hsalt0⟩, ⟨huid0, hpw0, (fun h => (hst_nf h).elim), hst_c,
            hcf0, fun _ => hout0⟩, fun h => by simp [hbn] at h⟩
          (fun _ _ _ _ _ ho0 _ => by simp [hout0] at ho0)
          (fun _ hfr' _ => (hst_nf hfr').elim)
          (fun cl r1 k1 hcl hfr' h1 ho1 => by
            obtain ⟨⟨sv', hsv', _, hbn'⟩, _⟩ :=
              isFreshMatch_status (hinv.freshClKey sid cl r1 k1 hcl hfr' h1 ho1)
            rw [hss, Option.some.injEq] at hsv'
            subst hsv'
            simp [hbn] at hbn')
          (fun _ _ _ _ _ hbn' => by rw [hbn] at hbn'; cases hbn')
          (fun hfm_ne sid' tagC htc => by
            obtain ⟨hact, ⟨sv', hsv', hbn', hnc'⟩, hmiss⟩ := hinv.blindTagCInv sid' tagC htc
            have hne : sid' ≠ sid := fun h => by
              rw [h, hss, Option.some.injEq] at hsv'
              subst hsv'
              simp [hbn] at hbn'
            exact ⟨hact, ⟨sv', by rw [Function.update_of_ne hne]; exact hsv', hbn', hnc'⟩,
              fun hnt hfm => hmiss hnt (hfm_ne sid' hne ▸ hfm)⟩)
      cases hfp : findHashPreimage sv.uid sv.salt rwGuess g.e.roCache with
      | some pwG =>
        simp only [hfp, EagerIdealState.applyTestPwd, hfs0, hfr0 hsv_fr, hout0,
          beq_self_eq_true, Option.isNone_none, Bool.and_self, ↓reduceIte,
          EagerIdealState.sessionPassword, huid0, hgf0, Option.map_some] at hm
        supp_cases hm
        by_cases hok : (pwG == pw0) = true
        · simp only [hok, ↓reduceIte]
          simpa only [huid0, hout0] using hupd .compromised .compromised (by decide) (fun _ => rfl)
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          simpa only [huid0, hout0] using hupd .interrupted .interrupted (by decide) (by decide)
      | none =>
        simp only [hfp] at hm
        supp_cases hm
        have hfeq : Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
            (some { rec0 with status := rec0.status }) = g.e.fSessions :=
          Function.update_eq_self_iff.mpr (by simpa using hfs0.symm)
        simpa only [hfeq] using hupd .interrupted rec0.status (by decide) (fun h => by cases h)
    · exact ghostInv_of_pure_self hinv
        (by simpa only [hfr, Bool.false_eq_true, ↓reduceIte] using hm)

/-- Client (`p ≠ 0`) `testPwd` preserves `GhostInv`. -/
theorem ghostStep_testPwd_client_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (hp : p ≠ 0)
    (rwGuess : List Bool) (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))))
    (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) g).support) :
    GhostInv C g' := by
  simp only [ghostStep, hp, ↓reduceIte] at hm
  cases hsc : g.e.simClients sid with
  | none => exact ghostInv_of_pure_self hinv (by simpa only [hsc] using hm)
  | some cl =>
    simp only [hsc] at hm
    by_cases hfr : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = true
    · simp only [hfr, ↓reduceIte] at hm
      rcases (by simpa [Bool.and_eq_true] using hfr :
        cl.pakeStatus = .fresh ∧ cl.pakeBundle = none) with ⟨hcl_fr, hbn⟩
      obtain ⟨h1, ⟨rec1, pw1, hfs1, huid1, hpw1, hmem1, hfr1, _, hcf1, hbo1⟩, _⟩ :=
        hinv.simCl sid cl hsc
      have hout1 : rec1.outcome = none := hbo1 hbn
      have hcpw1 : g.clientPw sid = some pw1 := by simp [GhostState.clientPw, hfs1, hpw1]
      let hq₁ : PAKEtoAPAKEHashQuery := { uid := cl.uid, salt := cl.salt, pw := pw1 }
      let isExp : Bool := if (0 : Fin 2) ∈ C then (g.e.files cl.uid).elim false
          fun x => decide (x.2.salt = cl.salt ∧ x.1 = pw1) else false
      let bg' := if (g.e.roCache.lookup hq₁).isNone && !isExp then (hq₁, rwGuess) :: g.blindGuesses
        else g.blindGuesses
      have hbg_inv := blindGuessesInv_cons_ite hinv
        (cond := (g.e.roCache.lookup hq₁).isNone && !isExp) (hq := hq₁) (rwG := rwGuess)
        fun hcnd => by
          rcases Bool.and_eq_true_iff.mp hcnd with ⟨hc1, hc2⟩
          refine ⟨Option.eq_none_iff_forall_ne_some.mpr fun val hfx => ?_, hmem1,
            fun _ => by simp [Option.isNone_iff_eq_none.mp hc1]⟩
          obtain ⟨h0, _, _, hgfR, hsR, hpR, _⟩ := hinv.fixedFile hq₁ val hfx
          exact absurd (by simp [isExp, h0, hgfR, hsR, hpR.symm, hq₁] : isExp = true)
            (by simpa [Bool.not_eq_true'] using hc2)
      let mkG (fs) (st : PAKEStatus) : GhostState :=
        { g with e := { g.e with fSessions := fs, simClients := (Function.update g.e.simClients sid
            (some { cl with pakeStatus := st })) }, blindGuesses := bg' }
      have hupd (st rst : PAKEStatus) (hst_nf : st = .fresh → False)
          (hst_c : st = .compromised → rst = .compromised) :
          GhostInv C (mkG (Function.update g.e.fSessions (.mk 1 sid)
            (some { rec1 with status := rst })) st) :=
        ghostInv_client_step hinv sid (fun h => by cases h) hinv.nodupHonest (fun _ => id)
          hinv.disjRO hinv.knownNodup (fun _ hk => Or.inl hk) hinv.nodupActive (fun _ => id) id
          hbg_inv ⟨h1, by simp [hpw1], fun h => by cases h⟩
          (fun | _, rfl => ⟨h1, ⟨pw1, huid1, hpw1, hmem1, fun h => (hst_nf h).elim, hst_c, hcf1,
              fun _ => hout1⟩, fun h => by simp [hbn] at h⟩)
          (fun _ _ _ _ _ _ ho1 => by simp [hout1] at ho1)
          (fun sv r0 k0 hsv hfr' h0 ho0 => by
            obtain ⟨_, cl', hcl', _, hbn'⟩ :=
              isFreshMatch_status (hinv.freshSvrKey sid sv r0 k0 hsv hfr' h0 ho0)
            cases Option.some.inj (hsc.symm.trans hcl')
            simp [hbn] at hbn')
          (fun | _, _, rfl, hfr', _ => (hst_nf hfr').elim)
          (fun hfm_ne sid' tagS hts => by
            obtain ⟨hact, ⟨cl', hcl', hbn', hnc'⟩, hmiss⟩ := hinv.blindTagSInv sid' tagS hts
            have hne : sid' ≠ sid := fun h => by
              cases Option.some.inj (hsc.symm.trans (h ▸ hcl'))
              exact absurd hbn' (by simp [hbn])
            exact ⟨hact, ⟨cl', by rwa [Function.update_of_ne hne], hbn', hnc'⟩,
              fun hnt hfm => hmiss hnt (hfm_ne sid' hne ▸ hfm)⟩)
          (fun | _, _, _, _, _, _, rfl, hbn' => by simp [hbn] at hbn')
      have hbranch (b : Bool) : GhostInv C (mkG (Function.update g.e.fSessions (.mk 1 sid)
          (some { rec1 with status := if b then .compromised else .interrupted }))
          (if b then .compromised else .interrupted)) :=
        b.casesOn (hupd .interrupted .interrupted (by decide) (by decide))
          (hupd .compromised .compromised (by decide) (fun _ => rfl))
      simp only [hcpw1, Option.getD_some] at hm
      let useImp : Bool := if (0 : Fin 2) ∈ C then match g.e.files cl.uid with
          | some (_, sf) => sf.salt == cl.salt && sf.rw == rwGuess | none => false else false
      change (a, g') ∈ PMF.support (if useImp = true then _ else _) at hm
      by_cases huse : useImp = true
      · simp only [ite_eq_left huse] at hm
        have h0 : (0 : Fin 2) ∈ C :=
          Classical.byContradiction fun hc => by simp [useImp, hc] at huse
        rcases hgf : g.e.files cl.uid with _ | ⟨pwReg, sf⟩
        · simp [useImp, h0, hgf] at huse
        · simp only [EagerIdealState.applyImpersonate, hgf, hfs1, h0, decide_true, huid1,
            beq_self_eq_true, hfr1 hcl_fr, hout1, Option.isNone_none, Bool.and_self, hpw1,
            ↓reduceIte] at hm
          supp_cases hm
          simpa only [mkG, bg', isExp, hq₁, h0, hgf, Option.elim_some, ↓reduceIte, huid1,
            hpw1, hout1] using hbranch (some pw1 == some pwReg)
      · simp only [ite_eq_right huse] at hm
        cases hfp : findHashPreimage cl.uid cl.salt rwGuess g.e.roCache with
        | none =>
          supp_cases hm [hfp]
          by_cases h0 : (0 : Fin 2) ∈ C <;> cases hgf : g.e.files cl.uid <;>
            simpa only [mkG, bg', isExp, hq₁, h0, hgf, Option.elim_none, Option.elim_some,
              ↓reduceIte, Function.update_eq_self_iff (f := g.e.fSessions)
              (a := PAKESessionKey.mk 1 sid) |>.mpr (by simpa using hfs1.symm)] using
              hupd .interrupted rec1.status (by decide) (fun h => by cases h)
        | some pwG =>
          simp only [hfp, EagerIdealState.applyTestPwd, hfs1, hfr1 hcl_fr, hout1, beq_self_eq_true,
            Option.isNone_none, Bool.and_self, ↓reduceIte, EagerIdealState.sessionPassword,
            show (1 : Fin 2) ≠ 0 by decide, hpw1] at hm
          supp_cases hm
          by_cases h0 : (0 : Fin 2) ∈ C <;> cases hgf : g.e.files cl.uid <;>
            simpa only [mkG, bg', isExp, hq₁, h0, hgf, Option.elim_none, Option.elim_some,
              ↓reduceIte, hpw1, hout1] using hbranch (pwG == pw1)
    · exact ghostInv_of_pure_self hinv (by simpa [hfr] using hm)

/-- Server (`p = 0`) `newKey` preserves `GhostInv`. -/
theorem ghostStep_newKey_server_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (chosen? : Option PAKEKeyBundle)
    (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?))))))
    (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.newKey sid 0 chosen?))))) g).support) :
    GhostInv C g' := by
  dsimp only [ghostStep] at hm
  simp only [↓reduceIte] at hm
  refine ghostInv_of_ite_pure_self hinv hm fun h0 hm => ?_
  cases hss : g.e.simServers sid with
  | none => exact ghostInv_of_pure_self hinv (by simpa only [hss] using hm)
  | some sv =>
    simp only [hss] at hm
    refine ghostInv_of_ite_pure_self hinv hm fun hsome hm => ?_
    supp_cases hm with ⟨b, _, rfl, rfl⟩
    have hbn : sv.pakeBundle = none := Option.not_isSome_iff_eq_none.mp hsome
    obtain ⟨_, hfile0, ⟨rec0, hfs0, huid0, hpw0, hfr0, hco0, hcf0, hbo0⟩, _⟩ :=
      hinv.simSvr sid sv hss
    have hfs_upd : Function.update g.e.fSessions (PAKESessionKey.mk 0 sid) (some rec0) =
        g.e.fSessions := Function.update_eq_self_iff.mpr hfs0.symm
    have hres := ghostInv_server_step hinv sid (rec0' := rec0)
      (sv' := { sv with pakeBundle := some b }) (po' := g.e.pakeOrder)
      (act' := if sid ∈ g.activeSids then g.activeSids else sid :: g.activeSids)
      (bg' := g.blindGuesses) (tagC' := g.blindTagC)
      (th' := g.eagerTagHit || ((sv.pakeStatus != .compromised) &&
        g.blindTagS.any (fun p => p.1 == sid && p.2 == b.kcS)))
      (fun _ hk => Or.inl hk) (nodup_activeSids_insert hinv.nodupActive)
      (fun _ => mem_activeSids_insert) (fun h => (Bool.or_eq_false_iff.mp h).1)
      hinv.blindGuessesInv
      ⟨h0, hfile0, ⟨huid0, hpw0, hfr0, hco0, hcf0, fun h => by cases h⟩,
        fun _ => by split_ifs with hm' <;> simp [hm']⟩
      (fun _ _ _ _ _ ho0 _ => by simp [hbo0 hbn] at ho0)
      (fun _ _ ho0 => by simp [hbo0 hbn] at ho0)
      (fun cl r1 k1 hcl hfr' h1 ho1 => by
        obtain ⟨⟨sv', hsv', _, hbn'⟩, _⟩ :=
          isFreshMatch_status (hinv.freshClKey sid cl r1 k1 hcl hfr' h1 ho1)
        cases Option.some.inj (hss.symm.trans hsv')
        simp [hbn] at hbn')
      (fun tagS b₀' hts hnt hfm hbn' => by
        cases Option.some.inj hbn'
        obtain ⟨⟨sv'', hsv'', hsv_fr, _⟩, _⟩ := isFreshMatch_status hfm
        simp only [Function.update_self, Option.some.injEq] at hsv''
        subst hsv''
        intro heq'
        subst heq'
        have hany : g.blindTagS.any (fun p => p.1 == sid && p.2 == b.kcS) = true :=
          List.any_eq_true.mpr ⟨(sid, b.kcS), hts, by simp⟩
        have hfalse := (Bool.or_eq_false_iff.mp hnt).2
        rw [hsv_fr, hany] at hfalse
        cases hfalse)
      (fun hfm_ne sid' tagC htc => by
        obtain ⟨hact, ⟨sv', hsv', hbn', hnc'⟩, hmiss⟩ := hinv.blindTagCInv sid' tagC htc
        have hne : sid' ≠ sid := fun h => by
          subst h
          cases Option.some.inj (hss.symm.trans hsv')
          simp [hbn] at hbn'
        exact ⟨mem_activeSids_insert hact,
          ⟨sv', by rw [Function.update_of_ne hne]; exact hsv', hbn', hnc'⟩,
          fun hnt hfm => hmiss (Bool.or_eq_false_iff.mp hnt).1 (hfm_ne sid' hne ▸ hfm)⟩)
    simpa only [hfs_upd] using hres

/-- Client (`p ≠ 0`) `newKey` preserves `GhostInv`. -/
theorem ghostStep_newKey_client_inv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (hp : p ≠ 0)
    (chosen? : Option PAKEKeyBundle) (g : GhostState) (hinv : GhostInv C g)
    (a : PAKEtoAPAKELocalExecSpec (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))))
    (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C
      (.inr (.inr (.sub 0 (.inr (.newKey sid p chosen?))))) g).support) :
    GhostInv C g' := by
  dsimp only [ghostStep] at hm
  simp only [hp, ↓reduceIte] at hm
  cases hsc : g.e.simClients sid with
  | none => exact ghostInv_of_pure_self hinv (by simpa only [hsc] using hm)
  | some cl =>
    simp only [hsc] at hm
    refine ghostInv_of_ite_pure_self hinv hm fun hsome hm => ?_
    supp_cases hm with ⟨b, _, rfl, rfl⟩
    obtain ⟨h1, ⟨rec1, pw1, hfs1, huid1, hpw1, hmem1, hfr1, hco1, hcf1, hbo1⟩, _⟩ :=
      hinv.simCl sid cl hsc
    have hbn : cl.pakeBundle = none := Option.not_isSome_iff_eq_none.mp hsome
    have hfs_upd : Function.update g.e.fSessions (PAKESessionKey.mk 1 sid) (some rec1) =
        g.e.fSessions := Function.update_eq_self_iff.mpr hfs1.symm
    rw [← hfs_upd]
    exact ghostInv_client_step hinv sid (fun h => by cases h)
      hinv.nodupHonest (fun _ => id) hinv.disjRO hinv.knownNodup
      (fun _ hk => Or.inl hk) (nodup_activeSids_insert hinv.nodupActive)
      (fun _ => mem_activeSids_insert) (fun h => (Bool.or_eq_false_iff.mp h).1)
      hinv.blindGuessesInv ⟨h1, by simp [hpw1], fun h => by cases h⟩
      (fun cl' hcl' => by
        cases hcl'
        exact ⟨h1, ⟨pw1, huid1, hpw1, hmem1, hfr1, hco1, hcf1, fun h => by cases h⟩,
          fun _ => by split_ifs with hm' <;> simp [hm']⟩)
      (fun _ _ _ _ _ _ ho1 => by simp [hbo1 hbn] at ho1)
      (fun sv r0 k0 hsv hfr' h0 ho0 => by
        obtain ⟨_, cl', hcl', _, hbn'⟩ :=
          isFreshMatch_status (hinv.freshSvrKey sid sv r0 k0 hsv hfr' h0 ho0)
        cases Option.some.inj (hsc.symm.trans hcl')
        simp [hbn] at hbn')
      (fun _ _ _ _ ho1 => by simp [hbo1 hbn] at ho1)
      (fun hfm_ne sid' tagS hts => by
        obtain ⟨hact, ⟨cl', hcl', hbn', hnc'⟩, hmiss⟩ := hinv.blindTagSInv sid' tagS hts
        have hne : sid' ≠ sid := fun h => by
          subst h
          cases Option.some.inj (hsc.symm.trans hcl')
          simp [hbn] at hbn'
        exact ⟨mem_activeSids_insert hact,
          ⟨cl', by rw [Function.update_of_ne hne]; exact hcl', hbn', hnc'⟩,
          fun hnt hfm => hmiss (Bool.or_eq_false_iff.mp hnt).1 (hfm_ne sid' hne ▸ hfm)⟩)
      (fun tagC cl' b₁' htc hnt hfm hcl' hbn' => by
        cases hcl'
        cases Option.some.inj hbn'
        obtain ⟨_, cl'', hcl'', hcl_fr, _⟩ := isFreshMatch_status hfm
        simp only [Function.update_self, Option.some.injEq] at hcl''
        subst hcl''
        intro heq'
        subst heq'
        have hany : g.blindTagC.any (fun p => p.1 == sid && p.2 == b.kcC) = true :=
          List.any_eq_true.mpr ⟨(sid, b.kcC), htc, by simp⟩
        have hfalse := (Bool.or_eq_false_iff.mp hnt).2
        rw [hcl_fr, hany] at hfalse
        cases hfalse)

/-! ### 6. Structural lemmas for `buildMidState` -/

/-- On supported `samplePendingRO` samples, `roLookup q` in `buildMidState` is `some` iff `q` is
in `e.roCache` or `honestKeys`. -/
theorem buildMidState_roLookup_isSome_iff (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (g : GhostState) (hinv : GhostInv C g)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (hro : roFn ∈ (samplePendingRO outLen κ g.pendingRO).support)
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (q : PAKEtoAPAKEHashQuery) :
    ((buildMidState C g roFn extras).roLookup q).isSome = true ↔
      (g.e.roCache.lookup q).isSome = true ∨ q ∈ g.honestKeys := by
  dsimp only [buildMidState, MidState.roLookup]
  cases ha : g.e.roCache.lookup q with
  | some v => simp
  | none =>
    simp only [Option.none_or, Option.isSome_none, Bool.false_eq_true, false_or]
    cases hf : g.fixedRO q with
    | some v =>
      simp only [Option.some_or, Option.isSome_some, true_iff]
      exact hinv.fixedSub q (by simp [hf])
    | none =>
      simp only [Option.none_or]
      constructor
      · intro hs
        by_contra hnm
        have hnp : q ∉ g.pendingRO := fun hp => hnm (List.mem_filter.mp hp).1
        rw [samplePendingRO_apply_of_notMem outLen κ g.pendingRO roFn hro q hnp] at hs
        cases hs
      · intro hm
        have hp : q ∈ g.pendingRO := List.mem_filter.mpr ⟨hm, by simp [hf]⟩
        exact samplePendingRO_isSome_of_mem outLen κ g.pendingRO roFn hro q hp

/-- `allROOutputs` of `buildMidState` is a permutation of
`g.knownROOutputs ++ g.pendingRO.filterMap roFn`. -/
theorem buildMidState_allROOutputs_perm (C : Finset (Fin 2)) (g : GhostState)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :
    List.Perm (buildMidState C g roFn extras).allROOutputs
      (g.knownROOutputs ++ g.pendingRO.filterMap roFn) := by
  dsimp only [buildMidState, MidState.allROOutputs, GhostState.knownROOutputs, GhostState.pendingRO]
  rw [List.append_assoc]
  refine List.Perm.append_left _ ?_
  induction g.honestKeys with
  | nil => exact List.Perm.refl _
  | cons hd tl ih =>
    cases hfd : g.fixedRO hd with
    | some v =>
      simp only [List.filterMap_cons, List.filter_cons, hfd, Option.some_or,
        Option.isNone_some, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact List.Perm.cons v ih
    | none =>
      simp only [List.filterMap_cons, List.filter_cons, hfd, Option.none_or,
        Option.isNone_none, ↓reduceIte]
      cases hgd : roFn hd with
      | none => exact ih
      | some w => exact (List.Perm.cons w ih).trans List.perm_middle.symm

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
