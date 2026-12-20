/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostBase
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInv

/-!
# Hop 2 (Part B3c-i): `G₂`-to-`G₁` Helpers and `testPwd` Commutation

Provides the shared `buildMidState` lookup, freshness, and session-extra independence lemmas, plus
exact commutation between `ghostStep` (`G₂`) and `midStep false` (`G₁`) on the `fpake` backdoor
queries `listSessions`, `readSession`, and `testPwd`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.roLookup_isSome_of_known`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isFreshMatch_false_of_svrNone`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.isFreshMatch_false_of_clNone`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.buildMidState_bad_eq_of_eq`: lookup definedness,
  non-freshness, and `bad`-flag congruence lemmas for `buildMidState`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.buildMidState_indep_ex0_of_svrNone`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.buildMidState_indep_ex1_of_clNone`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.buildMidState_update_unused_sid`: unused-session-extra
  invariance lemmas for `buildMidState`.
* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_listSessions`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_readSession`,
  `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.g2Relate_comm_testPwd`: exact commutation for `fpake`
  backdoor listing, reading, and password-testing queries.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Probability
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. `buildMidState` structural helper lemmas -/

/-- Any hash query in `roCache` or `honestKeys` is defined under `roLookup` on the support of
`samplePendingRO`. -/
theorem roLookup_isSome_of_known (outLen : ℕ → ℕ) (κ : ℕ)
    (g : GhostState) (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (hro : roFn ∈ (samplePendingRO outLen κ g.pendingRO).support)
    (hq : PAKEtoAPAKEHashQuery)
    (hknown : (g.e.roCache.lookup hq).isSome = true ∨ hq ∈ g.honestKeys) :
    ∃ v, ((g.e.roCache.lookup hq).or ((g.fixedRO hq).or (roFn hq))) = some v := by
  cases ha : g.e.roCache.lookup hq with
  | some v => exact ⟨v, rfl⟩
  | none =>
    rcases hknown with hsome | hhon
    · simp [ha] at hsome
    · cases hfx : g.fixedRO hq with
      | some v => exact ⟨v, rfl⟩
      | none =>
        have hmem : hq ∈ g.pendingRO := List.mem_filter.mpr ⟨hhon, by simp [hfx]⟩
        have his : (roFn hq).isSome = true :=
          samplePendingRO_isSome_of_mem outLen κ g.pendingRO roFn hro hq hmem
        rcases Option.isSome_iff_exists.mp his with ⟨v, hv⟩
        exact ⟨v, by simp [hv]⟩

/-- If server session `sid` has `pakeBundle = none`, then `isFreshMatch C sid = false`. -/
theorem isFreshMatch_false_of_svrNone (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (sv : SimServerRec)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none) :
    g.isFreshMatch C sid = false := by
  unfold GhostState.isFreshMatch
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C
  · simp [hC]
  · cases g.e.simClients sid <;> cases g.clientPw sid <;> simp [hC, hss, hbn]

/-- If client session `sid` has `pakeBundle = none`, then `isFreshMatch C sid = false`. -/
theorem isFreshMatch_false_of_clNone (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (cl : SimClientRec)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none) :
    g.isFreshMatch C sid = false := by
  unfold GhostState.isFreshMatch
  by_cases hC : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C
  · simp [hC]
  · cases g.e.simServers sid <;> cases g.clientPw sid <;> simp [hC, hsc, hbn]

/-- Congruence for `(buildMidState ...).bad` when RO state, blind lists, and active confirmation
bundles on `blindTagS`/`blindTagC` agree. -/
theorem buildMidState_bad_eq_of_eq (C : Finset (Fin 2)) (g g' : GhostState)
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (e₁ e₂ : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (hsb : g'.saltBad = g.saltBad)
    (hroC : g'.e.roCache = g.e.roCache) (hfx : g'.fixedRO = g.fixedRO)
    (hhk : g'.honestKeys = g.honestKeys) (hbg : g'.blindGuesses = g.blindGuesses)
    (hbS : g'.blindTagS = g.blindTagS) (hbC : g'.blindTagC = g.blindTagC)
    (htS : ∀ sid tagS, (sid, tagS) ∈ g.blindTagS →
      ((buildMidState C g' roFn e₁).clients sid).bind MidClientRec.pakeBundle =
        ((buildMidState C g roFn e₂).clients sid).bind MidClientRec.pakeBundle)
    (htC : ∀ sid tagC, (sid, tagC) ∈ g.blindTagC →
      ((buildMidState C g' roFn e₁).servers sid).bind MidServerRec.pakeBundle =
        ((buildMidState C g roFn e₂).servers sid).bind MidServerRec.pakeBundle) :
    (buildMidState C g' roFn e₁).bad = (buildMidState C g roFn e₂).bad := by
  rw [buildMidState_bad_eq C g' hinv' roFn e₁, buildMidState_bad_eq C g hinv roFn e₂]
  have hall : (buildMidState C g' roFn e₁).allROOutputs =
      (buildMidState C g roFn e₂).allROOutputs := by
    dsimp only [MidState.allROOutputs, buildMidState]
    rw [hroC, hfx, hhk]
  have hrl : ∀ q, (buildMidState C g' roFn e₁).roLookup q =
      (buildMidState C g roFn e₂).roLookup q := fun q => by
    dsimp only [MidState.roLookup, buildMidState]
    rw [hroC, hfx]
  rw [hsb, hall, hbg, hbS, hbC]
  congr 1
  · congr 1
    · congr 1
      exact List.any_congr_mem fun ⟨hq, rwG⟩ _ => by
        dsimp only
        rw [hrl hq]
    · exact List.any_congr_mem fun ⟨sid, tagS⟩ hmem => by
        dsimp only
        rw [htS sid tagS hmem]
  · exact List.any_congr_mem fun ⟨sid, tagC⟩ hmem => by
      dsimp only
      rw [htC sid tagC hmem]

/-- When server session `sid` has `pakeBundle = none`, `buildMidState` is independent of
`(extras sid).1`. -/
theorem buildMidState_indep_ex0_of_svrNone (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (sv : SimServerRec)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (ex0 ex0' ex1 : PAKEKeyBundle) :
    buildMidState C g roFn (Function.update fRest sid (ex0, ex1)) =
      buildMidState C g roFn (Function.update fRest sid (ex0', ex1)) := by
  have hfm := isFreshMatch_false_of_svrNone C g sid sv hss hbn
  have hsvr : ∀ sid',
      (buildMidState C g roFn (Function.update fRest sid (ex0, ex1))).servers sid' =
      (buildMidState C g roFn (Function.update fRest sid (ex0', ex1))).servers sid' :=
    fun sid' => by
      dsimp only [buildMidState]
      by_cases hsid : sid' = sid
      · subst hsid
        simp [hss, hbn]
      · simp only [Function.update_of_ne hsid]
  have hcl : ∀ sid',
      (buildMidState C g roFn (Function.update fRest sid (ex0, ex1))).clients sid' =
      (buildMidState C g roFn (Function.update fRest sid (ex0', ex1))).clients sid' :=
    fun sid' => by
      dsimp only [buildMidState]
      by_cases hsid : sid' = sid
      · subst hsid
        simp only [hfm, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      · simp only [Function.update_of_ne hsid]
  have hbad : (buildMidState C g roFn (Function.update fRest sid (ex0, ex1))).bad =
      (buildMidState C g roFn (Function.update fRest sid (ex0', ex1))).bad := by
    dsimp only [buildMidState]
    congr 1
    · congr 1
      exact List.any_congr rfl fun ⟨s', _⟩ => by
        dsimp only
        by_cases hsid : s' = sid
        · subst hsid
          simp only [hfm, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        · simp only [Function.update_of_ne hsid]
    · exact List.any_congr rfl fun ⟨s', _⟩ => by
        dsimp only
        by_cases hsid : s' = sid
        · subst hsid
          simp [hss, hbn]
        · simp only [Function.update_of_ne hsid]
  exact MidState.ext rfl rfl rfl rfl (funext hsvr) (funext hcl) rfl hbad

/-- When client session `sid` has `pakeBundle = none`, `buildMidState` is independent of
`(extras sid).2`. -/
theorem buildMidState_indep_ex1_of_clNone (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (cl : SimClientRec)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (ex0 ex1 ex1' : PAKEKeyBundle) :
    buildMidState C g roFn (Function.update fRest sid (ex0, ex1)) =
      buildMidState C g roFn (Function.update fRest sid (ex0, ex1')) := by
  have hfm := isFreshMatch_false_of_clNone C g sid cl hsc hbn
  have hsvr : ∀ sid',
      (buildMidState C g roFn (Function.update fRest sid (ex0, ex1))).servers sid' =
      (buildMidState C g roFn (Function.update fRest sid (ex0, ex1'))).servers sid' :=
    fun sid' => by
      dsimp only [buildMidState]
      by_cases hsid : sid' = sid
      · subst hsid
        simp only [hfm, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      · simp only [Function.update_of_ne hsid]
  have hcl : ∀ sid',
      (buildMidState C g roFn (Function.update fRest sid (ex0, ex1))).clients sid' =
      (buildMidState C g roFn (Function.update fRest sid (ex0, ex1'))).clients sid' :=
    fun sid' => by
      dsimp only [buildMidState]
      by_cases hsid : sid' = sid
      · subst hsid
        cases g.e.fSessions (PAKESessionKey.mk 1 sid') with
        | none => rfl
        | some _ => simp [hsc, hbn]
      · simp only [Function.update_of_ne hsid]
  have hbad : (buildMidState C g roFn (Function.update fRest sid (ex0, ex1))).bad =
      (buildMidState C g roFn (Function.update fRest sid (ex0, ex1'))).bad := by
    dsimp only [buildMidState]
    congr 1
    · congr 1
      exact List.any_congr rfl fun ⟨s', _⟩ => by
        dsimp only
        by_cases hsid : s' = sid
        · subst hsid
          simp [hsc, hbn]
        · simp only [Function.update_of_ne hsid]
    · exact List.any_congr rfl fun ⟨s', _⟩ => by
        dsimp only
        by_cases hsid : s' = sid
        · subst hsid
          simp only [hfm, Bool.false_eq_true, ↓reduceIte, Function.update_self]
        · simp only [Function.update_of_ne hsid]
  exact MidState.ext rfl rfl rfl rfl (funext hsvr) (funext hcl) rfl hbad

/-- Updating `extras` at a session `sid ∉ g.activeSids` leaves `buildMidState` unchanged. -/
theorem buildMidState_update_unused_sid (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (hnm : sid ∉ g.activeSids)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) (p : PAKEKeyBundle × PAKEKeyBundle) :
    buildMidState C g roFn (Function.update fRest sid p) = buildMidState C g roFn fRest := by
  have hsb : ∀ sv, g.e.simServers sid = some sv → sv.pakeBundle = none := fun sv h => by
    cases hb : sv.pakeBundle with
    | none => rfl
    | some _ =>
      obtain ⟨_, _, _, hact⟩ := hinv.simSvr sid sv h
      exact absurd (hact (by simp [hb])) hnm
  have hcb : ∀ cl, g.e.simClients sid = some cl → cl.pakeBundle = none := fun cl h => by
    cases hb : cl.pakeBundle with
    | none => rfl
    | some _ =>
      obtain ⟨_, _, hact⟩ := hinv.simCl sid cl h
      exact absurd (hact (by simp [hb])) hnm
  have hsvr : ∀ sid', (buildMidState C g roFn (Function.update fRest sid p)).servers sid' =
      (buildMidState C g roFn fRest).servers sid' := fun sid' => by
    dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      cases h : g.e.simServers sid' with
      | none => rfl
      | some sv => simp [hsb sv h]
    · simp only [Function.update_of_ne hsid]
  have hcl : ∀ sid', (buildMidState C g roFn (Function.update fRest sid p)).clients sid' =
      (buildMidState C g roFn fRest).clients sid' := fun sid' => by
    dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      cases g.e.fSessions (PAKESessionKey.mk 1 sid') with
      | none => rfl
      | some _ =>
        cases h : g.e.simClients sid' with
        | none => rfl
        | some cl => simp [hcb cl h]
    · simp only [Function.update_of_ne hsid]
  have hbad := buildMidState_bad_eq_of_eq C g g hinv hinv roFn
    (Function.update fRest sid p) fRest rfl rfl rfl rfl rfl rfl rfl
    (fun s _ _ => by rw [hcl s]) (fun s _ _ => by rw [hsvr s])
  exact MidState.ext rfl rfl rfl rfl (funext hsvr) (funext hcl) rfl hbad

/-! ### 2. `listSessions` and `readSession` commutation -/

private theorem buildMidState_pakeOrder_views (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :
    ((buildMidState C g roFn extras).pakeOrder.filterMap fun k =>
      if k.party = 0 then
        ((buildMidState C g roFn extras).servers k.sid).map fun sv =>
          (k, { status := sv.pakeStatus, completed := sv.pakeBundle.isSome })
      else
        ((buildMidState C g roFn extras).clients k.sid).bind fun cl =>
          if cl.salt.isSome then
            some (k, { status := cl.pakeStatus, completed := cl.pakeBundle.isSome })
          else none) =
      g.e.pakeOrder.map fun k => (k, g.e.pakeViewOf k) := by
  have hsub : ∀ l : List PAKESessionKey,
      (∀ k ∈ l, (k.party = 0 → (g.e.simServers k.sid).isSome) ∧
        (k.party ≠ 0 → (g.e.simClients k.sid).isSome)) →
      (l.filterMap fun k =>
        if k.party = 0 then
          ((buildMidState C g roFn extras).servers k.sid).map fun sv =>
            (k, { status := sv.pakeStatus, completed := sv.pakeBundle.isSome })
        else
          ((buildMidState C g roFn extras).clients k.sid).bind fun cl =>
            if cl.salt.isSome then
              some (k, { status := cl.pakeStatus, completed := cl.pakeBundle.isSome })
            else none) =
      l.map fun k => (k, g.e.pakeViewOf k) := by
    intro l
    induction l with
    | nil =>
      intro _
      rfl
    | cons k tl ih =>
      intro hmem
      have hk := hmem k (List.mem_cons_self ..)
      have htl := ih fun k' hk' => hmem k' (List.mem_cons_of_mem _ hk')
      simp only [List.filterMap_cons, List.map_cons]
      by_cases hp : k.party = 0
      · rcases Option.isSome_iff_exists.mp (hk.1 hp) with ⟨sv, hsv⟩
        rw [htl]
        simp only [hp, ↓reduceIte, EagerIdealState.pakeViewOf, hsv]
        simp [buildMidState, hsv]
      · rcases Option.isSome_iff_exists.mp (hk.2 hp) with ⟨cl, hcl⟩
        obtain ⟨_, ⟨rec1, _, hfs1, _⟩, _⟩ := hinv.simCl k.sid cl hcl
        rw [htl]
        simp only [hp, ↓reduceIte, EagerIdealState.pakeViewOf, hcl]
        simp [buildMidState, hfs1, hcl]
  exact hsub g.e.pakeOrder hinv.pakeOrderMem

/-- Exact commutation between `ghostStep` and `midStep false` on `fpake.listSessions`. -/
theorem g2Relate_comm_listSessions (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr .listSessions)))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr .listSessions))))) := by
  dsimp only [ghostStep]
  refine g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun roFn _ extras _ => ?_
  dsimp only [midStep, midStepSub]
  rw [buildMidState_pakeOrder_views C g hinv roFn extras]

/-- Exact commutation between `ghostStep` and `midStep false` on `fpake.readSession`. -/
theorem g2Relate_comm_readSession (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.readSession sid p))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.readSession sid p)))))) := by
  dsimp only [ghostStep]
  refine g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun roFn _ extras _ => ?_
  dsimp only [midStep, midStepSub]
  congr 6
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte, buildMidState]
    cases hss : g.e.simServers sid with
    | none => by_cases h0 : (0 : Fin 2) ∈ C <;> simp [h0]
    | some sv => simp [(hinv.simSvr sid sv hss).1]
  · simp only [hp, ↓reduceIte, buildMidState]
    cases hsc : g.e.simClients sid with
    | none => cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> simp
    | some cl =>
      obtain ⟨_, ⟨rec1, _, hfs1, _⟩, _⟩ := hinv.simCl sid cl hsc
      simp [hfs1]

/-! ### 3. `testPwd` commutation -/

private theorem buildMidState_bad_cons_blindGuess (C : Finset (Fin 2)) (g g' : GhostState)
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (cond : Bool) (hq : PAKEtoAPAKEHashQuery) (rwGuess v : List Bool)
    (hsb : g'.saltBad = g.saltBad)
    (hroC : g'.e.roCache = g.e.roCache) (hfx : g'.fixedRO = g.fixedRO)
    (hhk : g'.honestKeys = g.honestKeys) (hbS : g'.blindTagS = g.blindTagS)
    (hbC : g'.blindTagC = g.blindTagC)
    (hbg : g'.blindGuesses = if cond then (hq, rwGuess) :: g.blindGuesses else g.blindGuesses)
    (hrl0 : (buildMidState C g roFn extras).roLookup hq = some v)
    (hclB : ∀ s, ((buildMidState C g' roFn extras).clients s).bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients s).bind MidClientRec.pakeBundle)
    (hsvB : ∀ s, ((buildMidState C g' roFn extras).servers s).bind MidServerRec.pakeBundle =
      ((buildMidState C g roFn extras).servers s).bind MidServerRec.pakeBundle) :
    (buildMidState C g' roFn extras).bad =
      ((buildMidState C g roFn extras).bad || (cond && decide (rwGuess = v))) := by
  rw [buildMidState_bad_eq C g' hinv' roFn extras, buildMidState_bad_eq C g hinv roFn extras]
  have hall : (buildMidState C g' roFn extras).allROOutputs =
      (buildMidState C g roFn extras).allROOutputs := by
    dsimp only [MidState.allROOutputs, buildMidState]
    rw [hroC, hfx, hhk]
  have hrl : ∀ q, (buildMidState C g' roFn extras).roLookup q =
      (buildMidState C g roFn extras).roLookup q := fun q => by
    dsimp only [MidState.roLookup, buildMidState]
    rw [hroC, hfx]
  rw [hsb, hall, hbS, hbC, hbg]
  simp_rw [hrl, hclB, hsvB]
  cases cond with
  | false => simp
  | true =>
    simp only [↓reduceIte, List.any_cons, hrl0, Bool.true_and]
    rw [show (some v == some rwGuess) = decide (rwGuess = v) from
      Bool.eq_iff_iff.mpr (by simpa using eq_comm)]
    ac_rfl

private theorem isFreshMatch_of_update_svrStatus (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (sv : SimServerRec) (hss : g.e.simServers sid = some sv)
    (hbn : sv.pakeBundle = none) (fSess' : PAKESessionKey → Option (APAKESessionRecord (List Bool)))
    (hf1 : ∀ s', fSess' (PAKESessionKey.mk 1 s') = g.e.fSessions (PAKESessionKey.mk 1 s'))
    (st : PAKEStatus) (bg' : List (PAKEtoAPAKEHashQuery × List Bool)) (sid' : PAKESessionId) :
    GhostState.isFreshMatch C
      { g with
        e := { g.e with
          fSessions := fSess'
          simServers := (Function.update g.e.simServers sid (some { sv with pakeStatus := st })) }
        blindGuesses := bg' } sid' = g.isFreshMatch C sid' := by
  unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
  simp only [hf1]
  by_cases hsid : sid' = sid
  · subst hsid
    cases g.e.simClients sid' <;>
      cases (g.e.fSessions (PAKESessionKey.mk 1 sid')).bind APAKESessionRecord.password <;>
      simp [hss, hbn]
  · simp only [Function.update_of_ne hsid]

private theorem isFreshMatch_of_update_clStatus (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (cl : SimClientRec) (hsc : g.e.simClients sid = some cl)
    (hbn : cl.pakeBundle = none) (rec1 : APAKESessionRecord (List Bool))
    (hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1)
    (rst st : PAKEStatus) (bg' : List (PAKEtoAPAKEHashQuery × List Bool)) (sid' : PAKESessionId) :
    GhostState.isFreshMatch C
      { g with
        e := { g.e with
          fSessions := (Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
            (some { rec1 with status := rst }))
          simClients := (Function.update g.e.simClients sid (some { cl with pakeStatus := st })) }
        blindGuesses := bg' } sid' = g.isFreshMatch C sid' := by
  unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
  by_cases hsid : sid' = sid
  · subst hsid
    cases g.e.simServers sid' <;> cases hp : rec1.password <;> simp [hfs1, hsc, hbn, hp]
  · have hne1 : PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 1 sid :=
      fun h => hsid (congrArg PAKESessionKey.sid h)
    simp only [Function.update_of_ne hsid, Function.update_of_ne hne1]

private theorem buildMidState_testPwdServer_eq (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (hinv : GhostInv C g)
    (sid : PAKESessionId) (sv : SimServerRec) (rwGuess : List Bool)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none)
    (pw0 : List Bool) (sf0 : SimFileRec)
    (hgf0 : g.e.files sv.uid = some (pw0, sf0)) (hsalt0 : sv.salt = sf0.salt)
    (fSess' : PAKESessionKey → Option (APAKESessionRecord (List Bool)))
    (hfOut : ∀ k, (fSess' k).bind APAKESessionRecord.outcome =
      (g.e.fSessions k).bind APAKESessionRecord.outcome)
    (hf1 : ∀ s', fSess' (PAKESessionKey.mk 1 s') = g.e.fSessions (PAKESessionKey.mk 1 s'))
    (st : PAKEStatus) (g' : GhostState) (hinv' : GhostInv C g')
    (hg' : g' =
      let hq₀ : PAKEtoAPAKEHashQuery :=
        { uid := sv.uid, salt := sv.salt, pw := (g.regPw sv.uid).getD [] }
      { g with
        e := { g.e with
          fSessions := fSess'
          simServers := (Function.update g.e.simServers sid (some { sv with pakeStatus := st })) }
        blindGuesses := if (g.e.roCache.lookup hq₀).isNone then (hq₀, rwGuess) :: g.blindGuesses
          else g.blindGuesses })
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (hro : roFn ∈ (samplePendingRO outLen κ g.pendingRO).support)
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (msv : MidServerRec) (hmsv : (buildMidState C g roFn extras).servers sid = some msv) :
    let hq₀ : PAKEtoAPAKEHashQuery :=
      { uid := sv.uid, salt := sv.salt, pw := (g.regPw sv.uid).getD [] }
    buildMidState C g' roFn extras =
      { buildMidState C g roFn extras with
        servers := Function.update (buildMidState C g roFn extras).servers sid
          (some { msv with pakeStatus := st })
        bad := (buildMidState C g roFn extras).bad ||
          decide ((g.e.roCache.lookup hq₀).isNone ∧ rwGuess = msv.rw) } := by
  intro hq₀
  subst hg'
  have h0 : (0 : Fin 2) ∉ C := (hinv.simSvr sid sv hss).1
  have hq₀_eq : hq₀ = { uid := sv.uid, salt := sf0.salt, pw := pw0 } := by
    simp [hq₀, GhostState.regPw, hgf0, hsalt0]
  obtain ⟨v0, hv0⟩ := roLookup_isSome_of_known outLen κ g roFn hro hq₀
    (by rw [hq₀_eq]; exact hinv.fileRO sv.uid pw0 sf0 hgf0)
  have hmsv_rw : msv.rw = v0 := by
    dsimp only [buildMidState] at hmsv
    simp only [hss, hgf0, h0, ↓reduceIte, Option.map_some, Option.getD_some,
      Option.some.injEq] at hmsv
    subst hmsv
    rw [← hq₀_eq, hv0]
    rfl
  let g' : GhostState :=
    { g with
      e := { g.e with
        fSessions := fSess'
        simServers := Function.update g.e.simServers sid (some { sv with pakeStatus := st }) }
      blindGuesses := if (g.e.roCache.lookup hq₀).isNone then (hq₀, rwGuess) :: g.blindGuesses
        else g.blindGuesses }
  have hfm' : ∀ sid', g'.isFreshMatch C sid' = g.isFreshMatch C sid' :=
    isFreshMatch_of_update_svrStatus C g sid sv hss hbn fSess' hf1 st _
  have hsvr : ∀ sid', (buildMidState C g' roFn extras).servers sid' =
      Function.update (buildMidState C g roFn extras).servers sid
        (some { msv with pakeStatus := st }) sid' := fun sid' => by
    dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      dsimp only [buildMidState] at hmsv
      simp only [hss, Option.map_some, Option.some.injEq] at hmsv
      subst hmsv
      simp only [g', Function.update_self, Option.map_some, hbn, Option.map_none, hfOut]
    · rw [hfm' sid']
      simp only [g', Function.update_of_ne hsid, hfOut]
  have hcl : ∀ sid', (buildMidState C g' roFn extras).clients sid' =
      (buildMidState C g roFn extras).clients sid' := fun sid' => by
    dsimp only [buildMidState]
    rw [hfm' sid']
    simp only [g', hf1, hfOut]
    by_cases hsid : sid' = sid
    · subst hsid
      simp only [Function.update_self, hss, Option.bind_some, hbn]
    · simp only [Function.update_of_ne hsid]
  have hbad := buildMidState_bad_cons_blindGuess C g g' hinv hinv' roFn extras
    (g.e.roCache.lookup hq₀).isNone hq₀ rwGuess v0 rfl rfl rfl rfl rfl rfl rfl hv0
    (fun s => by rw [hcl s]) (fun s => by
      rw [hsvr s]
      by_cases hsid : s = sid
      · subst hsid
        simp only [Function.update_self, hmsv, Option.bind_some]
      · simp only [Function.update_of_ne hsid])
  rw [← hmsv_rw, show ((g.e.roCache.lookup hq₀).isNone && decide (rwGuess = msv.rw)) =
      decide ((g.e.roCache.lookup hq₀).isNone ∧ rwGuess = msv.rw) from by
        cases (g.e.roCache.lookup hq₀).isNone <;> simp] at hbad
  exact MidState.ext rfl rfl rfl rfl (funext hsvr) (funext hcl) rfl hbad

private theorem pakeStatus_fresh_and_none {st : PAKEStatus} {b : Option PAKEKeyBundle}
    (h : (st == .fresh && b.isNone) = true) : st = .fresh ∧ b = none := by
  simpa only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] using h

private theorem g2Relate_comm_testPwdServer (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (rwGuess : List Bool)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess)))))) := by
  cases hss : g.e.simServers sid with
  | none =>
    dsimp only [ghostStep]
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [↓reduceIte, h0, hss] <;>
      exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => by
        simp [midStep, midStepSub, buildMidState, hss]
  | some sv =>
    obtain ⟨h0, ⟨pw0, sf0, hgf0, hsalt0⟩, ⟨rec0, hfs0, huid0, _, hfr0, _, _, hbo0⟩, _⟩ :=
      hinv.simSvr sid sv hss
    by_cases hfr : (sv.pakeStatus == .fresh && sv.pakeBundle.isNone) = true
    · obtain ⟨hsv_fr, hbn⟩ := pakeStatus_fresh_and_none hfr
      let hq₀ : PAKEtoAPAKEHashQuery :=
        { uid := sv.uid, salt := sv.salt, pw := (g.regPw sv.uid).getD [] }
      have hbranch : ∀ (ok : Bool)
          (fSess' : PAKESessionKey → Option (APAKESessionRecord (List Bool))),
          (∀ k, (fSess' k).bind APAKESessionRecord.outcome =
            (g.e.fSessions k).bind APAKESessionRecord.outcome) →
          (∀ s, fSess' (PAKESessionKey.mk 1 s) = g.e.fSessions (PAKESessionKey.mk 1 s)) →
          let st : PAKEStatus := if ok then .compromised else .interrupted
          let g' : GhostState :=
            { g with
              e := { g.e with
                fSessions := fSess'
                simServers := Function.update g.e.simServers sid
                  (some { sv with pakeStatus := st }) }
              blindGuesses := if (g.e.roCache.lookup hq₀).isNone
                then (hq₀, rwGuess) :: g.blindGuesses else g.blindGuesses }
          ghostStep saltLen outLen keyLen kcLen κ C
              (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess))))) g =
            PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩), g') →
          (match findHashPreimage sv.uid sv.salt rwGuess g.e.roCache with
            | some pw => decide (g.regPw sv.uid = some pw)
            | none => false) = ok →
          (ghostStep saltLen outLen keyLen kcLen κ C
              (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess))))) g).bind
              (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
            (g2Relate outLen keyLen kcLen κ C g).bind
              (midStep false saltLen outLen keyLen kcLen κ C
                (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess)))))) := by
        intro ok fSess' hfOut hfCl st g' hgs hok
        have hinv' := ghostStep_testPwd_server_inv saltLen outLen keyLen kcLen κ C sid rwGuess g
          hinv (.inr (.inr ⟨0, .inr (.testResult ok)⟩)) g' (by rw [hgs]; simp)
        rw [hgs]
        refine g2Relate_comm_det outLen keyLen kcLen κ C g g' _ _ rfl rfl
          fun roFn hro extras _ => ?_
        set msv : MidServerRec := MidServerRec.mk sv.uid sv.salt
          ((((buildMidState C g roFn extras).files sv.uid).map fun x => x.2.rw).getD [])
          sv.pakeStatus none
          ((g.e.fSessions (PAKESessionKey.mk 0 sid)).bind APAKESessionRecord.outcome)
        have hmsv : (buildMidState C g roFn extras).servers sid = some msv := by
          simp [buildMidState, msv, hss, hbn]
        have hms := buildMidState_testPwdServer_eq outLen κ C g hinv sid sv rwGuess hss hbn pw0
          sf0 hgf0 hsalt0 fSess' hfOut hfCl st g' hinv' rfl roFn hro extras msv hmsv
        dsimp only [midStep, midStepSub]
        simp only [↓reduceIte, hmsv]
        dsimp only [msv] at hms ⊢
        simp only [hsv_fr, beq_self_eq_true, Option.isNone_none, Bool.and_self, ↓reduceIte,
          Bool.false_eq_true, show (buildMidState C g roFn extras).advRO = g.e.roCache from rfl,
          buildMidState_regPw]
        cases hfp : findHashPreimage sv.uid sv.salt rwGuess g.e.roCache <;>
          simp only [hfp] at hok
        all_goals
          subst hok
          exact congrArg (PMF.pure ·) (congrArg _ hms.symm)
      cases hfp : findHashPreimage sv.uid sv.salt rwGuess g.e.roCache with
      | none =>
        refine hbranch false g.e.fSessions (fun _ => rfl) (fun _ => rfl) ?_ (by simp [hfp])
        dsimp only [ghostStep, hq₀]
        simp only [↓reduceIte, h0, hss, hfr, hfp, Bool.false_eq_true]
      | some pwGuess =>
        let ok : Bool := pwGuess == pw0
        let st : PAKEStatus := if ok then .compromised else .interrupted
        let fSess' := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
          (some { rec0 with status := st })
        refine hbranch ok fSess' (fun k => ?_)
          (fun _ => Function.update_of_ne (fun h => by cases h) _ _) ?_ ?_
        · by_cases hk : k = PAKESessionKey.mk 0 sid
          · subst hk
            simp [fSess', hfs0, hbo0 hbn]
          · simp [fSess', Function.update_of_ne hk]
        · dsimp only [ghostStep, fSess', st, ok, hq₀]
          simp only [↓reduceIte, h0, hss, hfr, hfp, EagerIdealState.applyTestPwd,
            EagerIdealState.sessionPassword, hfs0, hfr0 hsv_fr, hbo0 hbn, beq_self_eq_true,
            Option.isNone_none, Bool.and_self, huid0, hgf0, Option.map_some]
        · simp only [hfp, GhostState.regPw, hgf0, Option.map_some, ok]
          exact Bool.eq_iff_iff.mpr (by simpa using eq_comm)
    · dsimp only [ghostStep]
      simp only [↓reduceIte, h0, hss, Bool.eq_false_iff.mpr hfr, Bool.false_eq_true]
      refine g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => ?_
      simp [midStep, midStepSub, buildMidState, hss, Bool.eq_false_iff.mpr hfr]

private theorem buildMidState_testPwdClient_eq (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (cl : SimClientRec) (rwGuess : List Bool)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none)
    (rec1 : APAKESessionRecord (List Bool)) (pw1 : List Bool)
    (hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1)
    (huid1 : rec1.uid = cl.uid) (hpw1 : rec1.password = some pw1)
    (rst st : PAKEStatus) (g' : GhostState) (hinv' : GhostInv C g')
    (hg' : g' =
      let hq₁ : PAKEtoAPAKEHashQuery :=
        { uid := cl.uid, salt := cl.salt, pw := (g.clientPw sid).getD [] }
      let isExp : Bool := if (0 : Fin 2) ∈ C then match g.e.files cl.uid with
        | some (pwReg, sf) => decide (sf.salt = cl.salt ∧ pwReg = (g.clientPw sid).getD [])
        | none => false else false
      { g with
        e := { g.e with
          fSessions := (Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
            (some { rec1 with status := rst }))
          simClients := (Function.update g.e.simClients sid (some { cl with pakeStatus := st })) }
        blindGuesses := if (g.e.roCache.lookup hq₁).isNone && !isExp then
          (hq₁, rwGuess) :: g.blindGuesses else g.blindGuesses })
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (mcl : MidClientRec) (rw₁ : List Bool)
    (hmcl : (buildMidState C g roFn extras).clients sid = some mcl)
    (hrw1 : mcl.rw = some rw₁) :
    let hq₁ : PAKEtoAPAKEHashQuery :=
      { uid := cl.uid, salt := cl.salt, pw := (g.clientPw sid).getD [] }
    let isExp : Bool := if (0 : Fin 2) ∈ C then match g.e.files cl.uid with
      | some (pwReg, sf) => decide (sf.salt = cl.salt ∧ pwReg = (g.clientPw sid).getD [])
      | none => false else false
    buildMidState C g' roFn extras =
      { buildMidState C g roFn extras with
        clients := Function.update (buildMidState C g roFn extras).clients sid
          (some { mcl with pakeStatus := st })
        bad := (buildMidState C g roFn extras).bad ||
          decide ((g.e.roCache.lookup hq₁).isNone ∧ isExp = false ∧ rwGuess = rw₁) } := by
  intro hq₁ isExp
  subst hg'
  let g' : GhostState :=
    { g with
      e := { g.e with
        fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
          (some { rec1 with status := rst })
        simClients := Function.update g.e.simClients sid (some { cl with pakeStatus := st }) }
      blindGuesses := if (g.e.roCache.lookup hq₁).isNone && !isExp then
        (hq₁, rwGuess) :: g.blindGuesses else g.blindGuesses }
  have hfm' : ∀ sid', g'.isFreshMatch C sid' = g.isFreshMatch C sid' :=
    isFreshMatch_of_update_clStatus C g sid cl hsc hbn rec1 hfs1 rst st _
  have hfOut : ∀ k, (Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
      (some { rec1 with status := rst }) k).bind APAKESessionRecord.outcome =
      (g.e.fSessions k).bind APAKESessionRecord.outcome := fun k => by
    by_cases hk : k = PAKESessionKey.mk 1 sid
    · subst hk
      simp [hfs1]
    · simp [Function.update_of_ne hk]
  have hcpw : (g.clientPw sid).getD [] = pw1 := by simp [GhostState.clientPw, hfs1, hpw1]
  have hrl1 : (buildMidState C g roFn extras).roLookup hq₁ = some rw₁ := by
    dsimp only [MidState.roLookup, buildMidState] at hmcl ⊢
    simp only [hfs1, hsc, Option.map_some, Option.some.injEq] at hmcl
    subst hmcl
    simpa only [hq₁, hcpw, huid1, hpw1, Option.getD_some] using hrw1
  have hsvr : ∀ sid', (buildMidState C g' roFn extras).servers sid' =
      (buildMidState C g roFn extras).servers sid' := fun sid' => by
    dsimp only [buildMidState]
    rw [hfm' sid']
    simp only [g', hfOut]
    by_cases hsid : sid' = sid
    · subst hsid
      simp only [Function.update_self, hsc, Option.bind_some, hbn]
    · simp only [Function.update_of_ne hsid]
  have hcl : ∀ sid', (buildMidState C g' roFn extras).clients sid' =
      Function.update (buildMidState C g roFn extras).clients sid
        (some { mcl with pakeStatus := st }) sid' := fun sid' => by
    dsimp only [buildMidState]
    by_cases hsid : sid' = sid
    · subst hsid
      dsimp only [buildMidState] at hmcl
      simp only [hfs1, hsc, Option.map_some, Option.some.injEq] at hmcl
      subst hmcl
      simp only [g', Function.update_self, Option.map_some, hbn, Option.map_none]
    · have hne1 : PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 1 sid :=
        fun h => hsid (congrArg PAKESessionKey.sid h)
      rw [hfm' sid']
      simp only [g', Function.update_of_ne hsid, Function.update_of_ne hne1, hfOut]
  have hbad := buildMidState_bad_cons_blindGuess C g g' hinv hinv' roFn extras
    ((g.e.roCache.lookup hq₁).isNone && !isExp) hq₁ rwGuess rw₁ rfl rfl rfl rfl rfl rfl rfl hrl1
    (fun s => by
      rw [hcl s]
      by_cases hsid : s = sid
      · subst hsid
        simp only [Function.update_self, hmcl, Option.bind_some]
      · simp only [Function.update_of_ne hsid])
    (fun s => by rw [hsvr s])
  rw [show ((g.e.roCache.lookup hq₁).isNone && !isExp && decide (rwGuess = rw₁)) =
      decide ((g.e.roCache.lookup hq₁).isNone ∧ isExp = false ∧ rwGuess = rw₁) from by
        cases (g.e.roCache.lookup hq₁).isNone <;> cases isExp <;> simp] at hbad
  exact MidState.ext rfl rfl rfl rfl (funext hsvr) (funext hcl) rfl hbad

private theorem g2Relate_comm_testPwdClient (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (hp : p ≠ 0)
    (rwGuess : List Bool) (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess)))))) := by
  cases hsc : g.e.simClients sid with
  | none =>
    simp only [ghostStep, hp, ↓reduceIte, hsc]
    refine g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun _ _ _ _ => ?_
    dsimp only [midStep, midStepSub, buildMidState]
    cases g.e.fSessions (PAKESessionKey.mk 1 sid) <;> simp [hp, hsc]
  | some cl =>
    obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, hknown1, hfr1, _, _, hbo1⟩, _⟩ :=
      hinv.simCl sid cl hsc
    by_cases hfr : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = true
    · obtain ⟨hcl_fr, hbn⟩ := pakeStatus_fresh_and_none hfr
      have hcpw : (g.clientPw sid).getD [] = pw1 := by simp [GhostState.clientPw, hfs1, hpw1]
      have hupd_id : Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
          (some { rec1 with status := rec1.status }) = g.e.fSessions :=
        Function.update_eq_self_iff.mpr hfs1.symm
      let hq₁ : PAKEtoAPAKEHashQuery :=
        { uid := cl.uid, salt := cl.salt, pw := (g.clientPw sid).getD [] }
      let isExp : Bool := if (0 : Fin 2) ∈ C then match g.e.files cl.uid with
        | some (pwReg, sf) => decide (sf.salt = cl.salt ∧ pwReg = (g.clientPw sid).getD [])
        | none => false else false
      let useImp : Bool := if (0 : Fin 2) ∈ C then match g.e.files cl.uid with
        | some (_, sf) => sf.salt == cl.salt && sf.rw == rwGuess | none => false else false
      let res : Bool × PAKEStatus :=
        if useImp then match g.e.files cl.uid with
          | some (pwReg, _) =>
            (some pw1 == some pwReg,
              if some pw1 == some pwReg then .compromised else .interrupted)
          | none => (false, rec1.status)
        else match findHashPreimage cl.uid cl.salt rwGuess g.e.roCache with
          | some pwG => (pwG == pw1, if pwG == pw1 then .compromised else .interrupted)
          | none => (false, rec1.status)
      let g' : GhostState :=
        { g with
          e := { g.e with
            fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
              (some { rec1 with status := res.2 })
            simClients := Function.update g.e.simClients sid
              (some { cl with pakeStatus := if res.1 then .compromised else .interrupted }) }
          blindGuesses := if (g.e.roCache.lookup hq₁).isNone && !isExp then
            (hq₁, rwGuess) :: g.blindGuesses else g.blindGuesses }
      by_cases h0 : (0 : Fin 2) ∈ C <;> rcases hgf : g.e.files cl.uid with _ | ⟨pwReg, sf⟩ <;>
        cases hfp : findHashPreimage cl.uid cl.salt rwGuess g.e.roCache
      all_goals
        have hgs : ghostStep saltLen outLen keyLen kcLen κ C
            (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) g =
            PMF.pure (.inr (.inr ⟨0, .inr (.testResult res.1)⟩), g') := by
          dsimp only [ghostStep, g', res, useImp, isExp, hq₁]
          simp only [hp, ↓reduceIte, hsc, hfr, h0, hgf, hfp, Bool.false_eq_true]
          try (by_cases hu : (sf.salt == cl.salt && sf.rw == rwGuess) = true <;>
            simp only [hu, Bool.false_eq_true, ↓reduceIte])
          all_goals
            first
            | rw [hupd_id]
            | simp only [EagerIdealState.applyImpersonate, EagerIdealState.applyTestPwd,
                EagerIdealState.sessionPassword, hgf, hfs1, h0, decide_true, huid1, hfr1 hcl_fr,
                hbo1 hbn, beq_self_eq_true, Option.isNone_none, Bool.and_self, ↓reduceIte, hpw1,
                show (1 : Fin 2) ≠ 0 by decide]
        have hinv' := ghostStep_testPwd_client_inv saltLen outLen keyLen kcLen κ C sid p hp rwGuess
          g hinv (.inr (.inr ⟨0, .inr (.testResult res.1)⟩)) g' (by rw [hgs]; simp)
        rw [hgs]
        refine g2Relate_comm_det outLen keyLen kcLen κ C g g' _ _ rfl rfl
          fun roFn hro extras _ => ?_
        obtain ⟨rw₁, hrw1⟩ := roLookup_isSome_of_known outLen κ g roFn hro
          { uid := cl.uid, salt := cl.salt, pw := pw1 } hknown1
        set mcl : MidClientRec :=
          MidClientRec.mk cl.uid pw1 (some cl.salt) (some rw₁) cl.pakeStatus none rec1.outcome
        have hmcl : (buildMidState C g roFn extras).clients sid = some mcl := by
          dsimp only [buildMidState, mcl]
          simp only [hfs1, hsc, huid1, hpw1, Option.getD_some, hbn, Option.map_some,
            Option.map_none, hrw1]
        have hms := buildMidState_testPwdClient_eq C g hinv sid cl rwGuess hsc hbn rec1 pw1 hfs1
          huid1 hpw1 res.2 (if res.1 then .compromised else .interrupted) g' hinv' rfl roFn extras
          mcl rw₁ hmcl rfl
        have hdec : ∀ a b : List Bool, decide (a = b) = (a == b) := fun a b =>
          Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans beq_iff_eq.symm)
        dsimp only [midStep, midStepSub]
        simp only [hp, ↓reduceIte, hmcl]
        dsimp only [mcl, res, useImp, isExp] at hms ⊢
        simp only [hcl_fr, beq_self_eq_true, Option.isNone_none, Bool.and_self, ↓reduceIte,
          Bool.false_eq_true, h0, hgf, hfp, buildMidState_files_of_mem, buildMidState_regPw,
          GhostState.regPw, Option.map_some, hcpw,
          show (buildMidState C g roFn extras).advRO = g.e.roCache from rfl] at hms ⊢
        try simp only [Option.some.injEq, Option.some_beq_some, apply_ite Prod.fst, hdec] at hms ⊢
        try rw [show (pw1 == pwReg) = (pwReg == pw1) from
          Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using eq_comm)] at hms ⊢
        exact congrArg (PMF.pure ·) (congrArg _ hms.symm)
    · simp only [ghostStep, hp, ↓reduceIte, hsc, Bool.eq_false_iff.mpr hfr, Bool.false_eq_true]
      refine g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl fun roFn hro extras _ => ?_
      obtain ⟨rw₁, hrw1⟩ := roLookup_isSome_of_known outLen κ g roFn hro
        { uid := cl.uid, salt := cl.salt, pw := pw1 } hknown1
      simp [midStep, midStepSub, buildMidState, hp, hfs1, hsc, huid1, hpw1, hrw1,
        Bool.eq_false_iff.mpr hfr]

/-- Exact commutation between `ghostStep` and `midStep false` on `fpake.testPwd`. -/
theorem g2Relate_comm_testPwd (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (rwGuess : List Bool)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess)))))) := by
  by_cases hp : p = 0
  · subst hp
    exact g2Relate_comm_testPwdServer saltLen outLen keyLen kcLen κ C sid rwGuess g hinv
  · exact g2Relate_comm_testPwdClient saltLen outLen keyLen kcLen κ C sid p hp rwGuess g hinv

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
