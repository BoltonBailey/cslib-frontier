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

private theorem beq_eq_decide_eq {α : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (a b : α) : (a == b) = decide (b = a) :=
  Bool.eq_iff_iff.mpr (by simpa using eq_comm)

private theorem buildMidState_advRO (C : Finset (Fin 2)) (g : GhostState)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :
    (buildMidState C g roFn extras).advRO = g.e.roCache := rfl

private theorem update_some_eq_self {α β : Type*} [DecidableEq α] (f : α → Option β)
    {a : α} {b b' : β} (h : f a = some b) (hb : b = b') : Function.update f a (some b') = f :=
  Function.update_eq_self_iff.mpr (hb ▸ h).symm

private theorem buildMidState_bad_cons_blindGuess (C : Finset (Fin 2)) (g g' : GhostState)
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (e₁ e₂ : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (cond : Bool) (hq : PAKEtoAPAKEHashQuery) (rwGuess v : List Bool)
    (hsb : g'.saltBad = g.saltBad)
    (hroC : g'.e.roCache = g.e.roCache) (hfx : g'.fixedRO = g.fixedRO)
    (hhk : g'.honestKeys = g.honestKeys) (hbS : g'.blindTagS = g.blindTagS)
    (hbC : g'.blindTagC = g.blindTagC)
    (hbg : g'.blindGuesses = if cond then (hq, rwGuess) :: g.blindGuesses else g.blindGuesses)
    (hrl0 : cond = true → (buildMidState C g roFn e₂).roLookup hq = some v)
    (htS : ∀ sid tagS, (sid, tagS) ∈ g.blindTagS →
      ((buildMidState C g' roFn e₁).clients sid).bind MidClientRec.pakeBundle =
        ((buildMidState C g roFn e₂).clients sid).bind MidClientRec.pakeBundle)
    (htC : ∀ sid tagC, (sid, tagC) ∈ g.blindTagC →
      ((buildMidState C g' roFn e₁).servers sid).bind MidServerRec.pakeBundle =
        ((buildMidState C g roFn e₂).servers sid).bind MidServerRec.pakeBundle) :
    (buildMidState C g' roFn e₁).bad =
      ((buildMidState C g roFn e₂).bad || decide (cond = true ∧ rwGuess = v)) := by
  rw [buildMidState_bad_eq C g' hinv' roFn e₁, buildMidState_bad_eq C g hinv roFn e₂]
  have hall : (buildMidState C g' roFn e₁).allROOutputs =
      (buildMidState C g roFn e₂).allROOutputs := by
    dsimp only [MidState.allROOutputs, buildMidState]
    rw [hroC, hfx, hhk]
  have hrl : ∀ q, (buildMidState C g' roFn e₁).roLookup q =
      (buildMidState C g roFn e₂).roLookup q := fun q => by
    dsimp only [MidState.roLookup, buildMidState]
    rw [hroC, hfx]
  have hor1 : ∀ a b c : Bool, (a || (b || c)) = ((a || c) || b) := fun a b c => by
    cases a <;> cases b <;> cases c <;> rfl
  have hor2 : ∀ a b c : Bool, ((a || b) || c) = ((a || c) || b) := fun a b c => by
    cases a <;> cases b <;> cases c <;> rfl
  have h1 : (g.blindGuesses.any fun (hq, rwG) =>
        (buildMidState C g' roFn e₁).roLookup hq == some rwG) =
      g.blindGuesses.any fun (hq, rwG) =>
        (buildMidState C g roFn e₂).roLookup hq == some rwG :=
    List.any_congr_mem fun ⟨q, _⟩ _ => by
      dsimp only
      rw [hrl q]
  have hblind : ((if cond then (hq, rwGuess) :: g.blindGuesses else g.blindGuesses).any
      fun (q, r) => (buildMidState C g' roFn e₁).roLookup q == some r) =
      (decide (cond = true ∧ rwGuess = v) || g.blindGuesses.any fun (q, r) =>
        (buildMidState C g roFn e₂).roLookup q == some r) := by
    cases cond
    · simp only [Bool.false_eq_true, ↓reduceIte, h1, false_and, decide_false, Bool.false_or]
    · simp only [↓reduceIte, List.any_cons, hrl hq, hrl0 rfl, h1, true_and]
      rw [show (some v == some rwGuess) = decide (rwGuess = v) from by simp [beq_eq_decide_eq]]
  rw [hsb, hall, hbS, hbC, hbg, hblind, hor1 _ (decide (cond = true ∧ rwGuess = v)),
    hor2 _ (decide (cond = true ∧ rwGuess = v)), hor2 _ (decide (cond = true ∧ rwGuess = v))]
  congr 1
  congr 1
  · congr 1
    exact List.any_congr_mem fun ⟨s, t⟩ hm => by
      dsimp only
      rw [htS s t hm]
  · exact List.any_congr_mem fun ⟨s, t⟩ hm => by
      dsimp only
      rw [htC s t hm]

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
  have h := buildMidState_bad_cons_blindGuess C g g' hinv hinv' roFn e₁ e₂ false
    { uid := ⟨[]⟩, salt := [], pw := [] } [] [] hsb hroC hfx hhk hbS hbC (by simpa using hbg)
    (fun h => by cases h) htS htC
  simpa using h

private theorem buildMidState_eq_of_extras_sid (C : Finset (Fin 2)) (g : GhostState)
    (sid : PAKESessionId) (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (e₁ e₂ : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (he_ne : ∀ s', s' ≠ sid → e₁ s' = e₂ s')
    (h1 : (e₁ sid).1 = (e₂ sid).1 ∨
      (g.isFreshMatch C sid = false ∧ ∀ sv, g.e.simServers sid = some sv → sv.pakeBundle = none))
    (h2 : (e₁ sid).2 = (e₂ sid).2 ∨
      (g.isFreshMatch C sid = false ∧ ∀ cl, g.e.simClients sid = some cl → cl.pakeBundle = none)) :
    buildMidState C g roFn e₁ = buildMidState C g roFn e₂ := by
  by_cases hfm : g.isFreshMatch C sid = true
  · have he : ∀ s', e₁ s' = e₂ s' := fun s' => if h : s' = sid then h ▸ Prod.ext
        (h1.elim id fun ⟨hf, _⟩ => absurd hfm (by simp [hf]))
        (h2.elim id fun ⟨hf, _⟩ => absurd hfm (by simp [hf]))
      else he_ne s' h
    rw [funext he]
  · have hfmF : g.isFreshMatch C sid = false := Bool.eq_false_iff.mpr hfm
    refine MidState.ext rfl rfl rfl rfl (funext fun s' => ?_) (funext fun s' => ?_) rfl ?_
    · dsimp only [buildMidState]
      by_cases h : s' = sid
      · subst h
        rcases h1 with he1 | ⟨_, hsb⟩
        · simp only [hfmF, Bool.false_eq_true, ↓reduceIte, he1]
        · cases hs : g.e.simServers s' with
          | none => rfl
          | some sv => simp only [Option.map_some, hsb sv hs, Option.map_none]
      · simp only [he_ne s' h]
    · dsimp only [buildMidState]
      by_cases h : s' = sid
      · subst h
        rcases h2 with he2 | ⟨_, hcb⟩
        · simp only [hfmF, Bool.false_eq_true, ↓reduceIte, he2]
        · cases g.e.fSessions (PAKESessionKey.mk 1 s') with
          | none => rfl
          | some _ => cases hc : g.e.simClients s' with
            | none => rfl
            | some cl => simp only [Option.map_some, hcb cl hc, Option.map_none]
      · simp only [he_ne s' h]
    · dsimp only [buildMidState]
      congr 1
      · congr 1
        exact List.any_congr rfl fun ⟨s', _⟩ => by
          dsimp only
          by_cases h : s' = sid
          · subst h
            rcases h2 with he2 | ⟨_, hcb⟩
            · simp only [hfmF, Bool.false_eq_true, ↓reduceIte, he2]
            · cases hc : g.e.simClients s' with
              | none => rfl
              | some cl => simp only [Option.bind_some, hcb cl hc, Option.map_none]
          · simp only [he_ne s' h]
      · exact List.any_congr rfl fun ⟨s', _⟩ => by
          dsimp only
          by_cases h : s' = sid
          · subst h
            rcases h1 with he1 | ⟨_, hsb⟩
            · simp only [hfmF, Bool.false_eq_true, ↓reduceIte, he1]
            · cases hs : g.e.simServers s' with
              | none => rfl
              | some sv => simp only [Option.bind_some, hsb sv hs, Option.map_none]
          · simp only [he_ne s' h]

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
  refine buildMidState_eq_of_extras_sid C g sid roFn _ _
    (fun _ h => by simp only [Function.update_of_ne h])
    (.inr ⟨isFreshMatch_false_of_svrNone C g sid sv hss hbn, fun _ h => by
      simp only [hss, Option.some.injEq] at h
      subst h
      exact hbn⟩)
    (.inl (by simp only [Function.update_self]))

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
  refine buildMidState_eq_of_extras_sid C g sid roFn _ _
    (fun _ h => by simp only [Function.update_of_ne h])
    (.inl (by simp only [Function.update_self]))
    (.inr ⟨isFreshMatch_false_of_clNone C g sid cl hsc hbn, fun _ h => by
      simp only [hsc, Option.some.injEq] at h
      subst h
      exact hbn⟩)

/-- Updating `extras` at a session `sid ∉ g.activeSids` leaves `buildMidState` unchanged. -/
theorem buildMidState_update_unused_sid (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (hnm : sid ∉ g.activeSids)
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (fRest : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) (p : PAKEKeyBundle × PAKEKeyBundle) :
    buildMidState C g roFn (Function.update fRest sid p) = buildMidState C g roFn fRest := by
  have hsb : ∀ sv, g.e.simServers sid = some sv → sv.pakeBundle = none := fun sv h => by
    cases hb : sv.pakeBundle with
    | none => rfl
    | some _ => exact absurd ((hinv.simSvr sid sv h).2.2.2 (by simp [hb])) hnm
  have hcb : ∀ cl, g.e.simClients sid = some cl → cl.pakeBundle = none := fun cl h => by
    cases hb : cl.pakeBundle with
    | none => rfl
    | some _ => exact absurd ((hinv.simCl sid cl h).2.2 (by simp [hb])) hnm
  have hfm : g.isFreshMatch C sid = false := by
    cases hs : g.e.simServers sid with
    | none =>
      cases g.e.simClients sid <;> cases g.clientPw sid <;> simp [GhostState.isFreshMatch, hs]
    | some sv => exact isFreshMatch_false_of_svrNone C g sid sv hs (hsb sv hs)
  exact buildMidState_eq_of_extras_sid C g sid roFn _ _
    (fun _ h => by simp only [Function.update_of_ne h]) (.inr ⟨hfm, hsb⟩) (.inr ⟨hfm, hcb⟩)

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
      simp only [List.filterMap_cons, List.map_cons,
        ih fun k' hk' => hmem k' (List.mem_cons_of_mem _ hk')]
      by_cases hp : k.party = 0
      · rcases Option.isSome_iff_exists.mp (hk.1 hp) with ⟨sv, hsv⟩
        simp [hp, EagerIdealState.pakeViewOf, buildMidState, hsv]
      · rcases Option.isSome_iff_exists.mp (hk.2 hp) with ⟨cl, hcl⟩
        obtain ⟨_, ⟨rec1, _, hfs1, _⟩, _⟩ := hinv.simCl k.sid cl hcl
        simp [hp, EagerIdealState.pakeViewOf, buildMidState, hfs1, hcl]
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

private theorem buildMidState_ext_cons_blindGuess (C : Finset (Fin 2)) (g g' : GhostState)
    (hinv : GhostInv C g) (hinv' : GhostInv C g')
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle)
    (servers' : PAKESessionId → Option MidServerRec)
    (clients' : PAKESessionId → Option MidClientRec)
    (cond : Bool) (hq : PAKEtoAPAKEHashQuery) (rwGuess v : List Bool)
    (hf : g'.e.files = g.e.files) (hroC : g'.e.roCache = g.e.roCache)
    (hfx : g'.fixedRO = g.fixedRO) (hhk : g'.honestKeys = g.honestKeys)
    (hpo : g'.e.pakeOrder = g.e.pakeOrder) (hsb : g'.saltBad = g.saltBad)
    (hbS : g'.blindTagS = g.blindTagS) (hbC : g'.blindTagC = g.blindTagC)
    (hbg : g'.blindGuesses = if cond then (hq, rwGuess) :: g.blindGuesses else g.blindGuesses)
    (hrl0 : cond = true → (buildMidState C g roFn extras).roLookup hq = some v)
    (hsvr : ∀ s, (buildMidState C g' roFn extras).servers s = servers' s)
    (hcl : ∀ s, (buildMidState C g' roFn extras).clients s = clients' s)
    (htS : ∀ s, (clients' s).bind MidClientRec.pakeBundle =
      ((buildMidState C g roFn extras).clients s).bind MidClientRec.pakeBundle)
    (htC : ∀ s, (servers' s).bind MidServerRec.pakeBundle =
      ((buildMidState C g roFn extras).servers s).bind MidServerRec.pakeBundle) :
    buildMidState C g' roFn extras =
      { buildMidState C g roFn extras with
        servers := servers'
        clients := clients'
        bad := (buildMidState C g roFn extras).bad || decide (cond = true ∧ rwGuess = v) } := by
  have hfiles : (buildMidState C g' roFn extras).files =
      (buildMidState C g roFn extras).files := by
    dsimp only [buildMidState]
    rw [hf, hroC, hfx]
  have hhon : (buildMidState C g' roFn extras).honestRO =
      (buildMidState C g roFn extras).honestRO := by
    dsimp only [buildMidState]
    rw [hfx]
  have hbad := buildMidState_bad_cons_blindGuess C g g' hinv hinv' roFn extras extras
    cond hq rwGuess v hsb hroC hfx hhk hbS hbC hbg hrl0
    (fun s _ _ => by rw [hcl s, htS s]) (fun s _ _ => by rw [hsvr s, htC s])
  exact MidState.ext hfiles hroC hhon hhk (funext hsvr) (funext hcl) hpo hbad

private theorem buildMidState_testPwdServer_eq (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (hinv : GhostInv C g)
    (sid : PAKESessionId) (sv : SimServerRec) (rwGuess : List Bool)
    (hss : g.e.simServers sid = some sv) (hbn : sv.pakeBundle = none)
    (pw0 : List Bool) (sf0 : SimFileRec)
    (hgf0 : g.e.files sv.uid = some (pw0, sf0)) (hsalt0 : sv.salt = sf0.salt)
    (rec0 : APAKESessionRecord (List Bool))
    (hfs0 : g.e.fSessions (PAKESessionKey.mk 0 sid) = some rec0)
    (hbo0 : sv.pakeBundle = none → rec0.outcome = none)
    (rst st : PAKEStatus)
    (hinv' : GhostInv C
      (let hq₀ : PAKEtoAPAKEHashQuery :=
        { uid := sv.uid, salt := sv.salt, pw := (g.regPw sv.uid).getD [] }
      { g with
        e :=
          { g.e with
            fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
              (some { rec0 with status := rst })
            simServers := Function.update g.e.simServers sid (some { sv with pakeStatus := st }) }
        blindGuesses := if (g.e.roCache.lookup hq₀).isNone then (hq₀, rwGuess) :: g.blindGuesses
          else g.blindGuesses }))
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (hro : roFn ∈ (samplePendingRO outLen κ g.pendingRO).support)
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) :
    let hq₀ : PAKEtoAPAKEHashQuery :=
      { uid := sv.uid, salt := sv.salt, pw := (g.regPw sv.uid).getD [] }
    let g' : GhostState :=
      { g with
        e :=
          { g.e with
            fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
              (some { rec0 with status := rst })
            simServers := Function.update g.e.simServers sid (some { sv with pakeStatus := st }) }
        blindGuesses := if (g.e.roCache.lookup hq₀).isNone then (hq₀, rwGuess) :: g.blindGuesses
          else g.blindGuesses }
    let msv : MidServerRec := MidServerRec.mk sv.uid sv.salt
      ((((buildMidState C g roFn extras).files sv.uid).map fun x => x.2.rw).getD [])
      st none ((g.e.fSessions (PAKESessionKey.mk 0 sid)).bind APAKESessionRecord.outcome)
    buildMidState C g' roFn extras =
      { buildMidState C g roFn extras with
        servers := Function.update (buildMidState C g roFn extras).servers sid (some msv)
        bad := (buildMidState C g roFn extras).bad ||
          decide ((g.e.roCache.lookup hq₀).isNone ∧ rwGuess = msv.rw) } := by
  intro hq₀ g' msv
  have hfOut : ∀ k, (Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
      (some { rec0 with status := rst }) k).bind APAKESessionRecord.outcome =
      (g.e.fSessions k).bind APAKESessionRecord.outcome := fun k => by
    by_cases hk : k = PAKESessionKey.mk 0 sid <;>
      simp [hk, hfs0, hbo0 hbn, Function.update_of_ne]
  have hf1 : ∀ s', Function.update g.e.fSessions (PAKESessionKey.mk 0 sid)
      (some { rec0 with status := rst }) (PAKESessionKey.mk 1 s') =
      g.e.fSessions (PAKESessionKey.mk 1 s') :=
    fun _ => Function.update_of_ne (by simp) _ _
  have h0 : (0 : Fin 2) ∉ C := (hinv.simSvr sid sv hss).1
  have hq₀_eq : hq₀ = { uid := sv.uid, salt := sf0.salt, pw := pw0 } := by
    simp [hq₀, GhostState.regPw, hgf0, hsalt0]
  obtain ⟨v0, hv0⟩ := roLookup_isSome_of_known outLen κ g roFn hro hq₀
    (hq₀_eq ▸ hinv.fileRO sv.uid pw0 sf0 hgf0)
  have hmsv_rw : msv.rw = v0 := by
    simp only [msv, buildMidState, hgf0, h0, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [← hq₀_eq, hv0]
    rfl
  have hfm' : ∀ sid', g'.isFreshMatch C sid' = g.isFreshMatch C sid' := fun sid' => by
    unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
    simp only [g', hf1]
    rcases eq_or_ne sid' sid with rfl | hsid
    · cases g.e.simClients sid' <;>
        cases (g.e.fSessions (PAKESessionKey.mk 1 sid')).bind APAKESessionRecord.password <;>
        simp [hss, hbn]
    · simp only [Function.update_of_ne hsid]
  have hsvr : ∀ sid', (buildMidState C g' roFn extras).servers sid' =
      Function.update (buildMidState C g roFn extras).servers sid (some msv) sid' := fun sid' => by
    dsimp only [buildMidState]
    rcases eq_or_ne sid' sid with rfl | hsid
    · simp only [g', Function.update_self, msv, buildMidState, hfs0, hbn, Option.bind_some,
        Option.map_some, Option.map_none]
    · rw [hfm' sid']
      simp only [g', Function.update_of_ne hsid, hfOut]
  have hcl : ∀ sid', (buildMidState C g' roFn extras).clients sid' =
      (buildMidState C g roFn extras).clients sid' := fun sid' => by
    dsimp only [buildMidState]
    rw [hfm' sid']
    simp only [g', hf1, hfOut]
    rcases eq_or_ne sid' sid with rfl | hsid
    · simp only [Function.update_self, hss, Option.bind_some, hbn]
    · simp only [Function.update_of_ne hsid]
  have hres := buildMidState_ext_cons_blindGuess C g g' hinv hinv' roFn extras
    (Function.update (buildMidState C g roFn extras).servers sid (some msv))
    (buildMidState C g roFn extras).clients (g.e.roCache.lookup hq₀).isNone hq₀ rwGuess v0
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => hv0) hsvr hcl (fun _ => rfl) fun s => by
      rcases eq_or_ne s sid with rfl | hsid <;>
        simp [Function.update_of_ne, msv, buildMidState, *]
  rw [hmsv_rw]
  exact hres

private theorem pakeStatus_fresh_and_none {st : PAKEStatus} {b : Option PAKEKeyBundle}
    (h : (st == .fresh && b.isNone) = true) : st = .fresh ∧ b = none := by
  simpa only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] using h

private theorem g2Relate_comm_testPwd_noop (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2)
    (rwGuess : List Bool) (g : GhostState)
    (hg : ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) g =
      PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), g))
    (hm : ∀ roFn ∈ (samplePendingRO outLen κ g.pendingRO).support, ∀ extras,
      midStep false saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess)))))
        (buildMidState C g roFn extras) =
      PMF.pure (.inr (.inr ⟨0, .inr (.testResult false)⟩), buildMidState C g roFn extras)) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess)))))) := by
  rw [hg]
  exact g2Relate_comm_det outLen keyLen kcLen κ C g g _ _ rfl rfl
    fun roFn hro extras _ => hm roFn hro extras

private theorem g2Relate_comm_testPwdServer (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (rwGuess : List Bool)
    (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess)))))) := by
  cases hss : g.e.simServers sid
  · exact g2Relate_comm_testPwd_noop saltLen outLen keyLen kcLen κ C sid 0 rwGuess g
      (by by_cases h0 : (0 : Fin 2) ∈ C <;> simp [ghostStep, h0, hss])
      fun _ _ _ => by simp [midStep, midStepSub, buildMidState, hss]
  · next sv =>
    obtain ⟨h0, ⟨pw0, sf0, hgf0, hsalt0⟩, ⟨rec0, hfs0, huid0, _, hfr0, _, _, hbo0⟩, _⟩ :=
      hinv.simSvr sid sv hss
    cases hfr : sv.pakeStatus == .fresh && sv.pakeBundle.isNone
    · exact g2Relate_comm_testPwd_noop saltLen outLen keyLen kcLen κ C sid 0 rwGuess g
        (by simp [ghostStep, h0, hss, hfr])
        fun _ _ _ => by simp [midStep, midStepSub, buildMidState, hss, hfr]
    · obtain ⟨hsv_fr, hbn⟩ := pakeStatus_fresh_and_none hfr
      let hq₀ : PAKEtoAPAKEHashQuery := ⟨sv.uid, sv.salt, (g.regPw sv.uid).getD []⟩
      let fp := findHashPreimage sv.uid sv.salt rwGuess g.e.roCache
      let ok : Bool := fp.elim false (· == pw0)
      let st : PAKEStatus := if ok then .compromised else .interrupted
      let rst := if fp.isSome then st else rec0.status
      let g' : GhostState := { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions ⟨0, sid⟩ (some { rec0 with status := rst })
          simServers := Function.update g.e.simServers sid (some { sv with pakeStatus := st }) }
        blindGuesses := if (g.e.roCache.lookup hq₀).isNone
          then (hq₀, rwGuess) :: g.blindGuesses else g.blindGuesses }
      have hgs : ghostStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid 0 rwGuess))))) g =
          PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩), g') := by
        cases hfp : findHashPreimage sv.uid sv.salt rwGuess g.e.roCache
        · simp [ghostStep, ok, st, rst, g', hq₀, fp, h0, hss, hfr, hfp,
            update_some_eq_self _ hfs0 rfl]
        · simp [ghostStep, ok, st, rst, g', hq₀, fp, h0, hss, hfr, hfp,
            EagerIdealState.applyTestPwd, EagerIdealState.sessionPassword, hfs0, hfr0 hsv_fr,
            hbo0 hbn, huid0, hgf0]
      rw [hgs]
      refine g2Relate_comm_det outLen keyLen kcLen κ C g g' _ _ rfl rfl fun roFn hro extras _ => ?_
      have hms := buildMidState_testPwdServer_eq outLen κ C g hinv sid sv rwGuess hss hbn pw0 sf0
        hgf0 hsalt0 rec0 hfs0 hbo0 rst st (ghostStep_testPwd_server_inv saltLen outLen keyLen kcLen
          κ C sid rwGuess g hinv (.inr (.inr ⟨0, .inr (.testResult ok)⟩)) g' (by simp [hgs]))
        roFn hro extras
      have hmsv : (buildMidState C g roFn extras).servers sid = some ⟨sv.uid, sv.salt,
          ((((buildMidState C g roFn extras).files sv.uid).map fun x => x.2.rw).getD []),
          sv.pakeStatus, none, ((g.e.fSessions ⟨0, sid⟩).bind APAKESessionRecord.outcome)⟩ := by
        simp [buildMidState, hss, hbn]
      simp only [midStep, midStepSub, ↓reduceIte, hmsv, hsv_fr, beq_self_eq_true,
        Option.isNone_none, Bool.and_self, Bool.false_eq_true, buildMidState_regPw,
        buildMidState_advRO, g', hq₀] at hms ⊢
      cases hfp : findHashPreimage sv.uid sv.salt rwGuess g.e.roCache
      · simp only [ok, st, fp, hfp, Option.elim_none, Bool.false_eq_true, ↓reduceIte] at hms ⊢
        exact congrArg (PMF.pure ·) (congrArg _ hms.symm)
      · next pwG =>
        simp only [ok, st, fp, hfp, Option.elim_some, GhostState.regPw, hgf0, Option.map_some,
          Option.getD_some, show decide (some pw0 = some pwG) = (pwG == pw0) from by
            simp [beq_eq_decide_eq]] at hms ⊢
        exact congrArg (PMF.pure ·) (congrArg _ hms.symm)

private theorem buildMidState_testPwdClient_eq (C : Finset (Fin 2)) (g : GhostState)
    (hinv : GhostInv C g) (sid : PAKESessionId) (cl : SimClientRec) (rwGuess : List Bool)
    (hsc : g.e.simClients sid = some cl) (hbn : cl.pakeBundle = none)
    (rec1 : APAKESessionRecord (List Bool)) (pw1 : List Bool)
    (hfs1 : g.e.fSessions (PAKESessionKey.mk 1 sid) = some rec1)
    (huid1 : rec1.uid = cl.uid) (hpw1 : rec1.password = some pw1)
    (rst st : PAKEStatus)
    (hinv' : GhostInv C
      (let hq₁ : PAKEtoAPAKEHashQuery := { uid := cl.uid, salt := cl.salt, pw := pw1 }
      let isExp : Bool := if (0 : Fin 2) ∈ C then match g.e.files cl.uid with
        | some (pwReg, sf) => decide (sf.salt = cl.salt ∧ pwReg = pw1) | none => false else false
      { g with
        e :=
          { g.e with
            fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
              (some { rec1 with status := rst })
            simClients := Function.update g.e.simClients sid (some { cl with pakeStatus := st }) }
        blindGuesses := if (g.e.roCache.lookup hq₁).isNone && !isExp then
          (hq₁, rwGuess) :: g.blindGuesses else g.blindGuesses }))
    (roFn : PAKEtoAPAKEHashQuery → Option (List Bool))
    (extras : PAKESessionId → PAKEKeyBundle × PAKEKeyBundle) (rw₁ : List Bool)
    (hrw1 : (buildMidState C g roFn extras).roLookup
      { uid := cl.uid, salt := cl.salt, pw := pw1 } = some rw₁) :
    let hq₁ : PAKEtoAPAKEHashQuery := { uid := cl.uid, salt := cl.salt, pw := pw1 }
    let isExp : Bool := if (0 : Fin 2) ∈ C then match g.e.files cl.uid with
      | some (pwReg, sf) => decide (sf.salt = cl.salt ∧ pwReg = pw1) | none => false else false
    let g' : GhostState :=
      { g with
        e :=
          { g.e with
            fSessions := Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
              (some { rec1 with status := rst })
            simClients := Function.update g.e.simClients sid (some { cl with pakeStatus := st }) }
        blindGuesses := if (g.e.roCache.lookup hq₁).isNone && !isExp then
          (hq₁, rwGuess) :: g.blindGuesses else g.blindGuesses }
    let mcl : MidClientRec :=
      MidClientRec.mk cl.uid pw1 (some cl.salt) (some rw₁) st none rec1.outcome
    (buildMidState C g roFn extras).clients sid =
      some ⟨cl.uid, pw1, some cl.salt, some rw₁, cl.pakeStatus, none, rec1.outcome⟩ ∧
    buildMidState C g' roFn extras =
      { buildMidState C g roFn extras with
        clients := Function.update (buildMidState C g roFn extras).clients sid (some mcl)
        bad := (buildMidState C g roFn extras).bad ||
          decide ((g.e.roCache.lookup hq₁).isNone ∧ isExp = false ∧ rwGuess = rw₁) } := by
  intro hq₁ isExp g' mcl
  have hfOut : ∀ k, (Function.update g.e.fSessions (PAKESessionKey.mk 1 sid)
      (some { rec1 with status := rst }) k).bind APAKESessionRecord.outcome =
      (g.e.fSessions k).bind APAKESessionRecord.outcome := fun k => by
    by_cases hk : k = PAKESessionKey.mk 1 sid <;> simp [hk, hfs1, Function.update_of_ne]
  have hrw1' : (g.e.roCache.lookup hq₁).or ((g.fixedRO hq₁).or (roFn hq₁)) = some rw₁ := hrw1
  have hfm' : ∀ sid', g'.isFreshMatch C sid' = g.isFreshMatch C sid' := fun sid' => by
    unfold GhostState.isFreshMatch GhostState.clientPw GhostState.regPw
    rcases eq_or_ne sid' sid with rfl | hsid
    · cases g.e.simServers sid' <;> cases hp : rec1.password <;> simp [g', hfs1, hsc, hbn, hp]
    · have hne1 : PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 1 sid :=
        fun h => hsid (congrArg PAKESessionKey.sid h)
      simp only [g', Function.update_of_ne hsid, Function.update_of_ne hne1]
  have hsvr : ∀ sid', (buildMidState C g' roFn extras).servers sid' =
      (buildMidState C g roFn extras).servers sid' := fun sid' => by
    dsimp only [buildMidState]
    rw [hfm' sid']
    simp only [g', hfOut]
    rcases eq_or_ne sid' sid with rfl | hsid
    · simp only [Function.update_self, hsc, Option.bind_some, hbn]
    · simp only [Function.update_of_ne hsid]
  have hcl : ∀ sid', (buildMidState C g' roFn extras).clients sid' =
      Function.update (buildMidState C g roFn extras).clients sid (some mcl) sid' := fun sid' => by
    dsimp only [buildMidState]
    rcases eq_or_ne sid' sid with rfl | hsid
    · simp only [g', Function.update_self, huid1, hpw1, Option.getD_some, hbn,
        Option.map_some, Option.map_none, mcl, hq₁] at *
      rw [hrw1']
    · have hne1 : PAKESessionKey.mk 1 sid' ≠ PAKESessionKey.mk 1 sid :=
        fun h => hsid (congrArg PAKESessionKey.sid h)
      rw [hfm' sid']
      simp only [g', Function.update_of_ne hsid, Function.update_of_ne hne1, hfOut]
  have hres := buildMidState_ext_cons_blindGuess C g g' hinv hinv' roFn extras
    (buildMidState C g roFn extras).servers
    (Function.update (buildMidState C g roFn extras).clients sid (some mcl))
    ((g.e.roCache.lookup hq₁).isNone && !isExp) hq₁ rwGuess rw₁
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => hrw1) hsvr hcl (fun s => by
      rcases eq_or_ne s sid with rfl | hsid <;>
        simp [Function.update_of_ne, mcl, buildMidState, *]) (fun _ => rfl)
  rw [show decide (((g.e.roCache.lookup hq₁).isNone && !isExp) = true ∧ rwGuess = rw₁) =
      decide ((g.e.roCache.lookup hq₁).isNone ∧ isExp = false ∧ rwGuess = rw₁) from
    decide_eq_decide.mpr (by simp [Bool.and_eq_true, and_assoc])] at hres
  have hmcl : (buildMidState C g roFn extras).clients sid =
      some ⟨cl.uid, pw1, some cl.salt, some rw₁, cl.pakeStatus, none, rec1.outcome⟩ := by
    dsimp only [hq₁] at hrw1'
    simp [buildMidState, hfs1, hsc, huid1, hpw1, hrw1', hbn]
  exact ⟨hmcl, hres⟩

private theorem g2Relate_comm_testPwdClient (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (hp : p ≠ 0)
    (rwGuess : List Bool) (g : GhostState) (hinv : GhostInv C g) :
    (ghostStep saltLen outLen keyLen kcLen κ C
        (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) g).bind
        (fun (a, g') => (g2Relate outLen keyLen kcLen κ C g').map (a, ·)) =
      (g2Relate outLen keyLen kcLen κ C g).bind
        (midStep false saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess)))))) := by
  cases hsc : g.e.simClients sid
  · exact g2Relate_comm_testPwd_noop saltLen outLen keyLen kcLen κ C sid p rwGuess g
      (by simp [ghostStep, hp, hsc]) fun _ _ _ => by cases hfs : g.e.fSessions ⟨1, sid⟩ <;>
        simp [midStep, midStepSub, buildMidState, hp, hsc, hfs]
  · next cl =>
    obtain ⟨_, ⟨rec1, pw1, hfs1, huid1, hpw1, hkn, hfr1, _, _, hbo1⟩, _⟩ := hinv.simCl sid cl hsc
    let hq₁ : PAKEtoAPAKEHashQuery := ⟨cl.uid, cl.salt, pw1⟩
    cases hfr : cl.pakeStatus == .fresh && cl.pakeBundle.isNone
    · exact g2Relate_comm_testPwd_noop saltLen outLen keyLen kcLen κ C sid p rwGuess g
        (by simp [ghostStep, hp, hsc, hfr]) fun r hr _ => by
          obtain ⟨w, hw⟩ := roLookup_isSome_of_known outLen κ g r hr ⟨cl.uid, cl.salt, pw1⟩ hkn
          simp [midStep, midStepSub, buildMidState, hp, hfs1, hsc, huid1, hpw1, hw, hfr]
    · obtain ⟨hcl_fr, hbn⟩ := pakeStatus_fresh_and_none hfr
      let isExp : Bool := if (0 : Fin 2) ∈ C then match g.e.files cl.uid with
        | some (pwReg, sf) => decide (sf.salt = cl.salt ∧ pwReg = pw1) | none => false else false
      let useImp : Bool := if (0 : Fin 2) ∈ C then match g.e.files cl.uid with
        | some (_, sf) => sf.salt == cl.salt && sf.rw == rwGuess | none => false else false
      let fp := findHashPreimage cl.uid cl.salt rwGuess g.e.roCache
      let ok : Bool := if useImp then decide (g.regPw cl.uid = some pw1)
        else match fp with | some pwG => decide (pwG = pw1) | none => false
      let st : PAKEStatus := if ok then .compromised else .interrupted
      let rst := if useImp || fp.isSome then st else rec1.status
      let g' : GhostState := { g with
        e := { g.e with
          fSessions := Function.update g.e.fSessions ⟨1, sid⟩ (some { rec1 with status := rst })
          simClients := Function.update g.e.simClients sid (some { cl with pakeStatus := st }) }
        blindGuesses := if (g.e.roCache.lookup hq₁).isNone && !isExp then
          (hq₁, rwGuess) :: g.blindGuesses else g.blindGuesses }
      have hgs : ghostStep saltLen outLen keyLen kcLen κ C
          (.inr (.inr (.sub 0 (.inr (.testPwd sid p rwGuess))))) g =
          PMF.pure (.inr (.inr ⟨0, .inr (.testResult ok)⟩), g') := by
        simp only [ghostStep, hp, ↓reduceIte, hsc, hfr, ok, st, rst, g', hq₁, isExp,
          show (g.clientPw sid).getD [] = pw1 by simp [GhostState.clientPw, hfs1, hpw1]]
        by_cases huse : useImp = true
        · by_cases h0 : (0 : Fin 2) ∈ C <;> rcases hgf : g.e.files cl.uid with _ | ⟨p, s⟩ <;>
            simp [useImp, h0, hgf] at huse
          simp [useImp, h0, hgf, huse.1.symm, huse.2.symm, hfs1, huid1, hfr1 hcl_fr, hbo1 hbn,
            hpw1, GhostState.regPw, EagerIdealState.applyImpersonate, beq_eq_decide_eq]
        · have hupd := update_some_eq_self _ hfs1 (match rec1, huid1, hpw1, hfr1 hcl_fr, hbo1 hbn
            with | ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl)
          by_cases h0 : (0 : Fin 2) ∈ C <;> rcases hgf : g.e.files cl.uid with _ | ⟨p, s⟩
          all_goals simp only [useImp, h0, hgf, Bool.and_eq_true, beq_iff_eq, ↓reduceIte] at huse
          all_goals cases hro : (g.e.roCache.lookup hq₁).isNone <;>
            cases hfp : findHashPreimage cl.uid cl.salt rwGuess g.e.roCache <;>
            simp [*, useImp, fp, hfr1 hcl_fr, hbo1 hbn, EagerIdealState.applyTestPwd,
              EagerIdealState.sessionPassword, (by decide : (1 : Fin 2) ≠ 0),
              show ∀ x, (x == pw1) = decide (x = pw1) from fun _ => Bool.eq_iff_iff.mpr (by simp)]
      rw [hgs]
      refine g2Relate_comm_det outLen keyLen kcLen κ C g g' _ _ rfl rfl fun r hr ex _ => ?_
      obtain ⟨rw₁, hrw1⟩ := roLookup_isSome_of_known outLen κ g r hr ⟨cl.uid, cl.salt, pw1⟩ hkn
      obtain ⟨hmcl, hms⟩ := buildMidState_testPwdClient_eq C g hinv sid cl rwGuess hsc hbn rec1
        pw1 hfs1 huid1 hpw1 rst st (ghostStep_testPwd_client_inv saltLen outLen keyLen kcLen κ C
          sid p hp rwGuess g hinv (.inr (.inr ⟨0, .inr (.testResult ok)⟩)) g' (by simp [hgs]))
        r ex rw₁ hrw1
      simp only [midStep, midStepSub, hp, ↓reduceIte, hmcl, hcl_fr, beq_self_eq_true,
        Option.isNone_none, Bool.and_self, Bool.false_eq_true, buildMidState_regPw, ok, fp, st,
        isExp, useImp, g', hq₁, buildMidState_advRO] at hms ⊢
      by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte, Bool.false_eq_true] at hms ⊢
      on_goal 1 => simp only [buildMidState_files_of_mem C g h0 r ex cl.uid] at hms ⊢
      all_goals exact congrArg (PMF.pure ·) (congrArg _ hms.symm)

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
