/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalRealMidBase
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 2 (Part A2): Identical-Until-Bad Bound Between `G₀` and `G₁`

Proves `MidInv` preservation and `bad`-flag absorption for `G₁ := midStep false`, pointwise
agreement between `G₁` and `G₀ := midStep true` on transitions with
`s.bad = false ∧ s'.bad = false`, and the resulting all-events `CloseTo` bound `closeTo_g0_g1`.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.closeTo_g0_g1`: `CloseTo` bound between `G₀` and `G₁`
  by `Pr[bad = true in G₁]`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open Polynomial Probability Function
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. List and RO-table injectivity helpers -/

/-- Combined `MidState.roLookup` is injective on good states satisfying `MidInv C`. -/
private theorem roLookup_inj_of_midInv {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false)
    {q₁ q₂ : PAKEtoAPAKEHashQuery} {v : List Bool}
    (h₁ : s.roLookup q₁ = some v) (h₂ : s.roLookup q₂ = some v) : q₁ = q₂ := by
  obtain ⟨_, hHmem, _, _, _, hg⟩ := hinv
  rcases List.nodup_append.mp (hg hgood).1 with ⟨hndAdv, hndHon, hdisj⟩
  have hcontra {qA qH : PAKEtoAPAKEHashQuery} {vA : List Bool}
      (hA : s.advRO.lookup qA = some vA) (hH : s.honestRO qH = some vA) : False :=
    hdisj vA (List.mem_map.mpr ⟨(qA, vA), List.mem_of_lookup_eq_some hA, rfl⟩)
      vA (List.mem_filterMap.mpr ⟨qH, hHmem qH (by simp [hH]), hH⟩) rfl
  dsimp only [MidState.roLookup] at h₁ h₂
  cases ha₁ : s.advRO.lookup q₁ <;> cases ha₂ : s.advRO.lookup q₂ <;>
    simp only [ha₁, ha₂, Option.some_or, Option.none_or, Option.some.injEq] at h₁ h₂
  · exact Cslib.ForMathlib.List.eq_of_filterMap_nodup hndHon
      (hHmem q₁ (by simp [h₁])) (hHmem q₂ (by simp [h₂])) h₁ h₂
  · exact (hcontra ha₂ (h₂ ▸ h₁)).elim
  · exact (hcontra ha₁ (h₁ ▸ h₂)).elim
  · exact congrArg Prod.fst (List.inj_on_of_nodup_map hndAdv
      (List.mem_of_lookup_eq_some ha₁) (List.mem_of_lookup_eq_some ha₂) (h₁.trans h₂.symm))

/-- When RO outputs in `l` are duplicate-free, `findHashPreimage` recovers `hq.pw` for `(hq, v)`. -/
private theorem findHashPreimage_eq_some_of_mem {l : List (PAKEtoAPAKEHashQuery × List Bool)}
    (hndSnd : (l.map Prod.snd).Nodup) {hq : PAKEtoAPAKEHashQuery} {v : List Bool}
    (hm : (hq, v) ∈ l) : findHashPreimage hq.uid hq.salt v l = some hq.pw := by
  dsimp only [findHashPreimage]
  induction l with
  | nil => cases hm
  | cons hd tl ih =>
    rcases hd with ⟨hq', v'⟩
    simp only [List.map_cons, List.nodup_cons] at hndSnd
    rcases List.mem_cons.mp hm with heq | htl
    · cases heq
      simp
    · have hne : v' ≠ v := fun h => hndSnd.1 (h ▸ List.mem_map.mpr ⟨(hq, v), htl, rfl⟩)
      simp only [List.find?_cons, beq_eq_false_iff_ne.mpr hne, Bool.and_false]
      exact ih hndSnd.2 htl

/-- Every `some pw` returned by `findHashPreimage` witnesses membership of `({uid, salt, pw}, rw)`
in `l`. -/
private theorem mem_of_findHashPreimage_eq_some {l : List (PAKEtoAPAKEHashQuery × List Bool)}
    {uid : APAKEUserId} {salt rw pw : List Bool}
    (h : findHashPreimage uid salt rw l = some pw) :
    (({ uid := uid, salt := salt, pw := pw } : PAKEtoAPAKEHashQuery), rw) ∈ l := by
  simp only [findHashPreimage, Option.map_eq_some_iff, List.find?_eq_some_iff_append,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨u, s, p⟩, v⟩, ⟨⟨⟨rfl, rfl⟩, rfl⟩, l₁, l₂, rfl, _⟩, rfl⟩
  exact List.mem_append_right l₁ (List.mem_cons_self ..)

/-! ### 2. Sticky `bad`-flag monotonicity for `midStep` -/

private theorem midEvalAdvRO_bad_monotone (isReal : Bool) (outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (s : MidState)
    (hb : s.bad = true) (v : List Bool) (s' : MidState)
    (hm : (v, s') ∈ (midEvalAdvRO isReal outLen κ C hq s).support) : s'.bad = true := by
  dsimp only [midEvalAdvRO] at hm
  repeat' split at hm
  all_goals
    supp_cases hm
    simp only [hb, Bool.true_or]

private theorem midStepParty_bad_monotone (isReal : Bool) (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (inp : APAKEInput)
    (s : MidState) (hb : s.bad = true) (a : Option (APAKEOutput (List Bool))) (s' : MidState)
    (hm : (a, s') ∈ (midStepParty isReal saltLen outLen κ C i inp s).support) :
    s'.bad = true := by
  cases inp with
  | storePwdFile _ _ =>
    dsimp only [midStepParty] at hm
    repeat' split at hm
    all_goals
      supp_cases hm <;>
        first
        | simp only [hb]
        | rename_i hm
          split at hm <;> supp_cases hm <;> simp only [hb, Bool.true_or]
  | compromiseFile _ | serverSession _ _ | clientSession _ _ _ | poll _ =>
    dsimp only [midStepParty] at hm
    repeat' split at hm
    all_goals
      supp_cases hm
      exact hb

private theorem midStepOuterNet_bad_monotone (isReal : Bool) (outLen keyLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ) (s : MidState) (hb : s.bad = true)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepOuterNet isReal outLen keyLen κ C nq s).support) : s'.bad = true := by
  cases nq <;> dsimp only [midStepOuterNet] at hm
  all_goals
    repeat' split at hm
    all_goals
      supp_cases hm
      simp only [hb, Bool.true_or]

private theorem midStepSub_bad_monotone (isReal : Bool) (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (s : MidState) (hb : s.bad = true)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepSub isReal outLen keyLen kcLen κ C j sq s).support) :
    s'.bad = true := by
  fin_cases j
  · rcases sq with ⟨_, _⟩ | bq
    · supp_cases hm [midStepSub]
      exact hb
    · cases bq <;> dsimp only [midStepSub] at hm
      all_goals
        repeat' split at hm
        all_goals
          supp_cases hm
          simp only [hb, Bool.true_or]
  · rcases sq with ⟨i, hq⟩ | hq <;> dsimp only [midStepSub] at hm
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hm <;> supp_cases hm
      · exact midEvalAdvRO_bad_monotone isReal outLen κ C hq s hb _ _ ‹_›
      · exact hb
    · supp_cases hm
      exact midEvalAdvRO_bad_monotone isReal outLen κ C hq s hb _ _ ‹_›

/-- Full `bad`-flag monotonicity for `midStep`. -/
private theorem midStep_bad_monotone (isReal : Bool) (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (s : MidState) (hb : s.bad = true)
    (x : PAKEtoAPAKELocalExecSpec q × MidState)
    (hm : x ∈ (midStep isReal saltLen outLen keyLen kcLen κ C q s).support) :
    x.2.bad = true := by
  rcases q with ⟨i, inp⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
  · exact midStepParty_bad_monotone isReal saltLen outLen κ C i inp s hb x.1 x.2 hm
  · supp_cases hm [midStep]
    exact hb
  · exact midStepOuterNet_bad_monotone isReal outLen keyLen κ C nq s hb x.1 x.2 hm
  · exact midStepSub_bad_monotone isReal outLen keyLen kcLen κ C j sq s hb x.1 x.2 hm

/-! ### 3. `MidInv` preservation for good transitions of `G₁` (`midStep false`) -/

/-- On good states satisfying `MidInv C`, `midEvalAdvRO false` equals `midEvalAdvRO true`. -/
private theorem midEvalAdvRO_false_eq_true_of_good (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (s : MidState)
    (hinv : MidInv C s) (hgood : s.bad = false) :
    midEvalAdvRO false outLen κ C hq s = midEvalAdvRO true outLen κ C hq s := by
  obtain ⟨_, hFileRO, _, _⟩ := hinv.2.2.2.2.2 hgood
  dsimp only [midEvalAdvRO]
  simp only [Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  cases ha : s.advRO.lookup hq with
  | some _ => rfl
  | none =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · cases hgf : s.files hq.uid with
      | none => simp [h0]
      | some x =>
        rcases x with ⟨pwReg, sf⟩
        by_cases hm : sf.salt = hq.salt ∧ hq.pw = pwReg
        · rcases hm with ⟨hsalt, hpw⟩
          have hro := hFileRO hq.uid pwReg sf hgf
          have hqeq : ({ uid := hq.uid, salt := sf.salt, pw := pwReg } : PAKEtoAPAKEHashQuery) =
              hq := by
            cases hq
            simp_all
          rw [hqeq] at hro
          simp only [MidState.roLookup, ha, Option.none_or] at hro
          simp [h0, hsalt, hpw, hro]
        · simp [h0, hm]
    · simp [h0]

/-- Rebuilds `MidInv C` when only the RO tables (`advRO`, `honestRO`, `honestROKeys`, `bad`)
change while preserving existing `roLookup` bindings. -/
private theorem midInv_of_ro_update {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false)
    (adv : List (PAKEtoAPAKEHashQuery × List Bool))
    (ho : PAKEtoAPAKEHashQuery → Option (List Bool))
    (keys : List PAKEtoAPAKEHashQuery) (b : Bool)
    (hDisj' : ∀ q', (adv.lookup q').isSome → ho q' = none)
    (hHm' : ∀ q', (ho q').isSome → q' ∈ keys) (hHs' : ∀ q' ∈ keys, (ho q').isSome)
    (hndK' : keys.Nodup) (hndA' : (adv.map Prod.fst).Nodup)
    (hndAll' : (adv.map Prod.snd ++ keys.filterMap ho).Nodup)
    (hro_pres : ∀ q' v', s.roLookup q' = some v' → ((adv.lookup q').or (ho q')) = some v') :
    MidInv C { s with
      advRO := adv, honestRO := ho, honestROKeys := keys, bad := b } := by
  obtain ⟨⟨hS, hC, _⟩, _, _, _, _, hg⟩ := hinv
  obtain ⟨_, hFileRO, hSvrFile, hClRO⟩ := hg hgood
  exact ⟨⟨hS, hC, hDisj'⟩, hHm', hHs', hndK', hndA', fun _ =>
    ⟨hndAll', fun u pw sf hf => hro_pres _ _ (hFileRO u pw sf hf), hSvrFile,
      fun sid cl sa r hcl hs hr => hro_pres _ _ (hClRO sid cl sa r hcl hs hr)⟩⟩

/-- Rebuilds `MidInv C` when updating `servers` at `sid` (with optional `pakeOrder` / `bad`). -/
private theorem midInv_update_server {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false) {sid : PAKESessionId} {sv : MidServerRec}
    (h0 : (0 : Fin 2) ∉ C)
    (hfile : ∃ pw sf, s.files sv.uid = some (pw, sf) ∧ sv.salt = sf.salt ∧ sv.rw = sf.rw)
    (ord : List PAKESessionKey := s.pakeOrder) (b : Bool := s.bad) :
    MidInv C { s with
      servers := Function.update s.servers sid (some sv), pakeOrder := ord, bad := b } := by
  obtain ⟨⟨hS, hC, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv
  obtain ⟨hndAll, hFileRO, hSvrFile, hClRO⟩ := hg hgood
  refine ⟨⟨fun sid' s' hs' => ?_, hC, hDisj⟩, hHmem, hHsome, hndK, hndA,
    fun _ => ⟨hndAll, hFileRO, fun sid' s' hs' => ?_, hClRO⟩⟩
  · rcases eq_or_ne sid' sid with rfl | hne
    · exact h0
    · exact hS sid' s' (by simpa only [Function.update_of_ne hne] using hs')
  · rcases eq_or_ne sid' sid with rfl | hne
    · cases Option.some.inj (by simpa using hs')
      exact hfile
    · exact hSvrFile sid' s' (by simpa only [Function.update_of_ne hne] using hs')

/-- Rebuilds `MidInv C` when updating `clients` at `sid` (with optional `pakeOrder` / `bad`). -/
private theorem midInv_update_client {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false) {sid : PAKESessionId} {cl : MidClientRec}
    (h1 : (1 : Fin 2) ∉ C) (hiff : cl.salt.isSome ↔ cl.rw.isSome)
    (hnone : cl.salt = none → cl.pakeStatus = .fresh ∧ cl.pakeBundle = none)
    (hro : ∀ sa r, cl.salt = some sa → cl.rw = some r →
      s.roLookup { uid := cl.uid, salt := sa, pw := cl.pw } = some r)
    (ord : List PAKESessionKey := s.pakeOrder) (b : Bool := s.bad) :
    MidInv C { s with
      clients := Function.update s.clients sid (some cl), pakeOrder := ord, bad := b } := by
  obtain ⟨⟨hS, hC, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv
  obtain ⟨hndAll, hFileRO, hSvrFile, hClRO⟩ := hg hgood
  refine ⟨⟨hS, fun sid' c' hc' => ?_, hDisj⟩, hHmem, hHsome, hndK, hndA,
    fun _ => ⟨hndAll, hFileRO, hSvrFile, fun sid' c' sa r hc' hs' hr' => ?_⟩⟩
  · rcases eq_or_ne sid' sid with rfl | hne
    · cases Option.some.inj (by simpa using hc')
      exact ⟨h1, hiff, hnone⟩
    · exact hC sid' c' (by simpa only [Function.update_of_ne hne] using hc')
  · rcases eq_or_ne sid' sid with rfl | hne
    · cases Option.some.inj (by simpa using hc')
      exact hro sa r hs' hr'
    · exact hClRO sid' c' sa r (by simpa only [Function.update_of_ne hne] using hc') hs' hr'

/-- Updating an existing server record while preserving `(uid, salt, rw)` preserves `MidInv C`. -/
private theorem midInv_update_server_meta {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false) {sid : PAKESessionId} {sv sv' : MidServerRec}
    (hgs : s.servers sid = some sv) (b : Bool)
    (huid : sv'.uid = sv.uid := by rfl) (hsalt : sv'.salt = sv.salt := by rfl)
    (hrw : sv'.rw = sv.rw := by rfl) :
    MidInv C { s with servers := Function.update s.servers sid (some sv'), bad := b } :=
  midInv_update_server hinv hgood (hinv.1.1 sid sv hgs)
    (by
      rw [huid, hsalt, hrw]
      exact (hinv.2.2.2.2.2 hgood).2.2.1 sid sv hgs) (b := b)

/-- Updating an existing client record while keeping `(uid, pw, salt, rw)` preserves `MidInv C`. -/
private theorem midInv_update_client_meta {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false) {sid : PAKESessionId} {cl cl' : MidClientRec}
    {salt : List Bool} (hgc : s.clients sid = some cl) (hs : cl.salt = some salt) (b : Bool)
    (huid : cl'.uid = cl.uid := by rfl) (hpw : cl'.pw = cl.pw := by rfl)
    (hsalt : cl'.salt = cl.salt := by rfl) (hrw : cl'.rw = cl.rw := by rfl) :
    MidInv C { s with clients := Function.update s.clients sid (some cl'), bad := b } :=
  midInv_update_client hinv hgood (hinv.1.2.1 sid cl hgc).1
    (hsalt ▸ hrw ▸ (hinv.1.2.1 sid cl hgc).2.1) (fun h => by cases hs.symm.trans (hsalt ▸ h))
    (fun sa r hs' hr' => by
      rw [huid, hpw]
      exact (hinv.2.2.2.2.2 hgood).2.2.2 sid cl sa r hgc (hsalt ▸ hs') (hrw ▸ hr')) (b := b)

/-- `midEvalAdvRO false` preserves `MidInv C` on good-to-good transitions. -/
private theorem midEvalAdvRO_preserves_midInv (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (v : List Bool) (s' : MidState)
    (hm : (v, s') ∈ (midEvalAdvRO false outLen κ C hq s).support) (hgood' : s'.bad = false) :
    MidInv C s' := by
  rw [midEvalAdvRO_false_eq_true_of_good outLen κ C hq s hinv hgood] at hm
  have ⟨⟨_, _, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv
  have hndAll := (hg hgood).1
  simp only [midEvalAdvRO, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
  cases ha : s.advRO.lookup hq with
  | some _ =>
    supp_cases hm [ha]
    exact hinv
  | none =>
    simp only [ha] at hm
    have hndA' : (((hq, v) :: s.advRO).map Prod.fst).Nodup := List.nodup_cons.mpr
      ⟨fun h => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
        simpa using List.lookup_eq_none_iff.mp ha e he, hndA⟩
    cases hh : s.honestRO hq with
    | some w =>
      supp_cases hm [hh]
      refine midInv_of_ro_update hinv hgood ((hq, v) :: s.advRO) (update s.honestRO hq none)
        (s.honestROKeys.filter (· != hq)) s.bad
        (fun q' hq' => (eq_or_ne q' hq).elim (fun h => by simp [h]) fun hqk =>
          (update_of_ne hqk ..).trans (hDisj q'
            (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] using hq')))
        (fun q' hq' =>
          have hne : q' ≠ hq := fun h => by simp [h] at hq'
          List.mem_filter.mpr ⟨hHmem q' (by simpa [hne] using hq'), bne_iff_ne.mpr hne⟩)
        (fun q' hq' =>
          let ⟨hm', hne⟩ := List.mem_filter.mp hq'
          by simpa [bne_iff_ne.mp hne] using hHsome q' hm')
        (hndK.filter _) hndA'
        ((List.perm_middle.symm.trans (List.Perm.append_left _
          (Cslib.ForMathlib.List.perm_cons_filterMap_filter_update_none s.honestROKeys hndK
            s.honestRO hq v (hHmem hq (by simp [hh])) hh))).nodup_iff.mpr hndAll)
        fun q' v' hlk => by
          rcases eq_or_ne q' hq with rfl | hqk
          · simpa [MidState.roLookup, ha, hh] using hlk
          · simpa [MidState.roLookup, List.lookup_cons, beq_eq_false_iff_ne.mpr hqk, hqk] using hlk
    | none =>
      supp_cases hm [hh] with ⟨w, _, rfl, rfl⟩
      have hw_nm : w ∉ s.allROOutputs := by simpa [hgood] using hgood'
      refine midInv_of_ro_update hinv hgood ((hq, w) :: s.advRO) s.honestRO s.honestROKeys
        (s.bad || decide (w ∈ s.allROOutputs))
        (fun q' hq' => (eq_or_ne q' hq).elim (fun h => h ▸ hh) fun hqk =>
          hDisj q' (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] using hq'))
        hHmem hHsome hndK hndA'
        (by simpa [MidState.allROOutputs] using List.nodup_cons.mpr ⟨hw_nm, hndAll⟩)
        fun q' v' hlk =>
          have hne : q' ≠ hq := fun heq => by simp [heq, MidState.roLookup, ha, hh] at hlk
          by simpa [MidState.roLookup, List.lookup_cons, beq_eq_false_iff_ne.mpr hne] using hlk

/-- Inserting a fresh `(hq, rw)` pair into `honestRO` preserves `MidInv C` and binds `hq`. -/
private theorem midInv_addHonestRO {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false)
    (hq : PAKEtoAPAKEHashQuery) (rw : List Bool)
    (hnone : s.roLookup hq = none) (hrw_nm : rw ∉ s.allROOutputs) :
    let s₁ := { s with
      honestRO := Function.update s.honestRO hq (some rw)
      honestROKeys := hq :: s.honestROKeys }
    MidInv C s₁ ∧ s₁.roLookup hq = some rw := by
  have ⟨⟨_, _, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv
  have ha_none : s.advRO.lookup hq = none := by
    cases ha : s.advRO.lookup hq <;> simp [MidState.roLookup, ha] at hnone ⊢
  have hh_none : s.honestRO hq = none := by simpa [MidState.roLookup, ha_none] using hnone
  have hhq_nm : hq ∉ s.honestROKeys := fun h => by simpa [hh_none] using hHsome hq h
  have hfm : s.honestROKeys.filterMap (update s.honestRO hq (some rw)) =
      s.honestROKeys.filterMap s.honestRO :=
    List.filterMap_congr rfl fun x hx => update_of_ne (fun (h : x = hq) => hhq_nm (h ▸ hx)) ..
  refine ⟨midInv_of_ro_update hinv hgood s.advRO (update s.honestRO hq (some rw))
      (hq :: s.honestROKeys) s.bad
      (fun q' hq' => by
        simpa [show q' ≠ hq from fun h => by simp [h, ha_none] at hq'] using hDisj q' hq')
      (fun q' hq' => (eq_or_ne q' hq).elim (fun h => h ▸ List.mem_cons_self ..) fun hqk =>
        List.mem_cons_of_mem _ (hHmem q' (by simpa [hqk] using hq')))
      (fun q' hq' => (List.mem_cons.mp hq').elim (fun h => by simp [h]) fun htl => by
        simpa [show q' ≠ hq from fun h => hhq_nm (h ▸ htl)] using hHsome q' htl)
      (List.nodup_cons.mpr ⟨hhq_nm, hndK⟩) hndA
      (by simpa only [List.filterMap_cons, update_self, hfm] using
        List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨hrw_nm, (hg hgood).1⟩))
      fun q' v' hlk => by
        simpa [MidState.roLookup, show q' ≠ hq from fun h => by simp [h, hnone] at hlk] using hlk,
    by simp [MidState.roLookup, ha_none]⟩

/-- `storePwdFile` `MidInv C` preservation for `midStepParty false`. -/
private theorem midStepParty_storePwdFile_false_preserves_midInv (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (uid : APAKEUserId) (pw : List Bool)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : Option (APAKEOutput (List Bool))) (s' : MidState)
    (hm : (a, s') ∈ (midStepParty false saltLen outLen κ C i (.storePwdFile uid pw) s).support)
    (hgood' : s'.bad = false) : MidInv C s' := by
  dsimp only [midStepParty] at hm
  by_cases hi : i ∈ C
  · supp_cases hm [hi]
    exact hinv
  simp only [hi, ↓reduceIte] at hm
  cases hgf : s.files uid with
  | some _ =>
    supp_cases hm [hgf]
    exact hinv
  | none =>
    simp only [hgf] at hm
    supp_cases hm with ⟨salt, _, ⟨_, _, _, rfl, rfl⟩ | ⟨_, hm⟩⟩
    · simp at hgood'
    · by_cases hhit : decide (salt ∈ s.allROSalts) = true
      · exfalso
        split at hm
        all_goals supp_cases hm
        all_goals simp [hhit] at hgood'
      · simp only [Bool.eq_false_iff.mpr hhit] at hm
        have hfinal (s₁ : MidState) (hinv₁ : MidInv C s₁) (hb₁ : s₁.bad = false)
            (hgf₁ : s₁.files uid = none) {rw : List Bool}
            (hro₁ : s₁.roLookup { uid := uid, salt := salt, pw := pw } = some rw) :
            MidInv C { s₁ with
              files := update s₁.files uid (some (pw, { salt := salt, rw := rw }))
              bad := false } :=
          let ⟨h1, h2, h3, h4, h5, hg⟩ := hinv₁
          let ⟨hndAll, hFileRO, hSvrFile, hClRO⟩ := hg hb₁
          ⟨h1, h2, h3, h4, h5, fun _ => ⟨hndAll, fun u pw' sf hf => by
              rcases eq_or_ne u uid with rfl | hu
              · rcases Prod.mk.inj (Option.some.inj (by simpa using hf)) with ⟨rfl, rfl⟩
                exact hro₁
              · exact hFileRO u pw' sf (by simpa [hu] using hf),
            fun sid sv hsv =>
              let ⟨pw', sf', hf, hs', hrw'⟩ := hSvrFile sid sv hsv
              ⟨pw', sf', by simp [show sv.uid ≠ uid from fun h => by simp [h, hgf₁] at hf, hf],
                hs', hrw'⟩, hClRO⟩⟩
        cases hlk : s.roLookup { uid := uid, salt := salt, pw := pw } with
        | some rw =>
          supp_cases hm [hlk]
          simpa [hgood] using hfinal s hinv hgood hgf hlk
        | none =>
          supp_cases hm [hlk] with ⟨rw, _, _, rfl⟩
          have hrw_nm : rw ∉ s.allROOutputs := by simpa [hgood] using hgood'
          obtain ⟨hinv₁, hro₁⟩ := midInv_addHonestRO hinv hgood _ rw hlk hrw_nm
          simpa [hgood, hrw_nm] using hfinal _ hinv₁ hgood hgf hro₁

/-- Party-port `MidInv C` preservation for `midStepParty false`. -/
private theorem midStepParty_false_preserves_midInv (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : Option (APAKEOutput (List Bool))) (s' : MidState)
    (hm : (a, s') ∈ (midStepParty false saltLen outLen κ C i x s).support)
    (hgood' : s'.bad = false) : MidInv C s' := by
  cases x with
  | storePwdFile uid pw =>
    exact midStepParty_storePwdFile_false_preserves_midInv saltLen outLen κ C i uid pw s
      hinv hgood a s' hm hgood'
  | compromiseFile _ | poll _ =>
    dsimp only [midStepParty] at hm
    repeat' split at hm
    all_goals
      supp_cases hm
      exact hinv
  | serverSession sid uid =>
    dsimp only [midStepParty] at hm
    repeat' split at hm
    all_goals
      supp_cases hm
      first
      | exact hinv
      | exact midInv_update_server hinv hgood (‹i = 0› ▸ ‹i ∉ C›)
          ⟨_, _, ‹s.files uid = some _›, rfl, rfl⟩ _
  | clientSession sid uid pw =>
    dsimp only [midStepParty] at hm
    repeat' split at hm
    all_goals
      supp_cases hm
      first
      | exact hinv
      | exact midInv_update_client hinv hgood (‹i = 1› ▸ ‹i ∉ C›) (by simp)
          (fun _ => ⟨rfl, rfl⟩) (fun _ _ h => by cases h)

/-- `deliverSalt` `MidInv C` preservation for `midStepOuterNet false`. -/
private theorem midStepOuterNet_deliverSalt_false_preserves_midInv (outLen keyLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (salt : List Bool)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepOuterNet false outLen keyLen κ C (.deliverSalt sid salt) s).support)
    (hgood' : s'.bad = false) : MidInv C s' := by
  dsimp only [midStepOuterNet] at hm
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] at hm
  · supp_cases hm
    exact hinv
  cases hgc : s.clients sid with
  | none =>
    supp_cases hm [hgc]
    exact hinv
  | some cl =>
    cases hs : cl.salt with
    | some _ =>
      supp_cases hm [hgc, hs]
      exact hinv
    | none =>
      simp only [hgc, hs] at hm
      have hfinal (s₁ : MidState) (hinv₁ : MidInv C s₁) (hb₁ : s₁.bad = false) {rw : List Bool}
          (hro₁ : s₁.roLookup { uid := cl.uid, salt := salt, pw := cl.pw } = some rw) (ord) :
          MidInv C { s₁ with
            clients := Function.update s₁.clients sid
              (some { cl with salt := some salt, rw := some rw })
            pakeOrder := ord, bad := false } :=
        midInv_update_client hinv₁ hb₁ h1 (by simp) (by simp)
          (fun _ _ hs' hr' => by
            cases Option.some.inj hs'
            cases Option.some.inj hr'
            exact hro₁) ord false
      cases hlk : s.roLookup { uid := cl.uid, salt := salt, pw := cl.pw } with
      | some rw =>
        supp_cases hm [hlk]
        simpa [hgood] using hfinal s hinv hgood hlk _
      | none =>
        supp_cases hm [hlk] with ⟨rw, _, _, rfl⟩
        have hrw_nm : rw ∉ s.allROOutputs := by simpa [hgood] using hgood'
        obtain ⟨hinv₁, hro₁⟩ := midInv_addHonestRO hinv hgood _ rw hlk hrw_nm
        simpa [hgood, hrw_nm] using hfinal _ hinv₁ hgood hro₁ _

/-- Outer-network `MidInv C` preservation for `midStepOuterNet false`. -/
private theorem midStepOuterNet_false_preserves_midInv (outLen keyLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepOuterNet false outLen keyLen κ C nq s).support)
    (hgood' : s'.bad = false) : MidInv C s' := by
  cases nq with
  | deliverSalt sid salt =>
    exact midStepOuterNet_deliverSalt_false_preserves_midInv outLen keyLen κ C sid salt s hinv
      hgood a s' hm hgood'
  | deliverServerConfirm _ _ | deliverClientConfirm _ _
  | readPwdFile _ | readServerSalt _ | readServerConfirm _ | readClientConfirm _ =>
    dsimp only [midStepOuterNet] at hm
    repeat' split at hm
    all_goals
      supp_cases hm
      first
      | exact hinv
      | exact midInv_update_client_meta hinv hgood ‹_› ‹_› _
      | exact midInv_update_server_meta hinv hgood ‹_› _

/-- Subroutine-port `MidInv C` preservation for `midStepSub false`. -/
private theorem midStepSub_false_preserves_midInv (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepSub false outLen keyLen kcLen κ C j sq s).support)
    (hgood' : s'.bad = false) : MidInv C s' := by
  fin_cases j
  · rcases sq with ⟨_, _⟩ | bq
    · supp_cases hm [midStepSub]
      exact hinv
    · cases bq <;> dsimp only [midStepSub] at hm
      all_goals
        repeat' split at hm
        all_goals
          supp_cases hm
          first
          | exact hinv
          | exact midInv_update_server_meta hinv hgood ‹_› _
          | exact midInv_update_client_meta hinv hgood ‹_› ‹_› _
  · rcases sq with ⟨i, hq⟩ | hq <;> dsimp only [midStepSub] at hm
    · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hm <;> supp_cases hm
      · exact midEvalAdvRO_preserves_midInv outLen κ C hq s hinv hgood _ _ ‹_› hgood'
      · exact hinv
    · supp_cases hm
      exact midEvalAdvRO_preserves_midInv outLen κ C hq s hinv hgood _ _ ‹_› hgood'

/-- Full `MidInv C` preservation for good-to-good transitions of `G₁` (`midStep false`). -/
private theorem midStep_false_preserves_midInv (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : PAKEtoAPAKELocalExecSpec q) (s' : MidState)
    (hm : (a, s') ∈ (midStep false saltLen outLen keyLen kcLen κ C q s).support)
    (hgood' : s'.bad = false) : MidInv C s' := by
  rcases q with ⟨i, x⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
  · exact midStepParty_false_preserves_midInv saltLen outLen κ C i x s hinv hgood a s' hm hgood'
  · supp_cases hm [midStep]
    exact hinv
  · exact midStepOuterNet_false_preserves_midInv outLen keyLen κ C nq s hinv hgood a s' hm hgood'
  · exact midStepSub_false_preserves_midInv outLen keyLen kcLen κ C j sq s hinv hgood a s' hm
      hgood'

/-! ### 4. Pointwise good-transition agreement between `G₁` and `G₀` -/

private theorem pmf_pure_bad_apply_eq_zero {α : Type} {a b : α} {s t : MidState}
    (ht : t.bad = false) (hs : s.bad = true) :
    PMF.pure (a, s) (b, t) = 0 := by
  rw [PMF.apply_eq_zero_iff]
  intro hm
  supp_cases hm
  simp [hs] at ht

private theorem pmf_pure_confirm_agree_good {α : Type} {a b : α} {s' : MidState}
    (hgood' : s'.bad = false) (realAcc idealAcc : Bool) (mkState : Bool → Bool → MidState)
    (hbad : ∀ acc, (mkState acc true).bad = true) :
    PMF.pure (a, mkState idealAcc (decide (realAcc ≠ idealAcc))) (b, s') =
      PMF.pure (a, mkState realAcc (decide (realAcc ≠ idealAcc))) (b, s') := by
  by_cases hacc : realAcc = idealAcc
  · subst hacc
    rfl
  · have hne : decide (realAcc ≠ idealAcc) = true := decide_eq_true hacc
    rw [hne, pmf_pure_bad_apply_eq_zero hgood' (hbad _), pmf_pure_bad_apply_eq_zero hgood' (hbad _)]

/-- Party-port pointwise agreement between `midStepParty false` and `midStepParty true` on
good-to-good transitions. -/
private theorem midStepParty_agree_good (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (s : MidState) (a : Option (APAKEOutput (List Bool))) (s' : MidState)
    (hgood' : s'.bad = false) :
    midStepParty false saltLen outLen κ C i x s (a, s') =
      midStepParty true saltLen outLen κ C i x s (a, s') := by
  cases x with
  | storePwdFile uid pw =>
    dsimp only [midStepParty]
    by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
    cases hgf : s.files uid with
    | some _ => rfl
    | none =>
      simp only [PMF.bind_apply]
      refine tsum_congr fun salt => congrArg (_ * ·) ?_
      by_cases hhit : decide (salt ∈ s.allROSalts) = true
      · simp only [hhit, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        have hzero (μ : PMF (Option (APAKEOutput (List Bool)) × MidState))
            (h : ∀ y ∈ μ.support, y.2.bad = true) : μ (a, s') = 0 :=
          (PMF.apply_eq_zero_iff ..).mpr fun hm => absurd (h (a, s') hm) (by simp [hgood'])
        rw [hzero _ fun _ hm => by
              supp_cases hm
              rfl,
          hzero _ fun _ hm => by split at hm <;> supp_cases hm <;> simp]
      · simp only [Bool.eq_false_iff.mpr hhit, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
  | compromiseFile _ | serverSession _ _ | clientSession _ _ _ | poll _ => rfl

/-- Outer-network pointwise agreement between `midStepOuterNet false` and `midStepOuterNet true`
on good-to-good transitions. -/
private theorem midStepOuterNet_agree_good (outLen keyLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ)
    (s : MidState) (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (s' : MidState) (hgood' : s'.bad = false) :
    midStepOuterNet false outLen keyLen κ C nq s (a, s') =
      midStepOuterNet true outLen keyLen κ C nq s (a, s') := by
  let ack : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR := .inr (.inl (.ack true))
  cases nq with
  | readPwdFile _ | readServerSalt _ | deliverSalt _ _
  | readServerConfirm _ | readClientConfirm _ => rfl
  | deliverServerConfirm sid tagS =>
    dsimp only [midStepOuterNet]
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    rcases hgc : s.clients sid with _ | ⟨uid, pw, _ | salt, rw, st, _ | b₁, _ | out⟩ <;> try rfl
    simpa only [Option.isNone_none, Bool.false_eq_true, ↓reduceIte] using
      pmf_pure_confirm_agree_good (a := ack) hgood' (decide (tagS = b₁.kcS))
        (s.idealAcceptServerConfirm C sid ⟨uid, pw, some salt, rw, st, some b₁, none⟩ salt b₁ tagS)
        (fun acc tb => { s with
          clients := Function.update s.clients sid (some
            ⟨uid, pw, some salt, rw, st, some b₁,
              some (if acc = true ∧ b₁.key.length = keyLen κ then .key b₁.key else .abort)⟩)
          bad := s.bad || tb })
        (fun _ => by simp)
  | deliverClientConfirm sid tagC =>
    dsimp only [midStepOuterNet]
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    rcases hgs : s.servers sid with _ | ⟨uid, salt, rw, st, _ | b₀, _ | out⟩ <;> try rfl
    simpa only [Option.isNone_none, Bool.false_eq_true, ↓reduceIte] using
      pmf_pure_confirm_agree_good (a := ack) hgood' (decide (tagC = b₀.kcC))
        (s.idealAcceptClientConfirm C sid ⟨uid, salt, rw, st, some b₀, none⟩ b₀ tagC)
        (fun acc tb => { s with
          servers := Function.update s.servers sid (some
            ⟨uid, salt, rw, st, some b₀,
              some (if acc = true ∧ b₀.key.length = keyLen κ then .key b₀.key else .abort)⟩)
          bad := s.bad || tb })
        (fun _ => by simp)

/-- When `s.roLookup {uid, salt, pw} = some rw` on a good `MidInv C` state and `rwGuess = rw`
forces `{uid, salt, pw}` into `s.advRO`, `findHashPreimage` matches `decide (rwGuess = rw)`. -/
private theorem testPwd_advRO_idealOk_eq_realOk {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false)
    {uid : APAKEUserId} {salt pw rw rwGuess : List Bool}
    (hro : s.roLookup { uid := uid, salt := salt, pw := pw } = some rw)
    (hadv : rwGuess = rw → (s.advRO.lookup { uid := uid, salt := salt, pw := pw }).isSome) :
    (match findHashPreimage uid salt rwGuess s.advRO with
      | some pwGuess => decide (pwGuess = pw)
      | none => false) = decide (rwGuess = rw) := by
  have hndAdvSnd : (s.advRO.map Prod.snd).Nodup :=
    (List.nodup_append.mp (hinv.2.2.2.2.2 hgood).1).1
  by_cases hrg : rwGuess = rw
  · subst hrg
    rcases Option.isSome_iff_exists.mp (hadv rfl) with ⟨v, hv⟩
    have hveq : v = rwGuess := by
      simpa only [MidState.roLookup, hv, Option.some_or, Option.some.injEq] using hro
    subst hveq
    simp [findHashPreimage_eq_some_of_mem hndAdvSnd (List.mem_of_lookup_eq_some hv)]
  · simp only [hrg, decide_false]
    cases hfp : findHashPreimage uid salt rwGuess s.advRO with
    | none => rfl
    | some pwG =>
      by_cases hpw : pwG = pw
      · subst hpw
        have hlk := (List.lookup_eq_some_iff_mem hinv.2.2.2.2.1).mpr
          (mem_of_findHashPreimage_eq_some hfp)
        simp only [MidState.roLookup, hlk, Option.some_or, Option.some.injEq] at hro
        exact absurd hro hrg
      · simp [hpw]

/-- Server-side (`p = 0`) `fpake.testPwd` pointwise agreement between `G₁` and `G₀` on good
transitions. -/
private theorem midStepSub_testPwd_server_agree_good (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (rwGuess : List Bool)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (s' : MidState) (hgood' : s'.bad = false) :
    midStepSub false outLen keyLen kcLen κ C 0 (.inr (.testPwd sid 0 rwGuess)) s (a, s') =
      midStepSub true outLen keyLen kcLen κ C 0 (.inr (.testPwd sid 0 rwGuess)) s (a, s') := by
  obtain ⟨_, hFileRO, hSvrFile, _⟩ := hinv.2.2.2.2.2 hgood
  dsimp only [midStepSub]
  simp only [↓reduceIte]
  cases hgs : s.servers sid with
  | none => rfl
  | some sv =>
    by_cases hfr : (sv.pakeStatus == .fresh && sv.pakeBundle.isNone) = true
    · simp only [hfr, ↓reduceIte]
      obtain ⟨pw₀, sf, hgf, hsalt, hrw⟩ := hSvrFile sid sv hgs
      have hreg : s.regPw sv.uid = some pw₀ := by simp [MidState.regPw, hgf]
      have hro₀ : s.roLookup { uid := sv.uid, salt := sv.salt, pw := pw₀ } = some sv.rw := by
        rw [hsalt, hrw]
        exact hFileRO sv.uid pw₀ sf hgf
      by_cases hbh : decide ((s.advRO.lookup
          { uid := sv.uid, salt := sv.salt, pw := (s.regPw sv.uid).getD [] }).isNone ∧
          rwGuess = sv.rw) = true
      · simp only [hbh, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
        rw [pmf_pure_bad_apply_eq_zero hgood' rfl, pmf_pure_bad_apply_eq_zero hgood' rfl]
      · have heq_ok :
            (match findHashPreimage sv.uid sv.salt rwGuess s.advRO with
              | some pwGuess => decide (s.regPw sv.uid = some pwGuess)
              | none => false) = decide (rwGuess = sv.rw) := by
          simpa only [hreg, Option.some.injEq, eq_comm] using
            testPwd_advRO_idealOk_eq_realOk hinv hgood hro₀ fun hrg => by
              cases ha : s.advRO.lookup { uid := sv.uid, salt := sv.salt, pw := pw₀ } with
              | none => exact absurd (by simp [hreg, ha, hrg]) hbh
              | some _ => rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hfp : findHashPreimage sv.uid sv.salt rwGuess s.advRO <;>
          simp only [hfp] at heq_ok ⊢ <;> simp only [heq_ok]
    · simp only [hfr, Bool.false_eq_true, ↓reduceIte]

/-- Client-side (`p = 1`) `fpake.testPwd` decision equality on good states whenever `blindHit` does
not fire. -/
private theorem client_testPwd_idealOk_eq_realOk {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false)
    {sid : PAKESessionId} {cl : MidClientRec} {salt rw₁ rwGuess : List Bool}
    (hgc : s.clients sid = some cl) (hs : cl.salt = some salt) (hrw : cl.rw = some rw₁)
    (hnbh : ¬decide ((s.advRO.lookup { uid := cl.uid, salt := salt, pw := cl.pw }).isNone ∧
      (if (0 : Fin 2) ∈ C then
        match s.files cl.uid with
        | some (pwReg, sf) => decide (sf.salt = salt ∧ pwReg = cl.pw)
        | none => false
      else false) = false ∧ rwGuess = rw₁) = true) :
    (if (if (0 : Fin 2) ∈ C then
        match s.files cl.uid with
        | some (_, sf) => sf.salt == salt && sf.rw == rwGuess
        | none => false
      else false) then decide (s.regPw cl.uid = some cl.pw)
     else match findHashPreimage cl.uid salt rwGuess s.advRO with
       | some pwGuess => decide (pwGuess = cl.pw)
       | none => false) = decide (rwGuess = rw₁) := by
  obtain ⟨_, hFileRO, _, hClRO⟩ := hinv.2.2.2.2.2 hgood
  have hro₁ := hClRO sid cl salt rw₁ hgc hs hrw
  have hfallback (hexpF : rwGuess = rw₁ → (if (0 : Fin 2) ∈ C then match s.files cl.uid with
      | some (pwReg, sf) => decide (sf.salt = salt ∧ pwReg = cl.pw) | none => false
    else false) = false) :=
    testPwd_advRO_idealOk_eq_realOk hinv hgood hro₁ fun hrg => by
      have hexp := hexpF hrg
      subst rwGuess
      cases ha : s.advRO.lookup { uid := cl.uid, salt := salt, pw := cl.pw } with
      | none => exact absurd (decide_eq_true ⟨by simp [ha], hexp, rfl⟩) hnbh
      | some _ => rfl
  by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte, Bool.false_eq_true]
  · rcases hgf : s.files cl.uid with _ | ⟨pwReg, sf⟩
    · exact hfallback fun _ => by simp [h0, hgf]
    · by_cases hu : (sf.salt == salt && sf.rw == rwGuess) = true <;>
        simp only [hu, Bool.false_eq_true, ↓reduceIte]
      · rcases Bool.and_eq_true _ _ |>.mp hu with ⟨hs_eq, hrw_eq⟩
        have hroF : s.roLookup ⟨cl.uid, salt, pwReg⟩ = some rwGuess :=
          beq_iff_eq.mp hs_eq ▸ beq_iff_eq.mp hrw_eq ▸ hFileRO cl.uid pwReg sf hgf
        by_cases hpw : pwReg = cl.pw
        · subst hpw
          simp [MidState.regPw, hgf, Option.some.inj (hroF.symm.trans hro₁)]
        · have hne : rwGuess ≠ rw₁ := fun heq => hpw <|
            congrArg PAKEtoAPAKEHashQuery.pw (roLookup_inj_of_midInv hinv hgood hroF (heq ▸ hro₁))
          simp [MidState.regPw, hgf, hpw, hne]
      · refine hfallback fun hrg => ?_
        subst hrg
        simp only [h0, hgf, ↓reduceIte, decide_eq_false_iff_not, not_and]
        rintro hsf_salt rfl
        have hroF : s.roLookup ⟨cl.uid, salt, cl.pw⟩ = some sf.rw := by
          simpa only [hsf_salt] using hFileRO cl.uid cl.pw sf hgf
        exact hu (by simp [hsf_salt, Option.some.inj (hroF.symm.trans hro₁)])
  · exact hfallback fun _ => by simp [h0]

/-- Client-side (`p = 1`) `fpake.testPwd` pointwise agreement between `G₁` and `G₀` on good
transitions. -/
private theorem midStepSub_testPwd_client_agree_good (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (rwGuess : List Bool)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (s' : MidState) (hgood' : s'.bad = false) :
    midStepSub false outLen keyLen kcLen κ C 0 (.inr (.testPwd sid 1 rwGuess)) s (a, s') =
      midStepSub true outLen keyLen kcLen κ C 0 (.inr (.testPwd sid 1 rwGuess)) s (a, s') := by
  simp only [midStepSub, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  cases hgc : s.clients sid with
  | none => rfl
  | some cl =>
    dsimp only
    cases hs : cl.salt with
    | none => rfl
    | some salt =>
      cases hrw : cl.rw with
      | none => rfl
      | some rw₁ =>
        dsimp only
        by_cases hfr : (cl.pakeStatus == .fresh && cl.pakeBundle.isNone) = true
        · simp only [hfr, ↓reduceIte]
          by_cases hbh : decide ((s.advRO.lookup ⟨cl.uid, salt, cl.pw⟩).isNone ∧
              (if (0 : Fin 2) ∈ C then match s.files cl.uid with
                | some (pwReg, sf) => decide (sf.salt = salt ∧ pwReg = cl.pw) | none => false
              else false) = false ∧ rwGuess = rw₁) = true
          · have hbad : (s.bad || decide ((s.advRO.lookup ⟨cl.uid, salt, cl.pw⟩).isNone ∧
                (if (0 : Fin 2) ∈ C then match s.files cl.uid with
                  | some (pwReg, sf) => decide (sf.salt = salt ∧ pwReg = cl.pw) | none => false
                else false) = false ∧ rwGuess = rw₁)) = true := by simp [hbh]
            rw [pmf_pure_bad_apply_eq_zero hgood' hbad, pmf_pure_bad_apply_eq_zero hgood' hbad]
          · have heq_ok := client_testPwd_idealOk_eq_realOk hinv hgood hgc hs hrw hbh
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hgf : s.files cl.uid <;>
              cases hfp : findHashPreimage cl.uid salt rwGuess s.advRO <;>
              (simp only [hgf, hfp] at heq_ok ⊢
               rw [heq_ok])
        · simp only [hfr, Bool.false_eq_true, ↓reduceIte]

/-- Under `MidInv C` on a good state, a client and server session share the same derived verifier
`rw` iff their `(uid, salt, pw)` match the registered file entry. -/
private theorem midInv_server_client_rw_eq_iff {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false)
    {sid : PAKESessionId} {sv : MidServerRec} {cl : MidClientRec}
    (hgs : s.servers sid = some sv) (hgc : s.clients sid = some cl) :
    (cl.uid = sv.uid ∧ cl.salt = some sv.salt ∧ s.regPw sv.uid = some cl.pw) ↔
      cl.rw = some sv.rw := by
  obtain ⟨_, hFileRO, hSvrFile, hClRO⟩ := hinv.2.2.2.2.2 hgood
  obtain ⟨pw₀, sf, hgf, hsalt, hrw₀⟩ := hSvrFile sid sv hgs
  have hreg : s.regPw sv.uid = some pw₀ := by simp [MidState.regPw, hgf]
  have hro₀ : s.roLookup { uid := sv.uid, salt := sv.salt, pw := pw₀ } = some sv.rw := by
    rw [hsalt, hrw₀]
    exact hFileRO sv.uid pw₀ sf hgf
  constructor
  · rintro ⟨huid, hs, hpw⟩
    rw [hreg, Option.some.injEq] at hpw
    rcases Option.isSome_iff_exists.mp ((hinv.1.2.1 sid cl hgc).2.1.mp (by simp [hs]))
      with ⟨rw₁, hrw₁⟩
    have hro₁ := hClRO sid cl sv.salt rw₁ hgc hs hrw₁
    rw [huid, ← hpw] at hro₁
    rw [hrw₁, Option.some.inj (hro₁.symm.trans hro₀)]
  · intro hrw₁
    rcases Option.isSome_iff_exists.mp ((hinv.1.2.1 sid cl hgc).2.1.mpr (by simp [hrw₁]))
      with ⟨salt, hs⟩
    rcases PAKEtoAPAKEHashQuery.mk.inj
        (roLookup_inj_of_midInv hinv hgood (hClRO sid cl salt sv.rw hgc hs hrw₁) hro₀)
      with ⟨huid, hs', hpw⟩
    exact ⟨huid, by rw [hs, hs'], by rw [hreg, hpw]⟩

/-- `fpake.newKey` pointwise agreement between `G₁` and `G₀` on good states. -/
private theorem midStepSub_newKey_agree_good (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (p : Fin 2) (chosen? : Option PAKEKeyBundle)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false) :
    midStepSub false outLen keyLen kcLen κ C 0 (.inr (.newKey sid p chosen?)) s =
      midStepSub true outLen keyLen kcLen κ C 0 (.inr (.newKey sid p chosen?)) s := by
  dsimp only [midStepSub]
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte]
    cases hgs : s.servers sid with | none => rfl | some sv =>
    by_cases hsome : sv.pakeBundle.isSome <;> simp only [hsome, Bool.false_eq_true, ↓reduceIte]
    cases hgc : s.clients sid with | none => rfl | some cl =>
    simp only [decide_eq_decide.mpr
      (and_congr_right fun _ => midInv_server_client_rw_eq_iff hinv hgood hgs hgc)]
  · simp only [hp, ↓reduceIte]
    rcases hgc : s.clients sid with _ | ⟨uid, pw, _ | salt, _ | rw₁, st, b, out⟩ <;> try rfl
    dsimp only
    by_cases hsome : b.isSome <;> simp only [hsome, Bool.false_eq_true, ↓reduceIte]
    cases hgs : s.servers sid with | none => rfl | some sv =>
    dsimp only
    have hiff := midInv_server_client_rw_eq_iff hinv hgood hgs hgc
    simp only [Option.some.injEq] at hiff
    have hmp : decide (sv.pakeStatus = .fresh ∧ sv.uid = uid ∧
        sv.salt = salt ∧ s.regPw sv.uid = some pw) =
        decide (sv.pakeStatus = .fresh ∧ sv.rw = rw₁) :=
      decide_eq_decide.mpr (and_congr_right fun _ => by
        rw [eq_comm (a := sv.uid), eq_comm (a := sv.salt), eq_comm (a := sv.rw), hiff])
    simp only [hmp]

/-- Subroutine-port pointwise agreement between `midStepSub false` and `midStepSub true` on
good-to-good transitions under `MidInv C`. -/
private theorem midStepSub_agree_good (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (s' : MidState) (hgood' : s'.bad = false) :
    midStepSub false outLen keyLen kcLen κ C j sq s (a, s') =
      midStepSub true outLen keyLen kcLen κ C j sq s (a, s') := by
  fin_cases j
  · rcases sq with ⟨_, _⟩ | bq
    · rfl
    · cases bq with
      | listSessions | readSession _ _ => rfl
      | testPwd sid p rwGuess =>
        fin_cases p
        · exact midStepSub_testPwd_server_agree_good outLen keyLen kcLen κ C sid rwGuess s
            hinv hgood a s' hgood'
        · exact midStepSub_testPwd_client_agree_good outLen keyLen kcLen κ C sid rwGuess s
            hinv hgood a s' hgood'
      | newKey sid p chosen? =>
        exact congrArg (fun μ => μ (a, s'))
          (midStepSub_newKey_agree_good outLen keyLen kcLen κ C sid p chosen? s hinv hgood)
  · rcases sq with ⟨i, hq⟩ | hq <;> dsimp only [midStepSub]
    · by_cases hi : i ∈ C <;>
        simp only [hi, ↓reduceIte,
          midEvalAdvRO_false_eq_true_of_good outLen κ C hq s hinv hgood]
    · rw [midEvalAdvRO_false_eq_true_of_good outLen κ C hq s hinv hgood]

/-- Full pointwise agreement between `G₁` (`midStep false`) and `G₀` (`midStep true`) on
good-to-good transitions under `MidInv C`. -/
private theorem g1_g0_agree_good (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : PAKEtoAPAKELocalExecSpec q) (s' : MidState) (hgood' : s'.bad = false) :
    midStep false saltLen outLen keyLen kcLen κ C q s (a, s') =
      midStep true saltLen outLen keyLen kcLen κ C q s (a, s') := by
  rcases q with ⟨i, x⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
  · exact midStepParty_agree_good saltLen outLen κ C i x s a s' hgood'
  · rfl
  · exact midStepOuterNet_agree_good outLen keyLen κ C nq s a s' hgood'
  · exact midStepSub_agree_good outLen keyLen kcLen κ C j sq s hinv hgood a s' hgood'

/-- `CloseTo` distance between `G₀` (`midStep true`) and `G₁` (`midStep false`), bounded by the
bad-event probability in `G₁`. -/
theorem closeTo_g0_g1 (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) :
    CloseTo
      ((ProbOracleComp.runWith (midStep true saltLen outLen keyLen kcLen κ C)
        (Z κ z) midInit).map Prod.fst)
      ((ProbOracleComp.runWith (midStep false saltLen outLen keyLen kcLen κ C)
        (Z κ z) midInit).map Prod.fst)
      ((ProbOracleComp.runWith (midStep false saltLen outLen keyLen kcLen κ C)
        (Z κ z) midInit).toOuterMeasure {x | x.2.bad = true}) := by
  have h := ProbOracleComp.closeTo_runWith_of_untilBad_inv
    (midStep false saltLen outLen keyLen kcLen κ C)
    (midStep true saltLen outLen keyLen kcLen κ C)
    (MidInv C) (fun s => s.bad = true)
    (fun q s hinv hnb a s' hm hnb' =>
      midStep_false_preserves_midInv saltLen outLen keyLen kcLen κ C q s hinv
        (Bool.eq_false_iff.mpr hnb) a s' hm (Bool.eq_false_iff.mpr hnb'))
    (fun q s hb x hm => midStep_bad_monotone false saltLen outLen keyLen kcLen κ C q s hb x hm)
    (fun q s hinv hnb a s' hnb' =>
      g1_g0_agree_good saltLen outLen keyLen kcLen κ C q s hinv
        (Bool.eq_false_iff.mpr hnb) a s' (Bool.eq_false_iff.mpr hnb'))
    (Z κ z) (midInv_init C) (by simp [midInit])
  exact (h.symm).map Prod.fst

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
