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

open Polynomial Probability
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
  obtain ⟨hndAll, _, _, _⟩ := hg hgood
  have hndAdv : (s.advRO.map Prod.snd).Nodup := (List.nodup_append.mp hndAll).1
  have hndHon : (s.honestROKeys.filterMap s.honestRO).Nodup := (List.nodup_append.mp hndAll).2.1
  have hdisj := (List.nodup_append.mp hndAll).2.2
  have hcontra : ∀ {qA qH : PAKEtoAPAKEHashQuery} {vA : List Bool},
      s.advRO.lookup qA = some vA → s.honestRO qH = some vA → False := fun {qA qH vA} hA hH =>
    absurd rfl (hdisj vA (List.mem_map.mpr ⟨(qA, vA), List.mem_of_lookup_eq_some hA, rfl⟩)
      vA (List.mem_filterMap.mpr ⟨qH, hHmem qH (by simp [hH]), hH⟩))
  dsimp only [MidState.roLookup] at h₁ h₂
  cases ha₁ : s.advRO.lookup q₁ <;> cases ha₂ : s.advRO.lookup q₂ <;>
    simp only [ha₁, ha₂, Option.some_or, Option.none_or, Option.some.injEq] at h₁ h₂
  · exact Cslib.ForMathlib.List.eq_of_filterMap_nodup hndHon
      (hHmem q₁ (by simp [h₁])) (hHmem q₂ (by simp [h₂])) h₁ h₂
  · exact False.elim (hcontra ha₂ (h₂ ▸ h₁))
  · exact False.elim (hcontra ha₁ (h₁ ▸ h₂))
  · subst h₁ h₂
    exact congrArg Prod.fst (List.inj_on_of_nodup_map hndAdv
      (List.mem_of_lookup_eq_some ha₁) (List.mem_of_lookup_eq_some ha₂) rfl)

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

/-- `midEvalAdvRO` preserves `bad = true`. -/
private theorem midEvalAdvRO_bad_monotone (isReal : Bool) (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (s : MidState) (hb : s.bad = true)
    (v : List Bool) (s' : MidState)
    (hm : (v, s') ∈ (midEvalAdvRO isReal outLen κ C hq s).support) : s'.bad = true := by
  dsimp only [midEvalAdvRO] at hm
  repeat' split at hm
  all_goals
    supp_cases hm
    simp [hb]

/-- Party-port `bad`-flag monotonicity for `midStepParty`. -/
private theorem midStepParty_bad_monotone (isReal : Bool) (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (s : MidState) (hb : s.bad = true) (a : Option (APAKEOutput (List Bool))) (s' : MidState)
    (hm : (a, s') ∈ (midStepParty isReal saltLen outLen κ C i x s).support) :
    s'.bad = true := by
  dsimp only [midStepParty] at hm
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hm
  · supp_cases hm
    exact hb
  · cases x <;> dsimp only at hm
    · split at hm
      · supp_cases hm
        exact hb
      · supp_cases hm with ⟨salt, _, ⟨_, _, _, rfl, rfl⟩ | ⟨_, hm⟩⟩
        · rfl
        · split at hm
          all_goals supp_cases hm
          all_goals simp [hb]
    all_goals
      repeat' split at hm
      all_goals
        supp_cases hm
        exact hb

private theorem midStepOuterNet_support (isReal : Bool) (outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ) (s : MidState)
    (P : MidState → Prop) (hP : P s)
    (hSalt : ∀ sid salt a s',
      (a, s') ∈ (midStepOuterNet isReal outLen κ C (.deliverSalt sid salt) s).support → P s')
    (hSvrConf : ∀ sid cl salt dec tagBad, s.clients sid = some cl → cl.salt = some salt →
      P { s with
        clients := Function.update s.clients sid (some { cl with outcome := some dec })
        bad := s.bad || tagBad })
    (hClConf : ∀ sid sv dec tagBad, s.servers sid = some sv →
      P { s with
        servers := Function.update s.servers sid (some { sv with outcome := some dec })
        bad := s.bad || tagBad })
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepOuterNet isReal outLen κ C nq s).support) : P s' := by
  cases nq with
  | deliverSalt sid salt => exact hSalt sid salt a s' hm
  | deliverServerConfirm sid _ =>
    dsimp only [midStepOuterNet] at hm
    repeat' split at hm
    all_goals
      supp_cases hm
      first | exact hP | exact hSvrConf sid _ _ _ _ ‹_› ‹_›
  | deliverClientConfirm sid _ =>
    dsimp only [midStepOuterNet] at hm
    repeat' split at hm
    all_goals
      supp_cases hm
      first | exact hP | exact hClConf sid _ _ _ ‹_›
  | readPwdFile _ | readServerSalt _ | readServerConfirm _ | readClientConfirm _ =>
    dsimp only [midStepOuterNet] at hm
    repeat' split at hm
    all_goals
      supp_cases hm
      exact hP

/-- Outer-network `bad`-flag monotonicity for `midStepOuterNet`. -/
private theorem midStepOuterNet_bad_monotone (isReal : Bool) (outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ)
    (s : MidState) (hb : s.bad = true)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepOuterNet isReal outLen κ C nq s).support) :
    s'.bad = true := by
  refine midStepOuterNet_support isReal outLen κ C nq s (fun st => st.bad = true) hb
    (fun sid salt a s' hm => ?_)
    (fun _ _ _ _ _ _ _ => by simp [hb])
    (fun _ _ _ _ _ => by simp [hb]) a s' hm
  dsimp only [midStepOuterNet] at hm
  repeat' split at hm
  all_goals
    supp_cases hm
    simp [hb]

private theorem midStepSub_newKey_support_of_fixed {α : Type} (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (P : MidState → Prop) (mkRes : PAKEKeyBundle → α × MidState)
    (fixed : Option PAKEKeyBundle) (hmk : ∀ b, P (mkRes b).2)
    (x : α × MidState)
    (hm : x ∈ (match fixed with
      | some b => PMF.pure (mkRes b)
      | none => (sampleKeyBundle keyLen kcLen κ).eval.map mkRes).support) : P x.2 := by
  cases fixed with
  | some b =>
    supp_cases hm
    exact hmk b
  | none =>
    rw [PMF.mem_support_map_iff] at hm
    rcases hm with ⟨b, _, heq⟩
    rw [← heq]
    exact hmk b

private theorem midStepSub_pake_support (isReal : Bool) (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2))
    (sq : RoutedNetQ 2 (pakeToApakeSubIn 0) (pakeToApakeSubBackQ 0))
    (s : MidState) (P : MidState → Prop) (hP : P s)
    (hTestSvr : ∀ sid sv st' bad', s.servers sid = some sv →
      P { s with
        servers := Function.update s.servers sid (some { sv with pakeStatus := st' })
        bad := s.bad || bad' })
    (hTestCl : ∀ sid cl salt rw st' bad', s.clients sid = some cl →
      cl.salt = some salt → cl.rw = some rw →
      P { s with
        clients := Function.update s.clients sid (some { cl with pakeStatus := st' })
        bad := s.bad || bad' })
    (hNewSvr : ∀ sid sv b, s.servers sid = some sv →
      P { s with
        servers := Function.update s.servers sid (some { sv with pakeBundle := some b }) })
    (hNewCl : ∀ sid cl salt rw b, s.clients sid = some cl →
      cl.salt = some salt → cl.rw = some rw →
      P { s with
        clients := Function.update s.clients sid
          (some { cl with salt := some salt, rw := some rw, pakeBundle := some b }) })
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepSub isReal outLen keyLen kcLen κ C 0 sq s).support) : P s' := by
  rcases sq with ⟨_, _⟩ | bq
  · supp_cases hm [midStepSub]
    exact hP
  · cases bq with
    | listSessions | readSession _ _ =>
      supp_cases hm [midStepSub]
      exact hP
    | testPwd sid p _ =>
      dsimp only [midStepSub] at hm
      repeat' split at hm
      all_goals
        supp_cases hm
        first
        | exact hP
        | exact hTestSvr sid _ _ _ ‹_›
        | exact hTestCl sid _ _ _ _ _ ‹_› ‹_› ‹_›
    | newKey sid p _ =>
      dsimp only [midStepSub] at hm
      by_cases hp : p = 0 <;> simp only [hp, ↓reduceIte] at hm
      · cases hgs : s.servers sid <;> simp only [hgs] at hm
        · supp_cases hm
          exact hP
        case some sv =>
        by_cases hsome : sv.pakeBundle.isSome <;>
          simp only [hsome, ↓reduceIte, Bool.false_eq_true] at hm
        · supp_cases hm
          exact hP
        · exact midStepSub_newKey_support_of_fixed keyLen kcLen κ P _ _
            (fun b => hNewSvr sid sv b hgs) (a, s') hm
      · cases hgc : s.clients sid <;> simp only [hgc] at hm
        · supp_cases hm
          exact hP
        case some cl =>
        cases hs : cl.salt with
        | none =>
          simp only [hs] at hm
          supp_cases hm
          exact hP
        | some salt =>
          cases hrw : cl.rw with
          | none =>
            simp only [hs, hrw] at hm
            supp_cases hm
            exact hP
          | some rw₁ =>
            simp only [hs, hrw] at hm
            by_cases hsome : cl.pakeBundle.isSome <;>
              simp only [hsome, ↓reduceIte, Bool.false_eq_true] at hm
            · supp_cases hm
              exact hP
            · exact midStepSub_newKey_support_of_fixed keyLen kcLen κ P _ _
                (fun b => hNewCl sid cl salt rw₁ b hgc hs hrw) (a, s') hm

/-- Subroutine-port `bad`-flag monotonicity for `midStepSub`. -/
private theorem midStepSub_bad_monotone (isReal : Bool) (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (s : MidState) (hb : s.bad = true)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepSub isReal outLen keyLen kcLen κ C j sq s).support) :
    s'.bad = true := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact midStepSub_pake_support isReal outLen keyLen kcLen κ C sq s (fun st => st.bad = true) hb
      (fun _ _ _ _ _ => by simp [hb]) (fun _ _ _ _ _ _ _ _ _ => by simp [hb])
      (fun _ _ _ _ => hb) (fun _ _ _ _ _ _ _ _ => hb) a s' hm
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
  rcases x with ⟨a, s'⟩
  rcases q with ⟨i, x⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
  · exact midStepParty_bad_monotone isReal saltLen outLen κ C i x s hb a s' hm
  · supp_cases hm [midStep]
    exact hb
  · exact midStepOuterNet_bad_monotone isReal outLen κ C nq s hb a s' hm
  · exact midStepSub_bad_monotone isReal outLen keyLen kcLen κ C j sq s hb a s' hm

/-! ### 3. `MidInv` preservation for good transitions of `G₁` (`midStep false`) -/

/-- On good states satisfying `MidInv C`, `midEvalAdvRO false` equals `midEvalAdvRO true`. -/
private theorem midEvalAdvRO_false_eq_true_of_good (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (s : MidState)
    (hinv : MidInv C s) (hgood : s.bad = false) :
    midEvalAdvRO false outLen κ C hq s = midEvalAdvRO true outLen κ C hq s := by
  obtain ⟨_, _, _, _, _, hg⟩ := hinv
  obtain ⟨_, hFileRO, _, _⟩ := hg hgood
  dsimp only [midEvalAdvRO]
  simp only [Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  cases ha : s.advRO.lookup hq with
  | some _ => rfl
  | none =>
    dsimp only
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
            dsimp only at hsalt hpw
            simp [hsalt, hpw]
          rw [hqeq] at hro
          dsimp only [MidState.roLookup] at hro
          simp only [ha, Option.none_or] at hro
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

/-- `midEvalAdvRO false` preserves `MidInv C` on good-to-good transitions. -/
private theorem midEvalAdvRO_preserves_midInv (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (v : List Bool) (s' : MidState)
    (hm : (v, s') ∈ (midEvalAdvRO false outLen κ C hq s).support) (hgood' : s'.bad = false) :
    MidInv C s' := by
  rw [midEvalAdvRO_false_eq_true_of_good outLen κ C hq s hinv hgood] at hm
  have ⟨⟨_, _, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv
  obtain ⟨hndAll, _, _, _⟩ := hg hgood
  simp only [midEvalAdvRO, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
  cases ha : s.advRO.lookup hq with
  | some _ =>
    simp only [ha] at hm
    supp_cases hm
    exact hinv
  | none =>
    simp only [ha] at hm
    have hnmA : hq ∉ s.advRO.map Prod.fst := fun h => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      simpa using List.lookup_eq_none_iff.mp ha e he
    have hndA' : (((hq, v) :: s.advRO).map Prod.fst).Nodup := List.nodup_cons.mpr ⟨hnmA, hndA⟩
    cases hh : s.honestRO hq with
    | some w =>
      simp only [hh] at hm
      supp_cases hm
      refine midInv_of_ro_update hinv hgood ((hq, v) :: s.advRO)
        (Function.update s.honestRO hq none) (s.honestROKeys.filter (· != hq)) s.bad
        (fun q' hq' => ?_) (fun q' hq' => ?_) (fun q' hq' => ?_)
        (hndK.filter _) hndA'
        ((List.perm_middle.symm.trans (List.Perm.append_left _
          (Cslib.ForMathlib.List.perm_cons_filterMap_filter_update_none s.honestROKeys hndK
            s.honestRO hq v (hHmem hq (by simp [hh])) hh))).nodup_iff.mpr hndAll)
        fun q' v' hlk => ?_
      · by_cases hqk : q' = hq
        · simp [hqk]
        · rw [Function.update_of_ne hqk]
          exact hDisj q' (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] using hq')
      · have hne : q' ≠ hq := fun h => by simp [h] at hq'
        exact List.mem_filter.mpr ⟨hHmem q' (by simpa [Function.update_of_ne hne] using hq'),
          bne_iff_ne.mpr hne⟩
      · obtain ⟨hm', hne⟩ := List.mem_filter.mp hq'
        simpa [Function.update_of_ne (bne_iff_ne.mp hne)] using hHsome q' hm'
      · by_cases hqk : q' = hq
        · subst hqk
          simpa [MidState.roLookup, ha, hh] using hlk
        · simpa [MidState.roLookup, List.lookup_cons, beq_eq_false_iff_ne.mpr hqk,
            Function.update_of_ne hqk] using hlk
    | none =>
      simp only [hh] at hm
      supp_cases hm with ⟨w, _, rfl, rfl⟩
      have hw_nm : w ∉ s.allROOutputs := by simpa [hgood] using hgood'
      refine midInv_of_ro_update hinv hgood ((hq, w) :: s.advRO) s.honestRO s.honestROKeys
        (s.bad || decide (w ∈ s.allROOutputs))
        (fun q' hq' => ?_) hHmem hHsome hndK hndA'
        (by simpa [MidState.allROOutputs] using List.nodup_cons.mpr ⟨hw_nm, hndAll⟩)
        fun q' v' hlk => ?_
      · by_cases hqk : q' = hq
        · exact hqk ▸ hh
        · exact hDisj q' (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr hqk] using hq')
      · have hne : q' ≠ hq := fun heq => by simp [heq, MidState.roLookup, ha, hh] at hlk
        simpa [MidState.roLookup, List.lookup_cons, beq_eq_false_iff_ne.mpr hne] using hlk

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
  obtain ⟨hndAll, _, _, _⟩ := hg hgood
  have ha_none : s.advRO.lookup hq = none := by
    cases ha : s.advRO.lookup hq <;> simp [MidState.roLookup, ha] at hnone ⊢
  have hh_none : s.honestRO hq = none := by
    simpa [MidState.roLookup, ha_none] using hnone
  have hhq_nm : hq ∉ s.honestROKeys := fun h => by simpa [hh_none] using hHsome hq h
  have hfm : s.honestROKeys.filterMap (Function.update s.honestRO hq (some rw)) =
      s.honestROKeys.filterMap s.honestRO :=
    List.filterMap_congr rfl fun x hx =>
      Function.update_of_ne (fun (h : x = hq) => hhq_nm (h ▸ hx)) ..
  refine ⟨midInv_of_ro_update hinv hgood s.advRO
      (Function.update s.honestRO hq (some rw)) (hq :: s.honestROKeys) s.bad
      (fun q' hq' => ?_) (fun q' hq' => ?_) (fun q' hq' => ?_)
      (List.nodup_cons.mpr ⟨hhq_nm, hndK⟩) hndA ?_ fun q' v' hlk => ?_,
    by simp [MidState.roLookup, ha_none]⟩
  · have hne : q' ≠ hq := fun h => by simp [h, ha_none] at hq'
    simpa [Function.update_of_ne hne] using hDisj q' hq'
  · by_cases hqk : q' = hq
    · exact hqk ▸ List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hHmem q' (by simpa [Function.update_of_ne hqk] using hq'))
  · rcases List.mem_cons.mp hq' with rfl | htl
    · simp
    · rw [Function.update_of_ne (fun (h : q' = hq) => hhq_nm (h ▸ htl))]
      exact hHsome q' htl
  · simp only [List.filterMap_cons, Function.update_self, hfm]
    exact List.perm_middle.nodup_iff.mpr (List.nodup_cons.mpr ⟨hrw_nm, hndAll⟩)
  · have hne : q' ≠ hq := fun h => by simp [h, hnone] at hlk
    simpa only [MidState.roLookup, Function.update_of_ne hne] using hlk

/-- `storePwdFile` party-port `MidInv C` preservation for `midStepParty false`. -/
private theorem midStepParty_storePwdFile_false_preserves_midInv (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (uid : APAKEUserId) (pw : List Bool)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : Option (APAKEOutput (List Bool))) (s' : MidState)
    (hm : (a, s') ∈ (midStepParty false saltLen outLen κ C i (.storePwdFile uid pw) s).support)
    (hgood' : s'.bad = false) : MidInv C s' := by
  dsimp only [midStepParty] at hm
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hm
  · supp_cases hm
    exact hinv
  · cases hgf : s.files uid with
    | some _ =>
      simp only [hgf] at hm
      supp_cases hm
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
        · have hhitF : decide (salt ∈ s.allROSalts) = false := Bool.eq_false_iff.mpr hhit
          simp only [hhitF] at hm
          have hfinal (s₁ : MidState) (hinv₁ : MidInv C s₁) (hb₁ : s₁.bad = false)
              (hgf₁ : s₁.files uid = none) {rw : List Bool}
              (hro₁ : s₁.roLookup { uid := uid, salt := salt, pw := pw } = some rw) :
              MidInv C { s₁ with
                files := Function.update s₁.files uid (some (pw, { salt := salt, rw := rw }))
                bad := false } := by
            obtain ⟨⟨hS, hC, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv₁
            obtain ⟨hndAll, hFileRO, hSvrFile, hClRO⟩ := hg hb₁
            refine ⟨⟨hS, hC, hDisj⟩, hHmem, hHsome, hndK, hndA, fun _ =>
              ⟨hndAll, fun u pw' sf hf => ?_, fun sid sv hsv => ?_, hClRO⟩⟩
            · by_cases hu : u = uid
              · subst hu
                simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hf
                rcases hf with ⟨rfl, rfl⟩
                exact hro₁
              · simp only [Function.update_of_ne hu] at hf
                exact hFileRO u pw' sf hf
            · obtain ⟨pw', sf', hf, hs', hrw'⟩ := hSvrFile sid sv hsv
              have hne : sv.uid ≠ uid := fun h => by simp [h, hgf₁] at hf
              exact ⟨pw', sf', by simp [Function.update_of_ne hne, hf], hs', hrw'⟩
          cases hlk : s.roLookup { uid := uid, salt := salt, pw := pw } with
          | some rw =>
            simp only [hlk] at hm
            supp_cases hm
            simpa [hgood] using hfinal s hinv hgood hgf hlk
          | none =>
            simp only [hlk] at hm
            supp_cases hm with ⟨rw, _, _, rfl⟩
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
  have ⟨⟨hS, hC, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv
  obtain ⟨hndAll, hFileRO, hSvrFile, hClRO⟩ := hg hgood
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
      | (refine ⟨⟨fun sid' sv' hsv' => ?_, hC, hDisj⟩, hHmem, hHsome, hndK, hndA,
           fun _ => ⟨hndAll, hFileRO, fun sid' sv' hsv' => ?_, hClRO⟩⟩
         · by_cases hsid : sid' = sid
           · exact ‹i = 0› ▸ ‹i ∉ C›
           · simp only [Function.update_of_ne hsid] at hsv'
             exact hS sid' sv' hsv'
         · by_cases hsid : sid' = sid
           · subst hsid
             simp only [Function.update_self, Option.some.injEq] at hsv'
             subst hsv'
             exact ⟨_, _, ‹s.files uid = some _›, rfl, rfl⟩
           · simp only [Function.update_of_ne hsid] at hsv'
             exact hSvrFile sid' sv' hsv')
  | clientSession sid uid pw =>
    dsimp only [midStepParty] at hm
    repeat' split at hm
    all_goals
      supp_cases hm
      first
      | exact hinv
      | (refine ⟨⟨hS, fun sid' cl' hcl' => ?_, hDisj⟩, hHmem, hHsome, hndK, hndA,
           fun _ => ⟨hndAll, hFileRO, hSvrFile, fun sid' cl' sa r hcl' hs' hr' => ?_⟩⟩
         · by_cases hsid : sid' = sid
           · subst hsid
             simp only [Function.update_self, Option.some.injEq] at hcl'
             subst hcl'
             exact ⟨‹i = 1› ▸ ‹i ∉ C›, by simp, fun _ => ⟨rfl, rfl⟩⟩
           · simp only [Function.update_of_ne hsid] at hcl'
             exact hC sid' cl' hcl'
         · by_cases hsid : sid' = sid
           · subst hsid
             simp only [Function.update_self, Option.some.injEq] at hcl'
             subst hcl'
             cases hs'
           · simp only [Function.update_of_ne hsid] at hcl'
             exact hClRO sid' cl' sa r hcl' hs' hr')

/-- `deliverSalt` outer-network `MidInv C` preservation for `midStepOuterNet false`. -/
private theorem midStepOuterNet_deliverSalt_false_preserves_midInv (outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (salt : List Bool)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepOuterNet false outLen κ C (.deliverSalt sid salt) s).support)
    (hgood' : s'.bad = false) : MidInv C s' := by
  dsimp only [midStepOuterNet] at hm
  by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte] at hm
  · supp_cases hm
    exact hinv
  · cases hgc : s.clients sid <;> simp only [hgc] at hm
    · supp_cases hm
      exact hinv
    case some cl =>
    cases hs : cl.salt <;> simp only [hs] at hm
    · have hfinal (s₁ : MidState) (hinv₁ : MidInv C s₁) (hb₁ : s₁.bad = false)
          (hgc₁ : s₁.clients sid = some cl) {rw : List Bool}
          (hro₁ : s₁.roLookup { uid := cl.uid, salt := salt, pw := cl.pw } = some rw)
          (ord : List PAKESessionKey) :
          MidInv C { s₁ with
            clients := Function.update s₁.clients sid
              (some { cl with salt := some salt, rw := some rw })
            pakeOrder := ord
            bad := false } := by
        obtain ⟨⟨hS, hC, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv₁
        obtain ⟨hndAll, hFileRO, hSvrFile, hClRO⟩ := hg hb₁
        refine ⟨⟨hS, fun sid' cl' hcl' => ?_, hDisj⟩, hHmem, hHsome, hndK, hndA,
          fun _ => ⟨hndAll, hFileRO, hSvrFile, fun sid' cl' sa r hcl' hs' hr' => ?_⟩⟩
        · by_cases hsid : sid' = sid
          · subst hsid
            simp only [Function.update_self, Option.some.injEq] at hcl'
            subst hcl'
            exact ⟨h1, by simp, fun h => by cases h⟩
          · simp only [Function.update_of_ne hsid] at hcl'
            exact hC sid' cl' hcl'
        · by_cases hsid : sid' = sid
          · subst hsid
            simp only [Function.update_self, Option.some.injEq] at hcl'
            subst hcl'
            simp only [Option.some.injEq] at hs' hr'
            subst hs' hr'
            exact hro₁
          · simp only [Function.update_of_ne hsid] at hcl'
            exact hClRO sid' cl' sa r hcl' hs' hr'
      cases hlk : s.roLookup { uid := cl.uid, salt := salt, pw := cl.pw } with
      | some rw =>
        simp only [hlk] at hm
        supp_cases hm
        simpa [hgood] using hfinal s hinv hgood hgc hlk _
      | none =>
        simp only [hlk] at hm
        supp_cases hm with ⟨rw, _, _, rfl⟩
        have hrw_nm : rw ∉ s.allROOutputs := by simpa [hgood] using hgood'
        obtain ⟨hinv₁, hro₁⟩ := midInv_addHonestRO hinv hgood _ rw hlk hrw_nm
        simpa [hgood, hrw_nm] using hfinal _ hinv₁ hgood hgc hro₁ _
    · supp_cases hm
      exact hinv

/-- Updating a client record's `pakeStatus`/`pakeBundle`/`outcome` while preserving
`(uid, pw, salt, rw)` preserves `MidInv C`. -/
private theorem midInv_update_client_meta {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false)
    {sid : PAKESessionId} {cl cl' : MidClientRec} {salt : List Bool}
    (hgc : s.clients sid = some cl) (hs : cl.salt = some salt) (b : Bool)
    (huid : cl'.uid = cl.uid := by rfl) (hpw : cl'.pw = cl.pw := by rfl)
    (hsalt : cl'.salt = cl.salt := by rfl) (hrw : cl'.rw = cl.rw := by rfl) :
    MidInv C { s with clients := Function.update s.clients sid (some cl'), bad := b } := by
  obtain ⟨⟨hS, hC, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv
  obtain ⟨hndAll, hFileRO, hSvrFile, hClRO⟩ := hg hgood
  refine ⟨⟨hS, fun sid' c' hc' => ?_, hDisj⟩, hHmem, hHsome, hndK, hndA,
    fun _ => ⟨hndAll, hFileRO, hSvrFile, fun sid' c' sa r hc' hs' hr' => ?_⟩⟩
  · by_cases hsid : sid' = sid
    · subst hsid
      simp only [Function.update_self, Option.some.injEq] at hc'
      subst hc'
      exact ⟨(hC _ cl hgc).1, hsalt ▸ hrw ▸ (hC _ cl hgc).2.1,
        fun h => by cases hs.symm.trans (hsalt ▸ h)⟩
    · simp only [Function.update_of_ne hsid] at hc'
      exact hC sid' c' hc'
  · by_cases hsid : sid' = sid
    · subst hsid
      simp only [Function.update_self, Option.some.injEq] at hc'
      subst hc'
      rw [huid, hpw]
      exact hClRO _ cl sa r hgc (hsalt ▸ hs') (hrw ▸ hr')
    · simp only [Function.update_of_ne hsid] at hc'
      exact hClRO sid' c' sa r hc' hs' hr'

/-- Updating a server record's `pakeStatus`/`pakeBundle`/`outcome` while preserving
`(uid, salt, rw)` preserves `MidInv C`. -/
private theorem midInv_update_server_meta {C : Finset (Fin 2)} {s : MidState}
    (hinv : MidInv C s) (hgood : s.bad = false)
    {sid : PAKESessionId} {sv sv' : MidServerRec}
    (hgs : s.servers sid = some sv) (b : Bool)
    (huid : sv'.uid = sv.uid := by rfl) (hsalt : sv'.salt = sv.salt := by rfl)
    (hrw : sv'.rw = sv.rw := by rfl) :
    MidInv C { s with servers := Function.update s.servers sid (some sv'), bad := b } := by
  obtain ⟨⟨hS, hC, hDisj⟩, hHmem, hHsome, hndK, hndA, hg⟩ := hinv
  obtain ⟨hndAll, hFileRO, hSvrFile, hClRO⟩ := hg hgood
  refine ⟨⟨fun sid' s' hs' => ?_, hC, hDisj⟩, hHmem, hHsome, hndK, hndA,
    fun _ => ⟨hndAll, hFileRO, fun sid' s' hs' => ?_, hClRO⟩⟩
  · by_cases hsid : sid' = sid
    · exact hS sid sv hgs
    · simp only [Function.update_of_ne hsid] at hs'
      exact hS sid' s' hs'
  · by_cases hsid : sid' = sid
    · subst hsid
      simp only [Function.update_self, Option.some.injEq] at hs'
      subst hs'
      rw [huid, hsalt, hrw]
      exact hSvrFile _ sv hgs
    · simp only [Function.update_of_ne hsid] at hs'
      exact hSvrFile sid' s' hs'

/-- Outer-network `MidInv C` preservation for `midStepOuterNet false`. -/
private theorem midStepOuterNet_false_preserves_midInv (outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepOuterNet false outLen κ C nq s).support)
    (hgood' : s'.bad = false) : MidInv C s' :=
  midStepOuterNet_support false outLen κ C nq s (fun st => st.bad = false → MidInv C st)
    (fun _ => hinv)
    (fun sid salt a s' hm h =>
      midStepOuterNet_deliverSalt_false_preserves_midInv outLen κ C sid salt s hinv hgood a s' hm h)
    (fun _ _ _ _ _ hgc hs _ => midInv_update_client_meta hinv hgood hgc hs _)
    (fun _ _ _ _ hgs _ => midInv_update_server_meta hinv hgood hgs _)
    a s' hm hgood'

/-- Subroutine-port `MidInv C` preservation for `midStepSub false`. -/
private theorem midStepSub_false_preserves_midInv (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR) (s' : MidState)
    (hm : (a, s') ∈ (midStepSub false outLen keyLen kcLen κ C j sq s).support)
    (hgood' : s'.bad = false) : MidInv C s' := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact midStepSub_pake_support false outLen keyLen kcLen κ C sq s
      (fun st => st.bad = false → MidInv C st) (fun _ => hinv)
      (fun _ _ _ _ hgs _ => midInv_update_server_meta hinv hgood hgs _)
      (fun _ _ _ _ _ _ hgc hs _ _ => midInv_update_client_meta hinv hgood hgc hs _)
      (fun _ _ _ hgs _ => midInv_update_server_meta hinv hgood hgs _)
      (fun _ _ _ _ _ hgc hs hrw _ =>
        midInv_update_client_meta hinv hgood hgc hs _ (hsalt := hs.symm) (hrw := hrw.symm))
      a s' hm hgood'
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
  · exact midStepOuterNet_false_preserves_midInv outLen κ C nq s hinv hgood a s' hm hgood'
  · exact midStepSub_false_preserves_midInv outLen keyLen kcLen κ C j sq s hinv hgood a s' hm
      hgood'

/-! ### 4. Pointwise good-transition agreement between `G₁` and `G₀` -/

/-- Party-port pointwise agreement between `midStepParty false` and `midStepParty true` on
good-to-good transitions. -/
private theorem midStepParty_agree_good (saltLen outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput)
    (s : MidState) (a : Option (APAKEOutput (List Bool))) (s' : MidState)
    (hgood' : s'.bad = false) :
    midStepParty false saltLen outLen κ C i x s (a, s') =
      midStepParty true saltLen outLen κ C i x s (a, s') := by
  dsimp only [midStepParty]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  cases x with
  | storePwdFile uid pw =>
    dsimp only
    cases hgf : s.files uid with
    | some _ => rfl
    | none =>
      dsimp only
      simp only [PMF.bind_apply]
      refine tsum_congr fun salt => congrArg (_ * ·) ?_
      by_cases hhit : decide (salt ∈ s.allROSalts) = true
      · simp only [hhit, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        · trans 0
          · rw [PMF.apply_eq_zero_iff]
            intro hm
            supp_cases hm
            simp at hgood'
          · symm
            rw [PMF.apply_eq_zero_iff]
            intro hm
            split at hm
            all_goals supp_cases hm
            all_goals simp at hgood'
      · have hhitF : decide (salt ∈ s.allROSalts) = false := Bool.eq_false_iff.mpr hhit
        simp only [hhitF, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  | compromiseFile _ | serverSession _ _ | clientSession _ _ _ | poll _ => rfl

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

/-- Outer-network pointwise agreement between `midStepOuterNet false` and `midStepOuterNet true`
on good-to-good transitions. -/
private theorem midStepOuterNet_agree_good (outLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ)
    (s : MidState) (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (s' : MidState) (hgood' : s'.bad = false) :
    midStepOuterNet false outLen κ C nq s (a, s') =
      midStepOuterNet true outLen κ C nq s (a, s') := by
  cases nq with
  | readPwdFile _ | readServerSalt _ | deliverSalt _ _
  | readServerConfirm _ | readClientConfirm _ => rfl
  | deliverServerConfirm sid tagS =>
    dsimp only [midStepOuterNet]
    by_cases h1 : (1 : Fin 2) ∈ C <;> simp only [h1, ↓reduceIte]
    cases s.clients sid <;> try rfl
    case some cl =>
    dsimp only
    cases cl.salt <;> try rfl
    case some salt =>
    dsimp only
    by_cases hout : cl.outcome.isNone <;> simp only [hout, Bool.false_eq_true, ↓reduceIte]
    cases cl.pakeBundle <;> try rfl
    case some b₁ =>
    dsimp only
    exact pmf_pure_confirm_agree_good
      (a := (.inr (.inl (.ack true)) :
        RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      hgood' (decide (tagS = b₁.kcS)) (s.idealAcceptServerConfirm C sid cl salt b₁ tagS)
      (fun acc tb => { s with
        clients := Function.update s.clients sid (some { cl with
          salt := some salt, pakeBundle := some b₁,
          outcome := some (if acc then .key b₁.key else .abort) })
        bad := s.bad || tb })
      (fun _ => by simp)
  | deliverClientConfirm sid tagC =>
    dsimp only [midStepOuterNet]
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    cases s.servers sid <;> try rfl
    case some sv =>
    dsimp only
    by_cases hout : sv.outcome.isNone <;> simp only [hout, Bool.false_eq_true, ↓reduceIte]
    cases sv.pakeBundle <;> try rfl
    case some b₀ =>
    dsimp only
    exact pmf_pure_confirm_agree_good
      (a := (.inr (.inl (.ack true)) :
        RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      hgood' (decide (tagC = b₀.kcC)) (s.idealAcceptClientConfirm C sid sv b₀ tagC)
      (fun acc tb => { s with
        servers := Function.update s.servers sid (some { sv with
          pakeBundle := some b₀,
          outcome := some (if acc then .key b₀.key else .abort) })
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
  have ⟨_, _, _, _, hndA, hg⟩ := hinv
  obtain ⟨hndAll, _, _, _⟩ := hg hgood
  have hndAdvSnd : (s.advRO.map Prod.snd).Nodup := (List.nodup_append.mp hndAll).1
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
        have hlk := (List.lookup_eq_some_iff_mem hndA).mpr (mem_of_findHashPreimage_eq_some hfp)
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
  have ⟨_, _, _, _, _, hg⟩ := hinv
  obtain ⟨_, hFileRO, hSvrFile, _⟩ := hg hgood
  dsimp only [midStepSub]
  simp only [↓reduceIte]
  cases hgs : s.servers sid with
  | none => rfl
  | some sv =>
    dsimp only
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
          have hadv : rwGuess = sv.rw →
              (s.advRO.lookup { uid := sv.uid, salt := sv.salt, pw := pw₀ }).isSome := fun hrg => by
            cases ha : s.advRO.lookup { uid := sv.uid, salt := sv.salt, pw := pw₀ } with
            | none => exact absurd (by simp [hreg, ha, hrg]) hbh
            | some _ => rfl
          simpa only [hreg, Option.some.injEq, eq_comm] using
            testPwd_advRO_idealOk_eq_realOk hinv hgood hro₀ hadv
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases hfp : findHashPreimage sv.uid sv.salt rwGuess s.advRO <;>
          (simp only [hfp] at heq_ok ⊢
           simp only [heq_ok])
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
  have ⟨_, _, _, _, _, hg⟩ := hinv
  obtain ⟨_, hFileRO, _, hClRO⟩ := hg hgood
  have hro₁ : s.roLookup { uid := cl.uid, salt := salt, pw := cl.pw } = some rw₁ :=
    hClRO sid cl salt rw₁ hgc hs hrw
  have hfallback (hexpF : rwGuess = rw₁ → (if (0 : Fin 2) ∈ C then
      match s.files cl.uid with
      | some (pwReg, sf) => decide (sf.salt = salt ∧ pwReg = cl.pw)
      | none => false
    else false) = false) :
      (match findHashPreimage cl.uid salt rwGuess s.advRO with
        | some pwGuess => decide (pwGuess = cl.pw)
        | none => false) = decide (rwGuess = rw₁) := by
    refine testPwd_advRO_idealOk_eq_realOk hinv hgood hro₁ fun hrg => ?_
    have hexp := hexpF hrg
    subst rwGuess
    cases ha : s.advRO.lookup { uid := cl.uid, salt := salt, pw := cl.pw } with
    | none =>
      rw [ha, Option.isNone_none, hexp] at hnbh
      simp at hnbh
    | some _ => rfl
  by_cases h0 : (0 : Fin 2) ∈ C
  · cases hgf : s.files cl.uid with
    | none =>
      simp only [h0, ↓reduceIte, Bool.false_eq_true]
      exact hfallback fun _ => by simp [h0, hgf]
    | some x =>
      rcases x with ⟨pwReg, sf⟩
      simp only [h0, ↓reduceIte]
      by_cases hu : (sf.salt == salt && sf.rw == rwGuess) = true
      · simp only [hu, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hu
        have hroF : s.roLookup { uid := cl.uid, salt := salt, pw := pwReg } = some rwGuess := by
          rw [← hu.1, ← hu.2]
          exact hFileRO cl.uid pwReg sf hgf
        by_cases hpw : pwReg = cl.pw
        · subst hpw
          simp [MidState.regPw, hgf, Option.some.inj (hroF.symm.trans hro₁)]
        · have hne : rwGuess ≠ rw₁ := fun heq => hpw <|
            congrArg PAKEtoAPAKEHashQuery.pw (roLookup_inj_of_midInv hinv hgood hroF (heq ▸ hro₁))
          simp [MidState.regPw, hgf, hpw, hne]
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        refine hfallback fun hrg => ?_
        subst hrg
        simp only [h0, hgf, ↓reduceIte, decide_eq_false_iff_not, not_and]
        intro hsf_salt hpw
        subst hpw
        have hroF : s.roLookup { uid := cl.uid, salt := salt, pw := cl.pw } = some sf.rw := by
          simpa only [hsf_salt] using hFileRO cl.uid cl.pw sf hgf
        exact hu (by simp [hsf_salt, Option.some.inj (hroF.symm.trans hro₁)])
  · simp only [h0, ↓reduceIte, Bool.false_eq_true]
    exact hfallback fun _ => by simp [h0]

/-- Client-side (`p = 1`) `fpake.testPwd` pointwise agreement between `G₁` and `G₀` on good
transitions. -/
private theorem midStepSub_testPwd_client_agree_good (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (sid : PAKESessionId) (rwGuess : List Bool)
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (s' : MidState) (hgood' : s'.bad = false) :
    midStepSub false outLen keyLen kcLen κ C 0 (.inr (.testPwd sid 1 rwGuess)) s (a, s') =
      midStepSub true outLen keyLen kcLen κ C 0 (.inr (.testPwd sid 1 rwGuess)) s (a, s') := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  dsimp only [midStepSub]
  simp only [h10, ↓reduceIte]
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
          by_cases hbh : decide ((s.advRO.lookup
              { uid := cl.uid, salt := salt, pw := cl.pw }).isNone ∧
              (if (0 : Fin 2) ∈ C then
                match s.files cl.uid with
                | some (pwReg, sf) => decide (sf.salt = salt ∧ pwReg = cl.pw)
                | none => false
              else false) = false ∧ rwGuess = rw₁) = true
          · have hbt := (congrArg (s.bad || ·) hbh).trans (Bool.or_true s.bad)
            rw [pmf_pure_bad_apply_eq_zero hgood' hbt, pmf_pure_bad_apply_eq_zero hgood' hbt]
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
  have ⟨⟨_, hC, _⟩, _, _, _, _, hg⟩ := hinv
  obtain ⟨_, hFileRO, hSvrFile, hClRO⟩ := hg hgood
  obtain ⟨pw₀, sf, hgf, hsalt, hrw₀⟩ := hSvrFile sid sv hgs
  have hreg : s.regPw sv.uid = some pw₀ := by simp [MidState.regPw, hgf]
  have hro₀ : s.roLookup { uid := sv.uid, salt := sv.salt, pw := pw₀ } = some sv.rw := by
    rw [hsalt, hrw₀]
    exact hFileRO sv.uid pw₀ sf hgf
  constructor
  · rintro ⟨huid, hs, hpw⟩
    rw [hreg, Option.some.injEq] at hpw
    rcases Option.isSome_iff_exists.mp ((hC sid cl hgc).2.1.mp (by simp [hs])) with ⟨rw₁, hrw₁⟩
    have hro₁ := hClRO sid cl sv.salt rw₁ hgc hs hrw₁
    rw [huid, ← hpw] at hro₁
    rw [hrw₁, Option.some.inj (hro₁.symm.trans hro₀)]
  · intro hrw₁
    rcases Option.isSome_iff_exists.mp ((hC sid cl hgc).2.1.mpr (by simp [hrw₁])) with ⟨salt, hs⟩
    have hqeq := roLookup_inj_of_midInv hinv hgood (hClRO sid cl salt sv.rw hgc hs hrw₁) hro₀
    have hsq : salt = sv.salt := congrArg PAKEtoAPAKEHashQuery.salt hqeq
    have hpq : cl.pw = pw₀ := congrArg PAKEtoAPAKEHashQuery.pw hqeq
    exact ⟨congrArg PAKEtoAPAKEHashQuery.uid hqeq, by rw [hs, hsq], by rw [hreg, ← hpq]⟩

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
    cases hgs : s.servers sid with
    | none => rfl
    | some sv =>
      dsimp only
      by_cases hsome : sv.pakeBundle.isSome
      · simp only [hsome, ↓reduceIte]
      · simp only [hsome, Bool.false_eq_true, ↓reduceIte]
        cases hgc : s.clients sid with
        | none => rfl
        | some cl =>
          have hmp : decide (cl.pakeStatus = .fresh ∧ cl.uid = sv.uid ∧
              cl.salt = some sv.salt ∧ s.regPw sv.uid = some cl.pw) =
              decide (cl.pakeStatus = .fresh ∧ cl.rw = some sv.rw) :=
            decide_eq_decide.mpr
              (and_congr_right fun _ => midInv_server_client_rw_eq_iff hinv hgood hgs hgc)
          simp only [hmp]
  · simp only [hp, ↓reduceIte]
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
          by_cases hsome : cl.pakeBundle.isSome
          · simp only [hsome, ↓reduceIte]
          · simp only [hsome, Bool.false_eq_true, ↓reduceIte]
            cases hgs : s.servers sid with
            | none => rfl
            | some sv =>
              have hiff := midInv_server_client_rw_eq_iff hinv hgood hgs hgc
              simp only [hs, hrw, Option.some.injEq] at hiff
              have hmp : decide (sv.pakeStatus = .fresh ∧ sv.uid = cl.uid ∧
                  sv.salt = salt ∧ s.regPw sv.uid = some cl.pw) =
                  decide (sv.pakeStatus = .fresh ∧ sv.rw = rw₁) :=
                decide_eq_decide.mpr (and_congr_right fun _ => by
                  rw [eq_comm (a := sv.uid), eq_comm (a := sv.salt), eq_comm (a := sv.rw), hiff])
              simp only [hmp]

/-- Subroutine-port pointwise agreement between `midStepSub false` and `midStepSub true` on good
transitions. -/
private theorem midStepSub_agree_good (outLen keyLen kcLen : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (j : Fin 2)
    (sq : RoutedNetQ 2 (pakeToApakeSubIn j) (pakeToApakeSubBackQ j))
    (s : MidState) (hinv : MidInv C s) (hgood : s.bad = false)
    (a : RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)
    (s' : MidState) (hgood' : s'.bad = false) :
    midStepSub false outLen keyLen kcLen κ C j sq s (a, s') =
      midStepSub true outLen keyLen kcLen κ C j sq s (a, s') := by
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rcases sq with ⟨_, _⟩ | bq
    · rfl
    · cases bq with
      | listSessions | readSession _ _ => rfl
      | testPwd sid p rwGuess =>
        rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
        · exact midStepSub_testPwd_server_agree_good outLen keyLen kcLen κ C sid rwGuess s
            hinv hgood a s' hgood'
        · exact midStepSub_testPwd_client_agree_good outLen keyLen kcLen κ C sid rwGuess s
            hinv hgood a s' hgood'
      | newKey sid p chosen? =>
        rw [midStepSub_newKey_agree_good outLen keyLen kcLen κ C sid p chosen? s hinv hgood]
  · rcases sq with ⟨i, hq⟩ | hq
    · dsimp only [midStepSub]
      by_cases hi : i ∈ C
      · simp only [hi, ↓reduceIte,
          midEvalAdvRO_false_eq_true_of_good outLen κ C hq s hinv hgood]
      · simp only [hi, ↓reduceIte]
    · dsimp only [midStepSub]
      rw [midEvalAdvRO_false_eq_true_of_good outLen κ C hq s hinv hgood]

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
  · exact midStepOuterNet_agree_good outLen κ C nq s a s' hgood'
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
