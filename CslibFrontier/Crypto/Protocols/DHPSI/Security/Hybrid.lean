/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.DHPSI.Security.Hybrid.Oracle
import CslibFrontier.Crypto.Protocols.DHPSI.Security.Oracle
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Statistical
import CslibFrontier.Foundations.Control.Monad.MapM
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Chronological DDH hybrid equivalence and security theorem for `DH-PSI`

Proves that the DDH reduction `dhpsiSpecToDDH` from
`CslibFrontier.Crypto.Protocols.DHPSI.Security.Hybrid.Oracle` telescopes across the chronological
query-rank hybrids `dhpsiHybridGame`, characterizes the top (`Q n`) and bottom (`0`) hybrid
endpoints, and deduces negligible distinguishing advantage under `DDH`.

## Main results

* `Cslib.Crypto.Protocols.DHPSI.dhpsiHybridGame_top_eq`: top-endpoint (`L`) characterization.
* `Cslib.Crypto.Protocols.DHPSI.dhpsiHybridGame_bot_eq`: bottom-endpoint (`0`) characterization.
* `Cslib.Crypto.Protocols.DHPSI.negligible_advantage_dhpsiHybrid_of_DDH`: negligible advantage
  between the top and bottom chronological hybrids under `DDH`.
-/

public section

namespace Cslib.Crypto.Protocols.DHPSI

open Cslib.Probability Cslib.RandomOracle Turing.MultiTapeTM OracleComp
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Exact and unified hybrid games and equivalence to DDH triples -/

private noncomputable def dhpsiEntryRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u : F.Carrier d) (atWord : DHPSIROEntry → List Bool)
    (st : List DHPSIROEntry) (y : List Bool) : PMF (List Bool) :=
  if (dhpsiFindEntry st y).isSome then
    let e := dhpsiEntryD st y
    if e.isBefore then PMF.pure (F.encode d ((e.scalar : ZMod (F.order d)) • u))
    else if e.isAt then PMF.pure (atWord e)
    else dhpsiUniformElem F d
  else dhpsiUniformElem F d

private noncomputable abbrev dhpsiExactRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u w : F.Carrier d) : List DHPSIROEntry → List Bool → PMF (List Bool) :=
  dhpsiEntryRandWord F d u (fun _ => F.encode d w)

private noncomputable abbrev dhpsiUnifiedRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (isReal : Bool) (a cRand : ZMod (F.order d)) :
    List DHPSIROEntry → List Bool → PMF (List Bool) :=
  dhpsiEntryRandWord F d (a • F.generator d) fun e =>
    F.encode d ((if isReal then a * (e.scalar : ZMod (F.order d)) else cRand) • F.generator d)

private noncomputable def dhpsiSpecChronGame (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V)
    (oracle : Unit × List Bool → StateT (List DHPSIROEntry) PMF (List Bool))
    (randWord : List DHPSIROEntry → List Bool → PMF (List Bool)) (uWord : List Bool)
    (n : ℕ) (d : F.Desc) : Game := do
  let ((choice, _), st₁) ← ProbOracleComp.runWith oracle (dhpsiSpecStage1 F spec n d) []
  let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
  if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false
  else
    dhpsiSpecStage23 F spec oracle randWord
      (dhpsiBuildKeepEntries F d uWord localExp (spec.keepQueries choice) st₁)
      n d choice localExp st₁

private noncomputable abbrev dhpsiSpecIdxTripleGame (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) (idx : ℕ) : Game :=
  dhpsiSpecChronGame F spec (dhpsiExactOracle F d (F.encode d v) idx)
    (dhpsiExactRandWord F d u w) (F.encode d u) n d

private noncomputable def dhpsiSpecIdxExact (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let c ← if isReal then PMF.pure (a * b) else PMF.uniformOfFintype (ZMod (F.order d))
  dhpsiSpecIdxTripleGame F spec n d (a • F.generator d) (b • F.generator d)
    (c • F.generator d) idx

private noncomputable def dhpsiSpecUnifiedGame (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) : Game := do
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let cRand ← PMF.uniformOfFintype (ZMod (F.order d))
  dhpsiSpecChronGame F spec (dhpsiUnifiedOracle F d idx)
    (dhpsiUnifiedRandWord F d isReal a cRand) (F.encode d (a • F.generator d)) n d

private theorem dhpsiBuildKeepEntries_map_maskAt (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (uWord : List Bool) (localExp : ℕ) (xs : List (List Bool))
    (st : List DHPSIROEntry) (hkeep : dhpsiHasAtInKeep xs st = false) :
    dhpsiBuildKeepEntries F d uWord localExp xs (st.map dhpsiMaskAt) =
      dhpsiBuildKeepEntries F d uWord localExp xs st := by
  refine List.map_congr_left fun q hq => ?_
  have hnot : (dhpsiEntryD st q).isAt = false := Bool.eq_false_iff.mpr fun htrue => by
    have hany : dhpsiHasAtInKeep xs st = true := List.any_eq_true.mpr ⟨q, hq, htrue⟩
    rw [hany] at hkeep
    cases hkeep
  rw [find?_map_dhpsiMaskAt]
  cases h : dhpsiFindEntry st q with
  | none => rfl
  | some e =>
    simp only [dhpsiEntryD, h, Option.getD_some] at hnot
    simp [dhpsiMaskAt, hnot]

private theorem dhpsiUnifiedRandWord_eq_exactRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (isReal : Bool) (a cRand : ZMod (F.order d)) {idx : ℕ}
    {st : List DHPSIROEntry} (hinv : dhpsiEntryIdxInv idx st) {b : ZMod (F.order d)}
    {st' : List DHPSIROEntry} (hrel : (b, st') ∈ (dhpsiRelate F d st).support) (y : List Bool) :
    dhpsiUnifiedRandWord F d isReal a cRand st y =
      dhpsiExactRandWord F d (a • F.generator d)
        ((if isReal then a * b else cRand) • F.generator d) st' y := by
  dsimp only [dhpsiRelate] at hrel
  rcases hfat : st.find? (·.isAt) with _ | eAt <;> rw [hfat] at hrel
  · supp_cases hrel with ⟨_, _, rfl⟩
    dsimp only [dhpsiUnifiedRandWord, dhpsiExactRandWord, dhpsiEntryRandWord, dhpsiEntryD]
    rcases hfy : dhpsiFindEntry st y with _ | eY
    · simp
    · have haY : eY.isAt = false := Bool.eq_false_iff.mpr
        (by simpa using List.find?_eq_none.mp hfat eY (List.mem_of_find?_eq_some hfy))
      cases hb : eY.isBefore <;> simp [hb, haY]
  · supp_cases hrel with ⟨rfl, rfl⟩
    have haAt : eAt.isAt = true := by simpa using List.find?_some hfat
    dsimp only [dhpsiUnifiedRandWord, dhpsiExactRandWord, dhpsiEntryRandWord, dhpsiEntryD]
    rw [find?_map_dhpsiMaskAt]
    rcases hfy : dhpsiFindEntry st y with _ | eY
    · simp
    · have heY := List.mem_of_find?_eq_some hfy
      cases hb : eY.isBefore
      · cases ha : eY.isAt
        · simp [hb, ha, dhpsiMaskAt]
        · have heq := dhpsiEntryIdxInv_isAt_unique hinv heY (List.mem_of_find?_eq_some hfat) ha haAt
          subst heq
          cases isReal <;> simp [hb, ha, dhpsiMaskAt]
      · have haY := dhpsiEntryIdxInv_isBefore_not_isAt hinv heY hb
        simp [hb, dhpsiMaskAt, haY]

private theorem dhpsiSpecStage3_unified_eq_relate (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (d : F.Desc) (idx : ℕ)
    (gIn : DHPSIGuessInput F.Desc V) {st₂ : List DHPSIROEntry} (hi₂ : dhpsiEntryIdxInv idx st₂) :
    (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (spec.env.guess gIn) st₂).map Prod.fst =
      (dhpsiRelate F d st₂).bind fun st' =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
          (spec.env.guess gIn) st'.2).map Prod.fst := by
  have h1 := congrArg (PMF.map Prod.fst)
    (runWith_dhpsiUnifiedOracle_to_exact_from F d idx (spec.env.guess gIn) st₂ hi₂)
  simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, PMF.bind_const] using h1

private theorem dhpsiSpecStage2_unified_eq_relate (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) (isReal : Bool)
    (a cRand : ZMod (F.order d)) (choice : DHPSIChoice) (localExp : ℕ)
    (st₁ : List DHPSIROEntry) (hi₁ : dhpsiEntryIdxInv idx st₁) :
    let keep := dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
      (spec.keepQueries choice) st₁
    dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
        (dhpsiUnifiedRandWord F d isReal a cRand) keep n d choice localExp st₁ =
      (dhpsiRelate F d st₁).bind fun st₁' =>
        dhpsiSpecStage23 F spec (dhpsiExactOracle F d (F.encode d (st₁'.1 • F.generator d)) idx)
          (dhpsiExactRandWord F d (a • F.generator d)
            ((if isReal then a * st₁'.1 else cRand) • F.generator d))
          keep n d choice localExp st₁'.2 := by
  intro keep
  let gOf (rw : List (List Bool)) := spec.buildGuessInput ⟨n, d, choice, localExp, keep, rw⟩
  let K (st' : ZMod (F.order d) × List DHPSIROEntry) : Game :=
    ((spec.randQueries choice).mapM (dhpsiExactRandWord F d (a • F.generator d)
      ((if isReal then a * st'.1 else cRand) • F.generator d) st'.2)).bind fun rw =>
        (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
          (spec.env.guess (gOf rw)) st'.2).map Prod.fst
  trans ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun res =>
        (dhpsiRelate F d res.2).bind K)
  · refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm => ?_
    have hi₂ := runWith_dhpsiUnifiedOracle_entryIdxInv F d idx _ st₁ hi₁ hm
    trans (((spec.randQueries choice).mapM (dhpsiUnifiedRandWord F d isReal a cRand st₂)).bind
        fun rw => (dhpsiRelate F d st₂).bind fun st' =>
          (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d (st'.1 • F.generator d)) idx)
            (spec.env.guess (gOf rw)) st'.2).map Prod.fst)
    · exact congrArg (PMF.bind _) (funext fun rw =>
        dhpsiSpecStage3_unified_eq_relate F spec d idx (gOf rw) hi₂)
    · rw [PMF.bind_comm]
      exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨b, st'⟩ hrel =>
        congrArg (PMF.bind · _) (List.mapM_congr_left fun y _ =>
          dhpsiUnifiedRandWord_eq_exactRandWord F d isReal a cRand hi₂ hrel y)
  · have hsim := congrArg (PMF.bind · fun z => K z.2)
      (runWith_dhpsiUnifiedOracle_to_exact_from F d idx
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁ hi₁)
    simpa only [dhpsiSpecStage23, Bind.bind, pmf_norm, Function.comp_def] using hsim

private theorem dhpsiSpecUnifiedGame_eq_dhpsiSpecIdxExact (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (isReal : Bool) (idx n : ℕ) (d : F.Desc) :
    dhpsiSpecUnifiedGame F spec isReal idx n d = dhpsiSpecIdxExact F spec isReal idx n d := by
  have hinner : ∀ a cRand : ZMod (F.order d),
      dhpsiSpecChronGame F spec (dhpsiUnifiedOracle F d idx)
        (dhpsiUnifiedRandWord F d isReal a cRand) (F.encode d (a • F.generator d)) n d =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
        dhpsiSpecIdxTripleGame F spec n d (a • F.generator d) (b • F.generator d)
          ((if isReal then a * b else cRand) • F.generator d) idx := fun a cRand => by
    let F_ex (b : ZMod (F.order d)) (res : (DHPSIChoice × List (List Bool × List Bool)) ×
        List DHPSIROEntry) : Game :=
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
        if dhpsiHasAtInKeep (spec.keepQueries res.1.1) res.2 then PMF.pure false
        else dhpsiSpecStage23 F spec (dhpsiExactOracle F d (F.encode d (b • F.generator d)) idx)
          (dhpsiExactRandWord F d (a • F.generator d)
            ((if isReal then a * b else cRand) • F.generator d))
          (dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
            (spec.keepQueries res.1.1) res.2) n d res.1.1 localExp res.2
    trans ((ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
        (dhpsiSpecStage1 F spec n d) []).bind fun res =>
          (dhpsiRelate F d res.2).bind fun st₁' => F_ex st₁'.1 (res.1, st₁'.2))
    · refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨choice, _⟩, st₁⟩ hm => ?_
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind _) (funext fun localExp => ?_)
      have hrel_keep : ∀ st₁' ∈ (dhpsiRelate F d st₁).support,
          dhpsiHasAtInKeep (spec.keepQueries choice) st₁'.2 =
            dhpsiHasAtInKeep (spec.keepQueries choice) st₁ ∧
          (dhpsiHasAtInKeep (spec.keepQueries choice) st₁ = false →
            dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
              (spec.keepQueries choice) st₁'.2 =
            dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
              (spec.keepQueries choice) st₁) := by
        intro st₁' hrel
        dsimp only [dhpsiRelate] at hrel
        rcases hfat : st₁.find? (·.isAt) with _ | _ <;> rw [hfat] at hrel
        · supp_cases hrel with ⟨_, rfl⟩
          exact ⟨rfl, fun _ => rfl⟩
        · supp_cases hrel
          exact ⟨by simp, fun hkf =>
            dhpsiBuildKeepEntries_map_maskAt F d _ localExp _ st₁ hkf⟩
      by_cases hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁
      · simp only [hkeep, ↓reduceIte]
        exact ((Probability.PMF.bind_congr_on_support _ _ _ fun st₁' hr => by
          simp [(hrel_keep st₁' hr).1, hkeep]).trans (PMF.bind_const _ _)).symm
      · have hkf := Bool.eq_false_iff.mpr hkeep
        simp only [hkf, Bool.false_eq_true, ↓reduceIte]
        exact (dhpsiSpecStage2_unified_eq_relate F spec idx n d isReal a cRand choice localExp st₁
          (runWith_dhpsiUnifiedOracle_entryIdxInv F d idx _ [] (dhpsiEntryIdxInv_nil idx) hm)).trans
          (Probability.PMF.bind_congr_on_support _ _ _ fun st₁' hr => by
            obtain ⟨h1, h2⟩ := hrel_keep st₁' hr
            simp [h1, hkf, h2 hkf])
    · have hsim := congrArg (PMF.bind · fun z => F_ex z.2.1 (z.1, z.2.2))
        (runWith_dhpsiUnifiedOracle_to_exact_from F d idx (dhpsiSpecStage1 F spec n d) []
          (dhpsiEntryIdxInv_nil idx))
      simpa only [dhpsiRelate, List.find?_nil, dhpsiSpecChronGame, Bind.bind,
        pmf_norm, Function.comp_def] using hsim
  dsimp only [dhpsiSpecUnifiedGame, dhpsiSpecIdxExact, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  simp_rw [hinner a]
  cases isReal
  · simp only [Bool.false_eq_true, ↓reduceIte]
    pmf_swap
  · simp only [↓reduceIte, PMF.bind_const, PMF.pure_bind]

/-! ### Hybrid telescoping between `dhpsiSpecUnifiedGame` and `dhpsiHybridGame` -/

private theorem bind_mapM_single_special {α β γ : Type} (μ : PMF α) (sp : β → Bool)
    (f : α → β → PMF γ) (g : β → PMF γ) (h : α → γ)
    (hnormal : ∀ x, sp x = false → ∀ c, f c x = g x)
    (hspecial : ∀ x, sp x = true → (∀ c, f c x = PMF.pure (h c)) ∧ g x = μ.map h)
    (ys : List β) (hc : ys.countP sp ≤ 1) :
    μ.bind (fun c => ys.mapM (f c)) = ys.mapM g := by
  induction ys with
  | nil => simp [PMF.bind_const]
  | cons y ys ih =>
    simp only [List.mapM_cons, Bind.bind, Pure.pure, List.countP_cons] at hc ⊢
    cases hy : sp y
    · simp only [hy] at hc
      simp only [hnormal y hy]
      rw [PMF.bind_comm]
      refine congrArg (PMF.bind (g y)) (funext fun b => ?_)
      change (μ.bind fun c => (ys.mapM (f c)).map (b :: ·)) = (ys.mapM g).map (b :: ·)
      rw [← PMF.map_bind, ih hc]
    · simp only [hy, ↓reduceIte] at hc
      have hrest : ∀ c, ys.mapM (f c) = ys.mapM g := fun c => List.mapM_congr_left fun x hx =>
        hnormal x (Bool.eq_false_iff.mpr fun hxt => by
          have := List.countP_pos_iff.mpr ⟨x, hx, hxt⟩; omega) c
      obtain ⟨hfc, hgy⟩ := hspecial y hy
      simp only [hfc, hrest, PMF.pure_bind, hgy, pmf_norm, Function.comp_def]

private theorem countP_le_one_of_nodup_unique {α : Type} (p : α → Bool) {xs : List α}
    (hn : xs.Nodup) (hu : ∀ x ∈ xs, ∀ y ∈ xs, p x = true → p y = true → x = y) :
    xs.countP p ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons, List.countP_cons] at hn ⊢
    cases hx : p x
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih hn.2 fun a ha b hb =>
        hu a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    · have h0 : xs.countP p = 0 := List.countP_eq_zero.mpr fun y hy hyp =>
        hn.1 (hu x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hx hyp ▸ hy)
      simp [h0]

private theorem mem_map_query_of_erase_pairs {qs : List (List Bool)}
    {ps : List (List Bool × List Bool)} {st : List DHPSIROEntry}
    (hfst : ps.map Prod.fst = qs)
    (hpairs : ∀ p ∈ ps, (((), p.1), p.2) ∈ dhpsiEraseEntries st) :
    ∀ q ∈ qs, q ∈ st.map DHPSIROEntry.query := fun q hq => by
  rcases List.mem_map.mp (hfst ▸ hq) with ⟨p, hp, rfl⟩
  have hmem := hpairs p hp
  simp only [dhpsiEraseEntries, List.mem_map, Prod.mk.injEq] at hmem
  rcases hmem with ⟨e, he, ⟨-, hqp⟩, _⟩
  exact hqp ▸ List.mem_map.mpr ⟨e, he, rfl⟩

private theorem dhpsiStage1_unified_support_spec (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc)
    {choice : DHPSIChoice} {hKeep : List (List Bool × List Bool)} {st₁ : List DHPSIROEntry}
    (hm : ((choice, hKeep), st₁) ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiSpecStage1 F spec n d) []).support) :
    dhpsiEntryIdxInv idx st₁ ∧ dhpsiFullScalarInv F d st₁ ∧
      (∀ q ∈ spec.keepQueries choice, q ∈ st₁.map DHPSIROEntry.query) ∧
      hKeep = (spec.keepQueries choice).map fun q =>
        (q, ((dhpsiEraseEntries st₁).lookup ((), q)).getD []) := by
  obtain ⟨hi₁, hs₁, -⟩ := runWith_dhpsiUnifiedOracle_inv F d idx _ []
    (dhpsiEntryIdxInv_nil idx) (fun _ h => by cases h) hm
  have hro : ((choice, hKeep), dhpsiEraseEntries st₁) ∈
      (ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []).support := by
    have hmap := runWith_dhpsiUnifiedOracle_to_ro F d idx (dhpsiSpecStage1 F spec n d) []
    rw [show dhpsiEraseEntries [] = [] from rfl] at hmap
    rw [← hmap]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨_, hm, rfl⟩
  simp only [dhpsiSpecStage1, runWith_norm] at hro
  supp_cases hro with ⟨p₀, hm₀, p₁, hm₁, ⟨rfl, rfl⟩, heq⟩
  have hro₀ := (dhpsiROInv_runWith F d (spec.env.choose n d) (dhpsiROInv_nil F d) hm₀).1
  obtain ⟨hro₁, _, hfst, hpairs⟩ := dhpsiQueryHashes_support_spec F d (spec.keepQueries p₀.1)
    hro₀ hm₁
  rw [spec.hkeep_canon] at hfst
  refine ⟨hi₁, hs₁, mem_map_query_of_erase_pairs hfst fun p hp => heq ▸ hpairs p hp, ?_⟩
  rw [dhpsiQueryHashes_pairs_eq F d (spec.keepQueries p₀.1) hro₁
    (by rw [spec.hkeep_canon]; exact hfst) hpairs, spec.hkeep_canon, ← heq]
  refine List.map_congr_left fun q hq => ?_
  rcases List.mem_map.mp (hfst ▸ hq) with ⟨p, hp, rfl⟩
  have hlookup : (dhpsiEraseEntries st₁).lookup ((), p.1) = some p.2 :=
    heq ▸ (List.lookup_eq_some_iff_mem hro₁.1).mpr (hpairs p hp)
  have henc := dhpsiCacheFunc_encode F d hro₁ (hpairs p hp)
  rw [← heq] at henc
  simp [hlookup, henc]

private theorem dhpsiStage2_unified_support_spec (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx : ℕ) (d : F.Desc)
    (choice : DHPSIChoice) {st₁ st₂ : List DHPSIROEntry} {ps : List (List Bool × List Bool)}
    (hi₁ : dhpsiEntryIdxInv idx st₁) (hs₁ : dhpsiFullScalarInv F d st₁)
    (hm : (ps, st₂) ∈ (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support) :
    dhpsiEntryIdxInv idx st₂ ∧ dhpsiFullScalarInv F d st₂ ∧
      (∀ e ∈ st₁, e ∈ st₂) ∧ (∀ y ∈ spec.randQueries choice, y ∈ st₂.map DHPSIROEntry.query) := by
  obtain ⟨hi₂, hs₂, hsub⟩ := runWith_dhpsiUnifiedOracle_inv F d idx _ st₁ hi₁ hs₁ hm
  have hro : (ps, dhpsiEraseEntries st₂) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice))
        (dhpsiEraseEntries st₁)).support := by
    rw [← runWith_dhpsiUnifiedOracle_to_ro F d idx _ st₁]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(ps, st₂), hm, rfl⟩
  have hro₁ : dhpsiROInv F d (dhpsiEraseEntries st₁) := ⟨by
    simpa [dhpsiEraseEntries, List.map_map, Function.comp_def] using
      hi₁.1.map (f := fun q : List Bool => ((), q)) (fun _ _ h => by cases h; rfl),
    fun p hp => by
      rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
      exact ⟨(e.scalar : ZMod (F.order d)), hs₁ e he⟩⟩
  obtain ⟨_, _, hfst, hpairs⟩ := dhpsiQueryHashes_support_spec F d (spec.randQueries choice)
    hro₁ hro
  rw [spec.hrand_canon] at hfst
  exact ⟨hi₂, hs₂, hsub, mem_map_query_of_erase_pairs hfst hpairs⟩

private theorem dhpsiBuildKeepEntries_eq_hybridKeep (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d)) (localExp : ℕ) (xs : List (List Bool))
    {st : List DHPSIROEntry} (hs : dhpsiFullScalarInv F d st)
    (hmem : ∀ q ∈ xs, q ∈ st.map DHPSIROEntry.query)
    {hKeep : List (List Bool × List Bool)}
    (hk : hKeep = xs.map fun q => (q, ((dhpsiEraseEntries st).lookup ((), q)).getD [])) :
    dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp xs st =
      dhpsiHybridKeepEntries F d a localExp hKeep := by
  rw [dhpsiHybridKeepEntries, hk, List.map_map]
  refine List.map_congr_left fun q hq => ?_
  obtain ⟨i, hi, hfind, _⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem q hq)
  have he := hs st[i] (List.getElem_mem hi)
  have h1 : dhpsiBlindWord F d st[i].scalar (F.encode d (a • F.generator d)) =
      dhpsiBlindWord F d a.val st[i].elemWord := by
    rw [he, dhpsiBlindWord_encode, dhpsiBlindWord_encode, smul_smul, smul_smul,
      ZMod.natCast_zmod_val, mul_comm]
  have h2 : dhpsiBlindWord F d (localExp * st[i].scalar) (F.encode d (a • F.generator d)) =
      dhpsiBlindWord F d (localExp * a.val) st[i].elemWord := by
    rw [he, dhpsiBlindWord_encode, dhpsiBlindWord_encode, smul_smul, smul_smul]
    push_cast
    rw [ZMod.natCast_zmod_val, mul_right_comm]
  simp [hfind, h1, h2]

private theorem dhpsiUnifiedRandWord_eq_hybrid_of_not_isAt (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (isReal : Bool) (a cRand : ZMod (F.order d)) {idx : ℕ} {st : List DHPSIROEntry}
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {y : List Bool} (hy : y ∈ st.map DHPSIROEntry.query) (ha : (dhpsiEntryD st y).isAt = false) :
    dhpsiUnifiedRandWord F d isReal a cRand st y =
      dhpsiHybridRandWord F d a (dhpsiEraseEntries st) idx y := by
  obtain ⟨i, hi_lt, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem hy
  have hrank := hq_eq ▸ dhpsiQueryRank_eraseEntries_getElem hi hi_lt
  have he := hs st[i] (List.getElem_mem hi_lt)
  have hai : st[i].isAt = false := by simpa [dhpsiEntryD, hfind] using ha
  dsimp only [dhpsiUnifiedRandWord, dhpsiEntryRandWord, dhpsiEntryD, dhpsiHybridRandWord]
  simp only [hfind, lookup_dhpsiEraseEntries, Option.map_some, hrank, Option.getD_some,
    Option.isSome_some, ↓reduceIte]
  by_cases hlt : st.length - 1 - i < idx
  · simp [(hi.2 i hi_lt).2, hlt, he, dhpsiBlindWord_encode, smul_smul, mul_comm]
  · simp [(hi.2 i hi_lt).2, hlt, hai]

private theorem dhpsiUnifiedRandWord_true_eq_hybridRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a cRand : ZMod (F.order d)) {idx : ℕ} {st : List DHPSIROEntry}
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {y : List Bool} (hy : y ∈ st.map DHPSIROEntry.query) :
    dhpsiUnifiedRandWord F d true a cRand st y =
      dhpsiHybridRandWord F d a (dhpsiEraseEntries st) (idx + 1) y := by
  obtain ⟨i, hi_lt, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem hy
  have hrank := hq_eq ▸ dhpsiQueryRank_eraseEntries_getElem hi hi_lt
  have he := hs st[i] (List.getElem_mem hi_lt)
  cases hat : (dhpsiEntryD st y).isAt
  · have hne : st.length - 1 - i ≠ idx := by
      have hai : st[i].isAt = false := by simpa [dhpsiEntryD, hfind] using hat
      simpa [(hi.2 i hi_lt).1] using hai
    rw [dhpsiUnifiedRandWord_eq_hybrid_of_not_isAt F d true a cRand hi hs hy hat]
    simp [dhpsiHybridRandWord, hrank, show (st.length - 1 - i < idx) ↔
      (st.length - 1 - i < idx + 1) by omega]
  · have hai : st[i].isAt = true := by simpa [dhpsiEntryD, hfind] using hat
    have heq : st.length - 1 - i = idx := of_decide_eq_true ((hi.2 i hi_lt).1.symm.trans hai)
    simp [dhpsiUnifiedRandWord, dhpsiEntryRandWord, dhpsiEntryD, dhpsiHybridRandWord, hfind,
      lookup_dhpsiEraseEntries, hrank, (hi.2 i hi_lt).2, hai, heq, he, dhpsiBlindWord_encode,
      mul_smul]

private theorem dhpsiUnifiedRandWord_false_eq_hybridRandWord (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (a : ZMod (F.order d)) {idx : ℕ} {st : List DHPSIROEntry}
    (hi : dhpsiEntryIdxInv idx st) (hs : dhpsiFullScalarInv F d st)
    {ys : List (List Bool)} (hnodup : ys.Nodup) (hmem : ∀ y ∈ ys, y ∈ st.map DHPSIROEntry.query) :
    (PMF.uniformOfFintype (ZMod (F.order d))).bind (fun cRand =>
        ys.mapM (dhpsiUnifiedRandWord F d false a cRand st)) =
      ys.mapM (dhpsiHybridRandWord F d a (dhpsiEraseEntries st) idx) := by
  let sp : List Bool → Bool := fun y => (dhpsiEntryD st y).isAt
  have hcount : ys.countP sp ≤ 1 :=
    countP_le_one_of_nodup_unique sp hnodup fun y₁ hy₁ y₂ hy₂ hs₁ hs₂ => by
      obtain ⟨i₁, hi₁, hf₁, hq₁⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem y₁ hy₁)
      obtain ⟨i₂, hi₂, hf₂, hq₂⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem y₂ hy₂)
      simp only [sp, dhpsiEntryD, hf₁, hf₂, Option.getD_some] at hs₁ hs₂
      rw [← hq₁, ← hq₂, dhpsiEntryIdxInv_isAt_unique hi (List.getElem_mem hi₁)
        (List.getElem_mem hi₂) hs₁ hs₂]
  let target y := if y ∈ st.map DHPSIROEntry.query then
    dhpsiHybridRandWord F d a (dhpsiEraseEntries st) idx y else dhpsiUniformElem F d
  refine (bind_mapM_single_special (PMF.uniformOfFintype (ZMod (F.order d))) sp
      (fun cRand y => dhpsiUnifiedRandWord F d false a cRand st y) target
      (fun s => F.encode d (s • F.generator d)) (fun y hy_sp _ => ?_) (fun y hy_sp => ?_)
      ys hcount).trans (List.mapM_congr_left fun y hy => by dsimp only [target]; simp [hmem y hy])
  · by_cases hy : y ∈ st.map DHPSIROEntry.query
    · simp only [target, hy, ↓reduceIte]
      exact dhpsiUnifiedRandWord_eq_hybrid_of_not_isAt F d false a _ hi hs hy hy_sp
    · have hfn : dhpsiFindEntry st y = none := List.find?_eq_none.mpr fun e he hq =>
        hy (List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hq⟩)
      simp only [dhpsiUnifiedRandWord, dhpsiEntryRandWord, target, hfn, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, hy]
  · have hy : y ∈ st.map DHPSIROEntry.query := by_contra fun hy_n => by
      have hf : dhpsiFindEntry st y = none := List.find?_eq_none.mpr fun e he hq =>
        hy_n (List.mem_map.mpr ⟨e, he, beq_iff_eq.mp hq⟩)
      simp [sp, dhpsiEntryD, hf] at hy_sp
    obtain ⟨i, hi_lt, hfind, hq_eq⟩ := dhpsiEntryIdxInv_find?_query_getElem hy
    have hrank := hq_eq ▸ dhpsiQueryRank_eraseEntries_getElem hi hi_lt
    have ha : st[i].isAt = true := by simpa [sp, dhpsiEntryD, hfind] using hy_sp
    have hb' : st[i].isBefore = false := Bool.eq_false_iff.mpr fun h => by
      have := dhpsiEntryIdxInv_isBefore_not_isAt hi (List.getElem_mem hi_lt) h
      rw [ha] at this
      cases this
    have heq_idx : st.length - 1 - i = idx := of_decide_eq_true ((hi.2 i hi_lt).1.symm.trans ha)
    exact ⟨fun _ => by simp [dhpsiUnifiedRandWord, dhpsiEntryRandWord, dhpsiEntryD, hfind, hb', ha],
      by dsimp only [target]; simp [hy, dhpsiHybridRandWord, hrank, heq_idx]⟩

private theorem dhpsiHybridRandWord_idx_eq_succ_of_hasAtInKeep (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (d : F.Desc) (a : ZMod (F.order d))
    {idx : ℕ} (choice : DHPSIChoice) {st₁ st₂ : List DHPSIROEntry}
    (hi₂ : dhpsiEntryIdxInv idx st₂) (hsub : ∀ e ∈ st₁, e ∈ st₂)
    (hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁ = true)
    (hmem_keep : ∀ q ∈ spec.keepQueries choice, q ∈ st₁.map DHPSIROEntry.query)
    (hmem_rand : ∀ y ∈ spec.randQueries choice, y ∈ st₂.map DHPSIROEntry.query)
    {y : List Bool} (hy : y ∈ spec.randQueries choice) :
    dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) (idx + 1) y =
      dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) idx y := by
  unfold dhpsiHasAtInKeep at hkeep
  rcases List.any_eq_true.mp hkeep with ⟨q, hq_mem, hq_at⟩
  obtain ⟨i₀, hi₀, hf₀, hq₀⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem_keep q hq_mem)
  have heq₀ : (st₁[i₀]).isAt = true := by simpa [dhpsiEntryD, hf₀] using hq_at
  obtain ⟨i₁, hi₁, h_eq₁⟩ := List.mem_iff_getElem.mp (hsub st₁[i₀] (List.getElem_mem hi₀))
  have hpos₀ : st₂.length - 1 - i₁ = idx :=
    of_decide_eq_true ((hi₂.2 i₁ hi₁).1.symm.trans (h_eq₁ ▸ heq₀))
  obtain ⟨j, hj, _, hqj⟩ := dhpsiEntryIdxInv_find?_query_getElem (hmem_rand y hy)
  have hrank := hqj ▸ dhpsiQueryRank_eraseEntries_getElem hi₂ hj
  have hneq_ji : j ≠ i₁ := fun h => by
    subst h
    exact spec.hdisjoint choice q hq_mem (by
      rw [← hq₀, ← h_eq₁, hqj]
      exact hy)
  have hneq_rank : dhpsiQueryRank (dhpsiEraseEntries st₂) y ≠ idx := by
    rw [hrank]
    omega
  dsimp only [dhpsiHybridRandWord]
  simp [show (dhpsiQueryRank (dhpsiEraseEntries st₂) y < idx + 1) ↔
    (dhpsiQueryRank (dhpsiEraseEntries st₂) y < idx) by omega]

private theorem dhpsiHybridGame_eq_unified (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (limit idx n : ℕ) (d : F.Desc) :
    dhpsiHybridGame F spec limit n d = (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let ((choice, hKeep), st₁) ←
        ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []
      let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
      dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
        (fun st₂ => dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) limit)
        (dhpsiHybridKeepEntries F d a localExp hKeep) n d choice localExp st₁) := by
  dsimp only [dhpsiHybridGame, dhpsiSpecStage23, Bind.bind, Pure.pure]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  have h1 := runWith_dhpsiUnifiedOracle_to_ro F d idx (dhpsiSpecStage1 F spec n d) []
  rw [show dhpsiEraseEntries [] = [] from rfl] at h1
  rw [← h1, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨choice, hKeep⟩, st₁⟩ =>
    congrArg (PMF.bind _) (funext fun localExp => ?_))
  rw [← runWith_dhpsiUnifiedOracle_to_ro F d idx _ st₁, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨_, st₂⟩ =>
    congrArg (PMF.bind _) (funext fun randWords => ?_))
  rw [← runWith_dhpsiUnifiedOracle_to_ro F d idx _ st₂]
  simp [pmf_norm, Function.comp_def]

private theorem sub_apply_true_toReal_bind {α : Type} (p : PMF α) (f₁ f₂ : α → Game) :
    ((p.bind f₁) true).toReal - ((p.bind f₂) true).toReal =
      ∑' x, (p x).toReal * ((f₁ x true).toReal - (f₂ x true).toReal) := by
  have hsum : ∀ f : α → Game, Summable fun x => (p x).toReal * (f x true).toReal := fun f =>
    Summable.of_nonneg_of_le (fun _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (fun x => mul_le_of_le_one_right ENNReal.toReal_nonneg (by
        simpa only [ENNReal.toReal_one] using
          ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)))
      (Probability.PMF.summable_toReal p)
  rw [Probability.PMF.bind_apply_toReal_tsum, Probability.PMF.bind_apply_toReal_tsum,
    ← (hsum f₁).tsum_sub (hsum f₂)]
  exact tsum_congr fun _ => by ring

private theorem sub_apply_true_toReal_bind_congr {α : Type} (p : PMF α) (f₁ f₂ g₁ g₂ : α → Game)
    (h : ∀ x ∈ p.support,
      (f₁ x true).toReal - (f₂ x true).toReal = (g₁ x true).toReal - (g₂ x true).toReal) :
    ((p.bind f₁) true).toReal - ((p.bind f₂) true).toReal =
      ((p.bind g₁) true).toReal - ((p.bind g₂) true).toReal := by
  rw [sub_apply_true_toReal_bind, sub_apply_true_toReal_bind]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · simp [show p x = 0 by simpa [PMF.mem_support_iff] using hx]

private theorem dhpsiSpecUnifiedGame_diff_eq_hybrid (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (idx n : ℕ) (d : F.Desc) :
    ((dhpsiSpecUnifiedGame F spec true idx n d true).toReal -
        (dhpsiSpecUnifiedGame F spec false idx n d true).toReal) =
      ((dhpsiHybridGame F spec (idx + 1) n d true).toReal -
        (dhpsiHybridGame F spec idx n d true).toReal) := by
  have hcRand : ∀ isReal, dhpsiSpecUnifiedGame F spec isReal idx n d =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (ProbOracleComp.runWith (dhpsiUnifiedOracle F d idx) (dhpsiSpecStage1 F spec n d) []).bind
          fun ((choice, _), st₁) => (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
            (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cRand =>
              if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false
              else dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
                (dhpsiUnifiedRandWord F d isReal a cRand)
                (dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
                  (spec.keepQueries choice) st₁) n d choice localExp st₁ := fun isReal => by
    dsimp only [dhpsiSpecUnifiedGame, dhpsiSpecChronGame, Bind.bind, Pure.pure]
    pmf_swap
  rw [hcRand true, hcRand false, dhpsiHybridGame_eq_unified F spec (idx + 1) idx n d,
    dhpsiHybridGame_eq_unified F spec idx idx n d]
  dsimp only [Bind.bind, Pure.pure]
  refine sub_apply_true_toReal_bind_congr _ _ _ _ _ fun a _ =>
    sub_apply_true_toReal_bind_congr _ _ _ _ _ fun ⟨⟨choice, hKeep⟩, st₁⟩ hm₁ =>
      sub_apply_true_toReal_bind_congr _ _ _ _ _ fun localExp _ => ?_
  obtain ⟨hi₁, hs₁, hmem_k, hkeep_eq⟩ := dhpsiStage1_unified_support_spec F spec idx n d hm₁
  let stgH (lim : ℕ) := dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
    (fun st₂ => dhpsiHybridRandWord F d a (dhpsiEraseEntries st₂) lim)
    (dhpsiHybridKeepEntries F d a localExp hKeep) n d choice localExp st₁
  by_cases hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁
  · simp only [hkeep, ↓reduceIte, PMF.bind_const, sub_self]
    have heq : stgH (idx + 1) = stgH idx :=
      Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm₂ => by
        obtain ⟨hi₂, _, hsub, hmem_r⟩ :=
          dhpsiStage2_unified_support_spec F spec idx d choice hi₁ hs₁ hm₂
        exact congrArg (PMF.bind · _) (List.mapM_congr_left fun y hy =>
          dhpsiHybridRandWord_idx_eq_succ_of_hasAtInKeep F spec d a choice hi₂ hsub hkeep
            hmem_k hmem_r hy)
    change (0 : ℝ) = (stgH (idx + 1) true).toReal - (stgH idx true).toReal
    rw [heq, sub_self]
  · simp only [hkeep, Bool.false_eq_true, ↓reduceIte]
    have hkt := dhpsiBuildKeepEntries_eq_hybridKeep F d a localExp (spec.keepQueries choice)
      hs₁ hmem_k hkeep_eq
    have hSide : ∀ b : Bool, ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun cRand =>
        dhpsiSpecStage23 F spec (dhpsiUnifiedOracle F d idx)
          (dhpsiUnifiedRandWord F d b a cRand)
          (dhpsiBuildKeepEntries F d (F.encode d (a • F.generator d)) localExp
            (spec.keepQueries choice) st₁) n d choice localExp st₁) =
        stgH (if b then idx + 1 else idx) := fun b => by
      rw [hkt]
      dsimp only [stgH, dhpsiSpecStage23, Bind.bind]
      rw [PMF.bind_comm]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨_, st₂⟩ hm₂ => ?_
      obtain ⟨hi₂, hs₂, _, hmem_r⟩ :=
        dhpsiStage2_unified_support_spec F spec idx d choice hi₁ hs₁ hm₂
      cases b
      · rw [← PMF.bind_bind]
        exact congrArg (PMF.bind · _) (dhpsiUnifiedRandWord_false_eq_hybridRandWord F d a hi₂ hs₂
          (spec.hrand_nodup choice) hmem_r)
      · exact (congrArg (PMF.bind _) (funext fun cRand => congrArg (PMF.bind · _)
          (List.mapM_congr_left fun y hy =>
            dhpsiUnifiedRandWord_true_eq_hybridRandWord F d a cRand hi₂ hs₂
              (hmem_r y hy)))).trans (PMF.bind_const _ _)
    rw [hSide true, hSide false]
    rfl

private theorem advantage_setup_hybrid_le (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (setup : ℕ → PMF F.Desc) (M n : ℕ) [NeZero M] :
    Game.advantage ((setup n).bind (dhpsiHybridGame F spec M n))
        ((setup n).bind (dhpsiHybridGame F spec 0 n)) =
      (M : ℝ≥0) * Game.advantage
        ((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
          dhpsiSpecIdxExact F spec true i.val n d)
        ((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
          dhpsiSpecIdxExact F spec false i.val n d) := by
  have htel : ∀ d, ((dhpsiHybridGame F spec M n d true).toReal -
      (dhpsiHybridGame F spec 0 n d true).toReal) =
      (M : ℝ) * ((((PMF.uniformOfFintype (Fin M)).bind fun i =>
        dhpsiSpecIdxExact F spec true i.val n d) true).toReal -
        (((PMF.uniformOfFintype (Fin M)).bind fun i =>
          dhpsiSpecIdxExact F spec false i.val n d) true).toReal) := fun d => by
    have hred := Game.succProbability_hybrid_reduction
      (fun k => dhpsiHybridGame F spec k n d)
      (fun k => dhpsiSpecIdxExact F spec false k n d)
      (fun k => dhpsiSpecIdxExact F spec true k n d) M M le_rfl 1 fun i _ => by
        simp only [Game.coe_succProbability, one_mul,
          ← dhpsiSpecUnifiedGame_eq_dhpsiSpecIdxExact]
        linarith [dhpsiSpecUnifiedGame_diff_eq_hybrid F spec i n d]
    simp only [Fin.is_lt, ↓reduceIte, mul_one, Game.coe_succProbability] at hred
    linarith
  apply NNReal.eq
  rw [Game.coe_advantage, NNReal.coe_mul, Game.coe_advantage, NNReal.coe_natCast,
    ← abs_of_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M), ← abs_mul]
  congr 1
  change (((setup n).bind (dhpsiHybridGame F spec M n) true).toReal -
      ((setup n).bind (dhpsiHybridGame F spec 0 n) true).toReal) =
    (M : ℝ) * ((((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
        dhpsiSpecIdxExact F spec true i.val n d) true).toReal -
      (((setup n).bind fun d => (PMF.uniformOfFintype (Fin M)).bind fun i =>
        dhpsiSpecIdxExact F spec false i.val n d) true).toReal)
  rw [sub_apply_true_toReal_bind, sub_apply_true_toReal_bind, ← tsum_mul_left]
  exact tsum_congr fun d => by rw [← mul_assoc, mul_comm (M : ℝ), mul_assoc, htel d]

/-! ### Top and bottom endpoint characterizations -/

/-- When `L` bounds the Stage-2 cache length on every supported run, `dhpsiHybridGame` at threshold
`L` blinds every `randQueries` element using its cached random-oracle image. -/
theorem dhpsiHybridGame_top_eq (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (L n : ℕ) (d : F.Desc)
    (hL : DHPSIStage2CacheBounded F spec n d L) :
    dhpsiHybridGame F spec L n d = (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let ((choice, hKeep), st₁) ←
        ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []
      let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
      let (_, st₂) ← ProbOracleComp.runWith (dhpsiROOracle F d)
        (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁
      let randWords := (spec.randQueries choice).map fun y =>
        dhpsiBlindWord F d a.val ((st₂.lookup ((), y)).getD [])
      let keepEntries := dhpsiHybridKeepEntries F d a localExp hKeep
      let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
      PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.guess gIn) st₂)) := by
  dsimp only [dhpsiHybridGame, dhpsiSpecStage23, Bind.bind, Pure.pure]
  peel_binds a st1 localExp st2
  rcases st1 with ⟨⟨choice, hKeep⟩, st₁⟩
  rcases st2 with ⟨ps, st₂⟩
  have hro₀ := (dhpsiROInv_runWith F d (dhpsiSpecStage1 F spec n d) (dhpsiROInv_nil F d) st1_mem).1
  obtain ⟨_, _, hfst, hpairs⟩ := dhpsiQueryHashes_support_spec F d (spec.randQueries choice)
    hro₀ st2_mem
  rw [spec.hrand_canon] at hfst
  have hlen := hL choice hKeep st₁ st1_mem ps st₂ st2_mem
  have hmap : (spec.randQueries choice).mapM (dhpsiHybridRandWord F d a st₂ L) =
      PMF.pure ((spec.randQueries choice).map fun y =>
        dhpsiBlindWord F d a.val ((st₂.lookup ((), y)).getD [])) := by
    refine (List.mapM_congr_left fun y hy => ?_).trans List.mapM_pure
    rcases List.mem_map.mp (hfst ▸ hy) with ⟨p, hp, rfl⟩
    have hlt : dhpsiQueryRank st₂ p.1 < L := by
      unfold dhpsiQueryRank
      exact (List.findIdx_lt_length.mpr ⟨(((), p.1), p.2), List.mem_reverse.mpr (hpairs p hp),
        by simp⟩).trans_le (by simpa using hlen)
    simp [dhpsiHybridRandWord, hlt]
  rw [hmap, PMF.pure_bind]

private theorem list_mapM_const_eq_iid {α β : Type} (xs : List α) (μ : PMF β) :
    xs.mapM (fun _ => μ) = (PMF.iid μ xs.length).map List.ofFn := by
  induction xs with
  | nil => simp [PMF.iid, Pure.pure]
  | cons x xs ih =>
    simp only [List.mapM_cons, List.length_cons, PMF.iid, Bind.bind, Pure.pure, ih,
      PMF.bind_map, PMF.map_bind]
    refine congrArg (PMF.bind μ) (funext fun b => ?_)
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    congr 1
    funext f
    simp [Function.comp_def, List.ofFn_succ]

/-- At threshold `0`, `dhpsiHybridGame` discards the Stage-2 `randQueries` calls and samples
`|randQueries|` independent uniform encoded group elements. -/
theorem dhpsiHybridGame_bot_eq (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) :
    dhpsiHybridGame F spec 0 n d = (do
      let a ← PMF.uniformOfFintype (ZMod (F.order d))
      let ((choice, hKeep), st₁) ←
        ProbOracleComp.runWith (dhpsiROOracle F d) (dhpsiSpecStage1 F spec n d) []
      let localExp ← ProbComp.eval (F.sampleNonzeroExp n d)
      let randWords ← (PMF.iid ((PMF.uniformOfFintype (ZMod (F.order d))).map
        fun s => F.encode d (s • F.generator d)) (spec.randQueries choice).length).map
          List.ofFn
      let keepEntries := dhpsiHybridKeepEntries F d a localExp hKeep
      let gIn := spec.buildGuessInput ⟨n, d, choice, localExp, keepEntries, randWords⟩
      PMF.map Prod.fst (ProbOracleComp.runWith (dhpsiROOracle F d) (spec.env.guess gIn) st₁)) := by
  dsimp only [dhpsiHybridGame, dhpsiSpecStage23, Bind.bind, Pure.pure]
  peel_binds a st1 localExp
  rcases st1 with ⟨⟨choice, hKeep⟩, st₁⟩
  have hmap : ∀ st₂, (spec.randQueries choice).mapM (dhpsiHybridRandWord F d a st₂ 0) =
      (PMF.iid (dhpsiUniformElem F d) (spec.randQueries choice).length).map List.ofFn :=
    fun st₂ => by
    rw [show dhpsiHybridRandWord F d a st₂ 0 = fun _ => dhpsiUniformElem F d from funext fun _ => by
      simp [dhpsiHybridRandWord], list_mapM_const_eq_iid]
  simp_rw [hmap]
  rw [PMF.bind_comm]
  exact congrArg (PMF.bind _) (funext fun _ => Cslib.RandomOracle.runWith_memoize_discard_prog _
    (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) _ st₁)

/-! ### Statistical closeness of `dhpsiSpecToDDH` and polynomial resource bounds -/

private def DHPSIGuessQueryBounded (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d) (idx : ℕ)
    (choice : DHPSIChoice) (localExp : ℕ) (st₁ : List DHPSIROEntry) (q_g : ℕ) : Prop :=
  ∀ st₂ ∈ (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).support,
    ∀ randWords ∈ ((spec.randQueries choice).mapM
      (dhpsiExactRandWord F d u w st₂.2)).support,
    (spec.env.guess (spec.buildGuessInput ⟨n, d, choice, localExp,
      dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries choice) st₁,
      randWords⟩)).IsQueryBounded q_g

private theorem advantage_bind_sampleModIndex_fin_le (n M : ℕ) [NeZero M] (k : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModIndex (n + (encNat M).length) M)).bind k)
      ((PMF.uniformOfFintype (Fin M)).bind fun i => k i.val) ≤ 1 / 2 ^ n := by
  rw [ProbComp.sampleModIndex_eq_sampleModNat _ (NeZero.pos M)]
  have hcast : ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).map
      (Nat.cast : ℕ → ZMod M)).bind (fun x : ZMod M => k x.val) =
      (ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).bind k := by
    rw [ProbComp.eval_sampleModNat, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun _ => by simp [Function.comp_def, ZMod.val_natCast])
  let e : ZMod M ≃ Fin M :=
    { toFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      invFun := fun x => x.val
      left_inv := ZMod.natCast_zmod_val
      right_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt) }
  have hu : (PMF.uniformOfFintype (ZMod M)).bind (fun x : ZMod M => k x.val) =
      (PMF.uniformOfFintype (Fin M)).bind fun i => k i.val := by
    change (PMF.uniformOfFintype (ZMod M)).bind ((fun i : Fin M => k i.val) ∘ e) = _
    rw [← PMF.bind_map, Probability.PMF.uniformOfFintype_map_equiv e]
  have hord_le : (M : ℝ) ≤ 2 ^ (encNat M).length := by
    exact_mod_cast (by
      simpa only [encNat_apply, ← Nat.size_eq_bits_len] using (Nat.lt_size_self M).le)
  have hdist : dist ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat M).length) M)).map
      (Nat.cast : ℕ → ZMod M)) (PMF.uniformOfFintype (ZMod M)) ≤ 1 / 2 ^ n :=
    (ProbComp.dist_map_natCast_eval_sampleModNat_le _ _).trans <|
      (show (M : ℝ) / 2 ^ (n + (encNat M).length) = ((M : ℝ) / 2 ^ (encNat M).length) / 2 ^ n by
        rw [pow_add]
        ring) ▸ div_le_div_of_nonneg_right
        ((div_le_one (by positivity)).mpr hord_le) (by positivity)
  rw [← NNReal.coe_le_coe, Game.advantage_eq_nnDist, coe_nnDist, ← hcast, ← hu]
  exact (PMF.dist_bind_le _ _ _).trans (hdist.trans_eq (by simp))

private theorem advantage_bind_dhpsiExactRandWord_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry)
    (y : List Bool) (k : List Bool → Game) :
    Game.advantage
      ((ProbComp.eval (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st y)).bind k)
      ((dhpsiExactRandWord F d u w st y).bind k) ≤ 1 / 2 ^ n := by
  dsimp only [dhpsiBuildRandWord, dhpsiExactRandWord, dhpsiEntryRandWord]
  have hrand : Game.advantage
      ((ProbComp.eval ((fun r => dhpsiBlindWord F d r (F.encode d (F.generator d))) <$>
        F.sampleExp n d)).bind k) ((dhpsiUniformElem F d).bind k) ≤ 1 / 2 ^ n := by
    simpa only [ProbComp.eval_map, PMF.bind_map, Function.comp_def, dhpsiBlindWord_encode,
      ZMod.natCast_mod] using F.advantage_bind_sampleExp_le n d fun t =>
      k (F.encode d (t • F.generator d))
  split_ifs
  · simp [ProbComp.eval_pure, PMF.pure_bind, dhpsiBlindWord_encode]
  · simp [ProbComp.eval_pure, PMF.pure_bind]
  · exact hrand
  · exact hrand

private theorem advantage_bind_dhpsiExactRandWords_le (F : DecodablePrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry)
    (ys : List (List Bool)) (k : List (List Bool) → Game) :
    Game.advantage
      ((ProbComp.eval (ys.mapM (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) st))).bind k)
      ((ys.mapM (dhpsiExactRandWord F d u w st)).bind k) ≤ (ys.length : ℝ≥0) / 2 ^ n := by
  induction ys generalizing k with
  | nil => simp [PMF.pure_bind]
  | cons y ys ih =>
    simp only [List.mapM_cons, List.length_cons]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    simp only [Bind.bind, Pure.pure, PMF.bind_bind, PMF.pure_bind]
    let mid : Game := (ProbComp.eval (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w)
      st y)).bind fun a => (ys.mapM (dhpsiExactRandWord F d u w st)).bind fun as => k (a :: as)
    have hA : Game.advantage _ mid ≤ (ys.length : ℝ≥0) / 2 ^ n :=
      Game.advantage_bind_le_nnreal _ _ _ fun a => ih fun as => k (a :: as)
    have hB : Game.advantage mid _ ≤ 1 / 2 ^ n :=
      advantage_bind_dhpsiExactRandWord_le F n d u w st y fun a =>
        (ys.mapM (dhpsiExactRandWord F d u w st)).bind fun as => k (a :: as)
    exact ((Game.advantage_triangle _ mid _).trans (add_le_add hA hB)).trans_eq
      (by rw [← add_div, Nat.cast_add_one])

private theorem runWith_dhpsiExactOracle_pptInv (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) {α : Type} (p : FunctionOracleComp Unit α)
    (st : List DHPSIROEntry) (hi : dhpsiPPTOracleInv F caller st = true)
    {r : α} {st' : List DHPSIROEntry}
    (hm : (r, st') ∈ (ProbOracleComp.runWith
      (dhpsiExactOracle F caller.groupParameters caller.vWord caller.idx) p st).support) :
    dhpsiPPTOracleInv F caller st' = true :=
  ProbOracleComp.runWith_invariant
    (dhpsiExactOracle F caller.groupParameters caller.vWord caller.idx)
    (fun s => dhpsiPPTOracleInv F caller s = true)
    (fun req s hs _ _ hres => by
      rw [dhpsiPPTOracleInv_iff] at hs ⊢
      simp only [dhpsiExactOracle] at hres
      by_cases hf : (dhpsiFindEntry s req.2).isSome
      · simp only [hf, ↓reduceIte] at hres
        supp_cases hres
        exact hs
      · by_cases hat : s.length = caller.idx
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_true] at hres
          supp_cases hres
          exact fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ Nat.le_max_left _ _) (hs e)
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, hat, decide_false] at hres
          supp_cases hres with ⟨_, rfl, rfl⟩
          exact fun e he => (List.mem_cons.mp he).elim
            (fun h => h ▸ (length_encode_le_dhpsiHashLen F _ _).trans (le_max_right _ _)) (hs e))
    p st hi r st' hm

private theorem mem_support_runWith_dhpsiSpecStage1 {F : DecodablePrimeOrderGroupFamily}
    {V : Type} {spec : DHPSIHybridSpec F V} {State : Type}
    (o : Unit × List Bool → StateT State PMF (List Bool)) {n : ℕ} {d : F.Desc}
    (s : State) {choice : DHPSIChoice} {hKeep : List (List Bool × List Bool)} {s₁ : State}
    (hm : ((choice, hKeep), s₁) ∈
      (ProbOracleComp.runWith o (dhpsiSpecStage1 F spec n d) s).support) :
    ∃ s₀, (choice, s₀) ∈ (ProbOracleComp.runWith o (spec.env.choose n d) s).support := by
  simp only [dhpsiSpecStage1, runWith_norm] at hm
  supp_cases hm with ⟨⟨ch, s₀⟩, hm₀, _, _, ⟨rfl, -⟩, -⟩
  exact ⟨s₀, hm₀⟩

private def DHPSIStage1Bounds (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (q1 q_c q_g : ℕ) : Prop :=
  (dhpsiSpecStage1 F spec n d).IsQueryBounded q1 ∧
  (∀ {State : Type} (o : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State)
      (ch : DHPSIChoice),
    (ch, s') ∈ (ProbOracleComp.runWith o (spec.env.choose n d) s).support →
      (spec.randQueries ch).length ≤ q_c) ∧
  (∀ (u v w : F.Carrier d) (idx : ℕ) (ch : DHPSIChoice) (hK : List (List Bool × List Bool))
      (st₁ : List DHPSIROEntry),
    ((ch, hK), st₁) ∈ (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
      (dhpsiSpecStage1 F spec n d) []).support →
    ∀ localExp ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
      DHPSIGuessQueryBounded F spec n d u v w idx ch localExp st₁ q_g)

private theorem dhpsiSpecAfterStage1_advantage_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (n : ℕ) (d : F.Desc) (u v w : F.Carrier d)
    (idx : ℕ) (choice : DHPSIChoice) (localExp : ℕ) (st₁ : List DHPSIROEntry)
    {q_c q_g : ℕ} (hi₁ : dhpsiPPTOracleInv F ⟨n, d, F.encode d v, idx⟩ st₁ = true)
    (hrc : (spec.randQueries choice).length ≤ q_c)
    (hg_bound : DHPSIGuessQueryBounded F spec n d u v w idx choice localExp st₁ q_g) :
    Game.advantage
      (ProbComp.eval (dhpsiSpecAfterStage1 F spec
        ⟨n, d, F.encode d u, F.encode d v, F.encode d w, idx, choice, localExp, st₁⟩))
      (if dhpsiHasAtInKeep (spec.keepQueries choice) st₁ then PMF.pure false
        else dhpsiSpecStage23 F spec (dhpsiExactOracle F d (F.encode d v) idx)
          (dhpsiExactRandWord F d u w)
          (dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries choice) st₁)
          n d choice localExp st₁) ≤ (q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
  dsimp only [dhpsiSpecAfterStage1, dhpsiSpecStage23]
  by_cases hkeep : dhpsiHasAtInKeep (spec.keepQueries choice) st₁
  · simp [hkeep]
  · simp only [hkeep, Bool.false_eq_true, ↓reduceIte, dhpsiGuardSt_of_inv F _ _ hi₁,
      ProbComp.eval_bind, ProbComp.eval_pure]
    let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
    let keepEntries := dhpsiBuildKeepEntries F d (F.encode d u) localExp
      (spec.keepQueries choice) st₁
    let K_mid1 (res : List (List Bool × List Bool) × List DHPSIROEntry) :=
      (ProbComp.eval ((spec.randQueries choice).mapM
        (dhpsiBuildRandWord F n d (F.encode d u) (F.encode d w) res.2))).bind fun randWords =>
          (ProbComp.eval (((spec.env.guess (spec.buildGuessInput
            ⟨n, d, choice, localExp, keepEntries, randWords⟩)).runState
              (dhpsiPPTOracle F caller)).run (dhpsiGuardSt F caller res.2))).bind
            fun a => PMF.pure a.1
    let K_mid2 (st₂ : List DHPSIROEntry) :=
      ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w st₂)).bind fun randWords =>
        (ProbComp.eval (((spec.env.guess (spec.buildGuessInput
          ⟨n, d, choice, localExp, keepEntries, randWords⟩)).runState
            (dhpsiPPTOracle F caller)).run (dhpsiGuardSt F caller st₂))).bind
          fun a => PMF.pure a.1
    let G1 := (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind K_mid1
    let G2 := (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
      (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind
        fun res => K_mid2 res.2
    have h1 : Game.advantage
        ((ProbComp.eval (((dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)).runState
          (dhpsiPPTOracle F caller)).run st₁)).bind K_mid1) G1 ≤ (q_c : ℝ≥0) / 2 ^ n :=
      (advantage_runState_dhpsiPPTOracle_le F n d (F.encode d v) idx _
        (spec.hrand_canon choice ▸ dhpsiQueryHashes_isQueryBounded _ _) st₁ K_mid1).trans
        (by gcongr)
    have h2 : Game.advantage G1 G2 ≤ (q_c : ℝ≥0) / 2 ^ n :=
      Game.advantage_bind_le_nnreal _ _ _ fun ⟨_, st₂⟩ =>
        (advantage_bind_dhpsiExactRandWords_le F n d u w st₂ _ _).trans (by gcongr)
    have h3 : Game.advantage G2
        ((ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
          (dhpsiQueryHashes (dhpsiHashLen F d) (spec.randQueries choice)) st₁).bind fun res =>
          ((spec.randQueries choice).mapM (dhpsiExactRandWord F d u w res.2)).bind fun randWords =>
            (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) idx)
              (spec.env.guess (spec.buildGuessInput
                ⟨n, d, choice, localExp, keepEntries, randWords⟩)) res.2).map Prod.fst) ≤
        (q_g : ℝ≥0) / 2 ^ n :=
      Game.advantage_bind_le_of_support _ _ _ fun ⟨ps, st₂⟩ hm₂ =>
        Game.advantage_bind_le_of_support _ _ _ fun randWords hrw => by
          have hi₂ := runWith_dhpsiExactOracle_pptInv F caller _ st₁ hi₁ hm₂
          simp only [dhpsiGuardSt_of_inv F _ _ hi₂, ← PMF.bind_pure_comp]
          exact advantage_runState_dhpsiPPTOracle_le F n d (F.encode d v) idx _
            (hg_bound (ps, st₂) hm₂ randWords hrw) st₂ fun res => PMF.pure res.1
    game_trans G1, G2 using [h1, h2, h3]

private theorem dhpsiSpecToDDH_triple_advantage_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (Q : ℕ → ℕ) (n : ℕ) [NeZero (Q n)] (d : F.Desc)
    (u v w : F.Carrier d) {q1 q_c q_g : ℕ} (hb : DHPSIStage1Bounds F spec n d q1 q_c q_g) :
    Game.advantage (ProbComp.eval (dhpsiSpecToDDH F spec Q n d u v w))
        ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
          dhpsiSpecIdxTripleGame F spec n d u v w i.val) ≤
      (1 + q1 + q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
  dsimp only [dhpsiSpecToDDH]
  rw [ProbComp.eval_bind]
  let runAt (idx : ℕ) : Game := ProbComp.eval do
    let caller : DHPSIROCaller F.Desc := ⟨n, d, F.encode d v, idx⟩
    let ((choice, _), st₁) ←
      ((dhpsiSpecStage1 F spec n d).runState (dhpsiPPTOracle F caller)).run []
    let localExp ← F.sampleNonzeroExp n d
    dhpsiSpecAfterStage1 F spec
      ⟨n, d, F.encode d u, F.encode d v, F.encode d w, idx, choice, localExp, st₁⟩
  have hidx := advantage_bind_sampleModIndex_fin_le n (Q n) runAt
  have hfin : Game.advantage ((PMF.uniformOfFintype (Fin (Q n))).bind fun i => runAt i.val)
      ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxTripleGame F spec n d u v w i.val) ≤ (q1 + q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
    refine Game.advantage_bind_le_nnreal _ _ _ fun i => ?_
    dsimp only [runAt]
    simp only [ProbComp.eval_bind]
    let kAfter (res : (DHPSIChoice × List (List Bool × List Bool)) × List DHPSIROEntry) : Game :=
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun localExp =>
        ProbComp.eval (dhpsiSpecAfterStage1 F spec ⟨n, d, F.encode d u, F.encode d v,
          F.encode d w, i.val, res.1.1, localExp, res.2⟩)
    let Gmid := (ProbOracleComp.runWith (dhpsiExactOracle F d (F.encode d v) i.val)
      (dhpsiSpecStage1 F spec n d) []).bind kAfter
    have hs1 := advantage_runState_dhpsiPPTOracle_le F n d (F.encode d v) i.val
      (dhpsiSpecStage1 F spec n d) hb.1 [] kAfter
    have hafter : Game.advantage Gmid (dhpsiSpecIdxTripleGame F spec n d u v w i.val) ≤
        (q_c + q_c + q_g : ℝ≥0) / 2 ^ n := by
      dsimp only [Gmid, kAfter, dhpsiSpecIdxTripleGame, dhpsiSpecChronGame, Bind.bind]
      peel_binds res localExp
      rcases res with ⟨⟨choice, hK⟩, st₁⟩
      obtain ⟨s₀, hm₀⟩ := mem_support_runWith_dhpsiSpecStage1 _ [] res_mem
      exact dhpsiSpecAfterStage1_advantage_le F spec n d u v w i.val choice localExp st₁
        (runWith_dhpsiExactOracle_pptInv F ⟨n, d, F.encode d v, i.val⟩ _ [] rfl res_mem)
        (hb.2.1 _ [] s₀ choice hm₀)
        (hb.2.2 u v w i.val choice hK st₁ res_mem localExp localExp_mem)
    game_trans Gmid using [hs1, hafter]
  game_trans (PMF.uniformOfFintype (Fin (Q n))).bind (fun i => runAt i.val) using [hidx, hfin]

private theorem length_dhpsiBuildKeepEntries_le (F : DecodablePrimeOrderGroupFamily)
    (caller : DHPSIROCaller F.Desc) (uWord : List Bool) (localExp : ℕ)
    (xs : List (List Bool)) (st : List DHPSIROEntry) (M : ℕ)
    (hi : dhpsiPPTOracleInv F caller st = true)
    (hv : caller.vWord.length ≤ dhpsiHashLen F caller.groupParameters)
    (hxs : xs.length ≤ M) (hxlen : ∀ q ∈ xs, q.length ≤ M) :
    (encDHPSIKeepEntries (dhpsiBuildKeepEntries F caller.groupParameters uWord localExp xs
      st)).length ≤ M * (2 * (2 * M + 2 + 2 * (2 * dhpsiHashLen F caller.groupParameters + 2) +
        (2 * dhpsiHashLen F caller.groupParameters + 2) + 4) + 2) := by
  unfold encDHPSIKeepEntries
  let E := 2 * M + 2 + 2 * (2 * dhpsiHashLen F caller.groupParameters + 2) +
    (2 * dhpsiHashLen F caller.groupParameters + 2) + 4
  refine (length_encList_le _ _ (b := E) fun p hp => ?_).trans
    ((Nat.mul_le_mul_right (2 * E + 1) (by simp [dhpsiBuildKeepEntries, hxs])).trans
      (Nat.mul_le_mul_left M (by omega)))
  rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  have hq_le : q.length ≤ M := hxlen q hq
  let e := (dhpsiFindEntry st q).getD ⟨false, false, q, [], 0⟩
  have hew : e.elemWord.length ≤ dhpsiHashLen F caller.groupParameters := by
    dsimp only [e]
    rcases hf : dhpsiFindEntry st q with _ | e₀
    · simp
    · simp only [Option.getD_some]
      exact ((dhpsiPPTOracleInv_iff F caller st).mp hi e₀ (List.mem_of_find?_eq_some hf)).trans
        (max_le hv le_rfl)
  have hb1 := length_dhpsiBlindWord_le F caller.groupParameters e.scalar uWord
  have hb2 := length_dhpsiBlindWord_le F caller.groupParameters (localExp * e.scalar) uWord
  dsimp only [E, e] at hew hb1 hb2 ⊢
  enc_len

private theorem length_mem_dhpsiExactRandWords_le (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (u w : F.Carrier d) (st : List DHPSIROEntry)
    (ys rws : List (List Bool)) (hm : rws ∈ (ys.mapM (dhpsiExactRandWord F d u w st)).support) :
    rws.length = ys.length ∧ ∀ x ∈ rws, x.length ≤ dhpsiHashLen F d := by
  have h1 : ∀ y r, r ∈ (dhpsiExactRandWord F d u w st y).support →
      r.length ≤ dhpsiHashLen F d := fun y r hr => by
    dsimp only [dhpsiExactRandWord, dhpsiEntryRandWord] at hr
    split_ifs at hr <;> supp_cases hr <;> exact length_encode_le_dhpsiHashLen F d _
  induction ys generalizing rws with
  | nil =>
    simp only [List.mapM_nil, Pure.pure] at hm
    supp_cases hm
    simp
  | cons y ys ih =>
    simp only [List.mapM_cons, Bind.bind, Pure.pure] at hm
    supp_cases hm with ⟨a, ha, rws', hrws', rfl⟩
    obtain ⟨hlen, hall⟩ := ih rws' hrws'
    exact ⟨by simp [hlen], fun x hx =>
      (List.mem_cons.mp hx).elim (fun h => h ▸ h1 y a ha) (hall x)⟩

private theorem computableInPolyTime_dhpsiPoly (c₁ k₁ c₂ k₂ c_d k_d : ℕ) :
    ComputableInPolyTime (fun n => c₁ * (2 * n + 2 + c_d * (n + 1) ^ k_d + 1) ^ k₁ +
      c₂ * (2 * n + 2 + c_d * (n + 1) ^ k_d + 1) ^ k₂ + 1) encUnary encUnary := by
  polytime

private theorem poly_mono {c k x y : ℕ} (h : x ≤ y) : c * (x + 1) ^ k ≤ c * (y + 1) ^ k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)

private theorem dhpsiSpec_guess_queryBound (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {setup : ℕ → PMF F.Desc}
    {c_d k_d : ℕ} (hd_bound : ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d)
    {L_c : ℕ → ℕ} (hLc_poly : PolynomiallyBounded L_c)
    (hc_bound : ∀ n, ∀ d ∈ (setup n).support, ∀ {State : Type}
      (o : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State) (choice : DHPSIChoice),
      (choice, s') ∈ (ProbOracleComp.runWith o (spec.env.choose n d) s).support →
        (encDHPSIChoice choice).length ≤ L_c n) :
    ∃ q_g : ℕ → ℕ, PolynomiallyBounded q_g ∧
      ∀ n, ∀ d ∈ (setup n).support, ∀ (u v w : F.Carrier d) (idx : ℕ)
        (choice : DHPSIChoice) (hK : List (List Bool × List Bool)) (st₁ : List DHPSIROEntry),
        ((choice, hK), st₁) ∈ (ProbOracleComp.runWith
          (dhpsiExactOracle F d (F.encode d v) idx) (dhpsiSpecStage1 F spec n d) []).support →
        ∀ localExp ∈ (ProbComp.eval (F.sampleNonzeroExp n d)).support,
        DHPSIGuessQueryBounded F spec n d u v w idx choice localExp st₁ (q_g n) := by
  obtain ⟨c_k, k_k, hlen_k⟩ := spec.hkeep_poly.isPPTOn.length_le
  obtain ⟨c_l, k_l, hlen_l⟩ :=
    (F.isPPTOn_sampleNonzeroExp (ComputableInPolyTime.fst encUnary F.encDesc)
      (ComputableInPolyTime.snd encUnary F.encDesc)).length_le
  obtain ⟨c_b, k_b, hlen_b⟩ := spec.hbuild_poly.isPPTOn.length_le
  obtain ⟨c_g, k_g, hqg⟩ := spec.henv.2.query_bounds
  let D_max (n : ℕ) := c_d * (n + 1) ^ k_d
  let L_in (n : ℕ) := 2 * n + 2 + D_max n
  let L_k (n : ℕ) := L_c n + c_k * (L_c n + 1) ^ k_k
  let H_max (n : ℕ) := F.exists_length_encode_le.choose *
    (D_max n + 1) ^ F.exists_length_encode_le.choose_spec.choose
  let B_max (n : ℕ) := 64 * (n + D_max n + L_c n + c_l * (L_in n + 1) ^ k_l +
    L_k n * (2 * (2 * L_k n + 2 + 2 * (2 * H_max n + 2) + (2 * H_max n + 2) + 4) + 2) +
    L_c n * (2 * H_max n + 1) + 1)
  let q_g (n : ℕ) := c_g * (c_b * (B_max n + 1) ^ k_b + 1) ^ k_g
  refine ⟨q_g, by dsimp [q_g, B_max, H_max, L_k, L_in, D_max]; fun_prop,
    fun n d hd u v w idx ch hK st₁ hm₁ localExp hloc st₂ _ randWords hrw => ?_⟩
  have hdl := hd_bound n d hd
  have hLin : (encDHPSISetupInput F.encDesc (n, d)).length ≤ L_in n := by
    dsimp [encDHPSISetupInput, L_in, D_max]
    enc_len
  obtain ⟨s₀, hm₀⟩ := mem_support_runWith_dhpsiSpecStage1 _ [] hm₁
  have hch := hc_bound n d hd _ [] s₀ ch hm₀
  have hhl : dhpsiHashLen F d ≤ H_max n := poly_mono hdl
  obtain ⟨hrw_len, hrw_all⟩ := length_mem_dhpsiExactRandWords_le F d u w st₂.2 _ randWords hrw
  have hkeep_len : (encList encBits (spec.keepQueries ch)).length ≤ L_k n :=
    (hlen_k ch _ (by simp [ProbComp.eval_pure])).trans ((poly_mono hch).trans (Nat.le_add_left _ _))
  have hk_ent : (encDHPSIKeepEntries (dhpsiBuildKeepEntries F d (F.encode d u) localExp
      (spec.keepQueries ch) st₁)).length ≤
      L_k n * (2 * (2 * L_k n + 2 + 2 * (2 * H_max n + 2) + (2 * H_max n + 2) + 4) + 2) :=
    (length_dhpsiBuildKeepEntries_le F ⟨n, d, F.encode d v, idx⟩ (F.encode d u)
      localExp (spec.keepQueries ch) st₁ (L_k n)
      (runWith_dhpsiExactOracle_pptInv F ⟨n, d, F.encode d v, idx⟩ _ [] rfl hm₁)
      (length_encode_le_dhpsiHashLen F d v)
      (((spec.hkeep_len ch).trans hch).trans (Nat.le_add_right _ _))
      (fun q hq => (SizedListEncoding.length_elem_le (encA := encBits) _ q hq).trans
        hkeep_len)).trans (Nat.mul_le_mul_left _ (by dsimp only; omega))
  have hloc_le := (hlen_l (n, d) localExp hloc).trans (poly_mono hLin)
  have hrw_le := (length_encList_le encBits randWords fun x hx =>
    (hrw_all x hx).trans hhl).trans
    (Nat.mul_le_mul_right _ (hrw_len.symm ▸ (spec.hrand_len ch).trans hch))
  let bin : DHPSIBuildInput F.Desc := ⟨n, d, ch, localExp,
    dhpsiBuildKeepEntries F d (F.encode d u) localExp (spec.keepQueries ch) st₁, randWords⟩
  have hbuild_in : (encDHPSIBuildInput F.Desc F.encDesc bin).length ≤ B_max n := by
    rw [encDHPSIBuildInput_apply]
    dsimp only [bin, B_max, D_max, L_k, L_in, H_max] at *
    enc_len
  have hg_in := (hlen_b bin (spec.buildGuessInput bin) (by
    simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff])).trans (poly_mono hbuild_in)
  exact (hqg (spec.buildGuessInput bin)).1.mono (poly_mono hg_in)

private theorem dhpsiSpec_poly_bounds (F : DecodablePrimeOrderGroupFamily) {V : Type}
    (spec : DHPSIHybridSpec F V) {setup : ℕ → PMF F.Desc}
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d) :
    ∃ Q q1 q_c q_g : ℕ → ℕ,
      (∀ n, 1 ≤ Q n) ∧ ComputableInPolyTime Q encUnary encUnary ∧
      PolynomiallyBounded Q ∧ PolynomiallyBounded q1 ∧
      PolynomiallyBounded q_c ∧ PolynomiallyBounded q_g ∧
      (∀ n, ∀ d ∈ (setup n).support,
        DHPSIStage1Bounds F spec n d (q1 n) (q_c n) (q_g n) ∧
        DHPSIStage2CacheBounded F spec n d (Q n)) := by
  obtain ⟨c_d, k_d, hd_bound⟩ := hdesc
  obtain ⟨c₁, k₁, hqb1⟩ := query_bounds_dhpsiSpecStage1 F spec
  obtain ⟨c_c, k_c, hlen_c⟩ := Probability.IsOraclePPTOn.length_le spec.henv.1
  let L_in (n : ℕ) := 2 * n + 2 + c_d * (n + 1) ^ k_d
  let q1 (n : ℕ) := c₁ * (L_in n + 1) ^ k₁
  let L_c (n : ℕ) := c_c * (L_in n + 1) ^ k_c
  let Q (n : ℕ) := q1 n + L_c n + 1
  have hLin_le : ∀ n, ∀ d ∈ (setup n).support,
      (encDHPSISetupInput F.encDesc (n, d)).length ≤ L_in n := fun n d hd => by
    have := hd_bound n d hd
    dsimp [encDHPSISetupInput, L_in]
    enc_len
  have hq1_bound : ∀ n, ∀ d ∈ (setup n).support,
      (dhpsiSpecStage1 F spec n d).IsQueryBounded (q1 n) := fun n d hd =>
    (hqb1 n d).mono (poly_mono (hLin_le n d hd))
  have hc_bound : ∀ n, ∀ d ∈ (setup n).support, ∀ {State : Type}
      (o : Unit × List Bool → StateT State PMF (List Bool)) (s s' : State) (choice : DHPSIChoice),
      (choice, s') ∈ (ProbOracleComp.runWith o (spec.env.choose n d) s).support →
        (encDHPSIChoice choice).length ≤ L_c n := fun n d hd _ o s s' ch hm =>
    (hlen_c (n, d) _ o s s' ch hm).trans (poly_mono (hLin_le n d hd))
  have hLc_poly : PolynomiallyBounded L_c := by dsimp [L_c, L_in]; fun_prop
  obtain ⟨q_g, hqg_poly, hqg_bound⟩ :=
    dhpsiSpec_guess_queryBound F spec hd_bound hLc_poly hc_bound
  refine ⟨Q, q1, L_c, q_g, fun n => by dsimp [Q]; omega,
    computableInPolyTime_dhpsiPoly c₁ k₁ c_c k_c c_d k_d,
    by dsimp [Q, q1, L_c, L_in]; fun_prop, by dsimp [q1, L_in]; fun_prop, hLc_poly, hqg_poly,
    fun n d hd => ⟨⟨hq1_bound n d hd,
      fun o s s' ch hm => (spec.hrand_len ch).trans (hc_bound n d hd o s s' ch hm),
      hqg_bound n d hd⟩, fun ch _ st₁ hm₁ _ st₂ hm₂ => ?_⟩⟩
  have h1 := (memoize_cache_bounds_prob _ _ (fun _ => 0) (q1 n) 0 (hq1_bound n d hd)
    (OracleComp.QueriesSatisfy.of_forall (by rintro (_ | _) <;> simp) _) [] st₁ _ hm₁).1
  have h2 := (memoize_cache_bounds_prob _ _ (fun _ => 0) _ 0
    (spec.hrand_canon ch ▸ dhpsiQueryHashes_isQueryBounded (dhpsiHashLen F d)
      (spec.randQueries ch))
    (OracleComp.QueriesSatisfy.of_forall (by rintro (_ | _) <;> simp) _) st₁ st₂ _ hm₂).1
  obtain ⟨s₀, hm₀⟩ := mem_support_runWith_dhpsiSpecStage1 _ [] hm₁
  have h3 := (spec.hrand_len ch).trans (hc_bound n d hd _ [] s₀ ch hm₀)
  change st₁.length ≤ 0 + q1 n at h1
  dsimp [Q]
  omega

private theorem advantage_ddhGame_dhpsiSpecToDDH_le (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (spec : DHPSIHybridSpec F V) (setup : ℕ → PMF F.Desc) (Q q1 q_c q_g : ℕ → ℕ)
    (isReal : Bool) (n : ℕ) [NeZero (Q n)]
    (hb : ∀ d ∈ (setup n).support, DHPSIStage1Bounds F spec n d (q1 n) (q_c n) (q_g n)) :
    Game.advantage
      (if isReal then F.toPrimeOrderGroupFamily.ddhRealGame setup (dhpsiSpecToDDH F spec Q) n
        else F.toPrimeOrderGroupFamily.ddhRandomGame setup (dhpsiSpecToDDH F spec Q) n)
      ((setup n).bind fun d => (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxExact F spec isReal i.val n d) ≤
      (1 + q1 n + q_c n + q_c n + q_g n : ℝ≥0) / 2 ^ n := by
  have hcomm : ∀ d, ((PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
        dhpsiSpecIdxExact F spec isReal i.val n d) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b =>
          (if isReal then PMF.pure (a * b) else PMF.uniformOfFintype (ZMod (F.order d))).bind
            fun c => (PMF.uniformOfFintype (Fin (Q n))).bind fun i =>
              dhpsiSpecIdxTripleGame F spec n d (a • F.generator d) (b • F.generator d)
                (c • F.generator d) i.val := fun d => by
    cases isReal <;> simp only [dhpsiSpecIdxExact, Bool.false_eq_true, ↓reduceIte, Bind.bind] <;>
      pmf_swap
  cases isReal
  · simp only [Bool.false_eq_true, ↓reduceIte, PrimeOrderGroupFamily.ddhRandomGame_eq,
      Game.withSetup, ddhRandomExperiment, ProbComp.eval_bind, ProbComp.eval_uniform]
    peel_binds d
    rw [hcomm d]
    simp only [Bool.false_eq_true, ↓reduceIte]
    peel_binds a b c
    exact dhpsiSpecToDDH_triple_advantage_le F spec Q n d _ _ _ (hb d d_mem)
  · simp only [↓reduceIte, PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, ddhRealExperiment,
      ProbComp.eval_bind, ProbComp.eval_uniform]
    peel_binds d
    rw [hcomm d]
    simp only [↓reduceIte, PMF.pure_bind]
    peel_binds a b
    exact dhpsiSpecToDDH_triple_advantage_le F spec Q n d _ _ _ (hb d d_mem)

/-- Under `DDH` with polynomially bounded group descriptions, the distinguishing advantage between
the top (`Q n`) and bottom (`0`) chronological hybrid games is negligible, and both the Stage-2
cache length and `|randQueries|` admit polynomial upper bounds. -/
theorem negligible_advantage_dhpsiHybrid_of_DDH (F : DecodablePrimeOrderGroupFamily)
    {V : Type} (setup : ℕ → PMF F.Desc)
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup)
    (hdesc : ∃ c_d k_d : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c_d * (n + 1) ^ k_d)
    (spec : DHPSIHybridSpec F V) :
    ∃ Q q_c : ℕ → ℕ, (∀ n, 1 ≤ Q n) ∧ PolynomiallyBounded Q ∧ PolynomiallyBounded q_c ∧
      (∀ n, ∀ d ∈ (setup n).support, DHPSIStage2CacheBounded F spec n d (Q n)) ∧
      (∀ n, ∀ d ∈ (setup n).support, ∀ choice s,
        (choice, s) ∈ (ProbOracleComp.runWith (dhpsiROOracle F d)
          (spec.env.choose n d) []).support → (spec.randQueries choice).length ≤ q_c n) ∧
      Negligible fun n => Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
        ((setup n).bind (dhpsiHybridGame F spec 0 n)) := by
  obtain ⟨Q, q1, q_c, q_g, hQ_pos, hQ_comp, hQ_poly, hq1_poly, hqc_poly, hqg_poly, hb⟩ :=
    dhpsiSpec_poly_bounds F spec hdesc
  refine ⟨Q, q_c, hQ_pos, hQ_poly, hqc_poly, fun n d hd => (hb n d hd).2,
    fun n d hd ch s hm => (hb n d hd).1.2.1 _ [] s ch hm, ?_⟩
  have hddh := hDDH (dhpsiSpecToDDH F spec Q) (isPPT_dhpsiSpecToDDH F spec hQ_comp)
  have hle : ∀ n, Game.advantage ((setup n).bind (dhpsiHybridGame F spec (Q n) n))
      ((setup n).bind (dhpsiHybridGame F spec 0 n)) ≤
      (Q n : ℝ≥0) * (Game.advantage (F.toPrimeOrderGroupFamily.ddhRealGame setup
        (dhpsiSpecToDDH F spec Q) n) (F.toPrimeOrderGroupFamily.ddhRandomGame setup
          (dhpsiSpecToDDH F spec Q) n) +
        (2 * (1 + q1 n + q_c n + q_c n + q_g n : ℝ≥0) / 2 ^ n)) := fun n => by
    have : NeZero (Q n) := ⟨by have := hQ_pos n; omega⟩
    rw [advantage_setup_hybrid_le]
    refine mul_le_mul_of_nonneg_left ?_ (zero_le : (0 : ℝ≥0) ≤ _)
    have hR := advantage_ddhGame_dhpsiSpecToDDH_le F spec setup Q q1 q_c q_g true n
      fun d hd => (hb n d hd).1
    have hF := advantage_ddhGame_dhpsiSpecToDDH_le F spec setup Q q1 q_c q_g false n
      fun d hd => (hb n d hd).1
    simp only [↓reduceIte, Bool.false_eq_true] at hR hF
    game_trans F.toPrimeOrderGroupFamily.ddhRealGame setup (dhpsiSpecToDDH F spec Q) n,
      F.toPrimeOrderGroupFamily.ddhRandomGame setup (dhpsiSpecToDDH F spec Q) n using [hR, _, hF]
    · exact le_rfl
    · ring_nf
      exact le_rfl
  negligible using hle

end Cslib.Crypto.Protocols.DHPSI
