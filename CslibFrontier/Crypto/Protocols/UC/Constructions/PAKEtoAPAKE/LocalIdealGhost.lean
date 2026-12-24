/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalStep
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealEager
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInv
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostInvBack
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalIdealGhostSimBack
import CslibFrontier.Crypto.Protocols.UC.Constructions.PAKEtoAPAKE.LocalRealMid
import CslibFrontier.Foundations.Data.List.FilterMap
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.Guessing.UniformList
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.SuppCases

/-!
# Hop 2 (Part B4): `G₂` Bad-Event Bounds and End-to-End Advantage Bound

Bounds the four eager bad events of `G₂` (`saltBad`, `eagerROColl`, `eagerBlindHit`, `eagerTagHit`)
via `ProbOracleComp.toOuterMeasure_bad_choose_two_le`, bounds the four deferred bad events under
`g2Relate` (`roColl`, `blindHit`, `tagSHit`, `tagCHit`) conditioned on good `GhostInv` states, and
assembles the end-to-end concrete `ℝ≥0` dummy-adversary distinguishing advantage bound between
`pakeToApakeStaticProtocol` and `fapakeStaticUniform` (with `pakeToApakeSim`) across all four
static corruption sets `C : Finset (Fin 2)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.pakeToApakeLocalDummyError`: concrete `ℝ≥0` distinguishing
  error bound for a `qZ`-query environment in the local programmable-RO model.

## Main results

* `Cslib.Crypto.Protocols.UC.PAKEtoAPAKE.advantage_pakeToApakeStatic_dummy_le`: end-to-end concrete
  `ℝ≥0` dummy-adversary distinguishing advantage bound for `pakeToApakeStaticProtocol` vs.
  `fapakeStaticUniform` with `pakeToApakeSim`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PAKEtoAPAKE

open MeasureTheory Probability
open scoped ENNReal NNReal
open Cslib.Crypto.Protocols.UC
open Cslib.Crypto.Protocols.UC.PAKE
open Cslib.Crypto.Protocols.UC.APAKE

/-! ### 1. Key-bundle marginal probability helpers -/

private theorem map_kcS_sampleKeyBundle (keyLen kcLen : ℕ → ℕ) (κ : ℕ) :
    (sampleKeyBundle keyLen kcLen κ).eval.map PAKEKeyBundle.kcS =
      BitString.uniformList (kcLen κ) := by
  simp only [eval_sampleKeyBundle, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  simp_rw [show ∀ a : List Bool, (BitString.uniformList (kcLen κ)).map (fun _ => a) = PMF.pure a
    from fun a => PMF.map_const _ a, PMF.bind_pure]

private theorem map_kcC_sampleKeyBundle (keyLen kcLen : ℕ → ℕ) (κ : ℕ) :
    (sampleKeyBundle keyLen kcLen κ).eval.map PAKEKeyBundle.kcC =
      BitString.uniformList (kcLen κ) := by
  simp only [eval_sampleKeyBundle, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_const]
  exact PMF.map_id _

private theorem applyNewKey_roCache_eq_local (keyLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : PAKESessionId) (p : Fin 2) (ok : Option (List Bool)) (e e' : EagerIdealState)
    (hm : e' ∈ (e.applyNewKey keyLen κ C sid p ok).support) :
    e'.roCache = e.roCache := by
  dsimp only [EagerIdealState.applyNewKey] at hm
  repeat' first | supp_cases hm <;> rfl | split at hm

private theorem applyTestPwd_roCache_eq_local (e : EagerIdealState) (sid : PAKESessionId)
    (p : Fin 2) (pw : List Bool) :
    (e.applyTestPwd sid p pw).2.roCache = e.roCache := by
  dsimp only [EagerIdealState.applyTestPwd]
  repeat' first | rfl | split

private theorem applyAbort_roCache_eq_local (e : EagerIdealState) (sid : PAKESessionId)
    (p : Fin 2) :
    (e.applyAbort sid p).roCache = e.roCache := by
  dsimp only [EagerIdealState.applyAbort]
  repeat' first | rfl | split

private theorem applyImpersonate_roCache_eq_local (e : EagerIdealState) (C : Finset (Fin 2))
    (sid : PAKESessionId) (uid : APAKEUserId) :
    (e.applyImpersonate C sid uid).2.roCache = e.roCache := by
  dsimp only [EagerIdealState.applyImpersonate]
  repeat' first | rfl | split

private theorem confirm_nextE_roCache_eq (keyLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sid : PAKESessionId) (p : Fin 2) (st : PAKEStatus) (eqTag : Prop) [Decidable eqTag]
    (accept : Bool) (key : List Bool) (eMarked e' : EagerIdealState)
    (he' : e' ∈ (match st with
      | .compromised =>
        if eqTag then eMarked.applyNewKey keyLen κ C sid p (some key)
        else PMF.pure (eMarked.applyAbort sid p)
      | .interrupted => PMF.pure (eMarked.applyAbort sid p)
      | .fresh =>
        if accept = true then eMarked.applyNewKey keyLen κ C sid p none
        else PMF.pure (eMarked.applyAbort sid p)).support) :
    e'.roCache = eMarked.roCache := by
  cases st <;> dsimp only at he'
  all_goals
    try split_ifs at he'
    all_goals first
      | exact applyNewKey_roCache_eq_local keyLen κ C sid p _ eMarked e' he'
      | supp_cases he'
        exact applyAbort_roCache_eq_local eMarked sid p

/-! ### 2. `GhostState` size measures and unified one-step support properties -/

private def ghostROSize (g : GhostState) : ℕ :=
  g.e.roCache.length + g.honestKeys.length

private def ghostTagSize (g : GhostState) : ℕ :=
  g.blindTagS.length + g.blindTagC.length

private theorem ghostROSize_known_add_pending (g : GhostState) :
    g.knownROOutputs.length + g.pendingRO.length = ghostROSize g := by
  dsimp only [GhostState.knownROOutputs, GhostState.pendingRO, ghostROSize]
  rw [List.length_append, List.length_map, Nat.add_assoc,
    Cslib.ForMathlib.List.length_filterMap_add_filter_isNone g.honestKeys g.fixedRO]

private theorem ghostROSize_allROSalts (g : GhostState) :
    g.allROSalts.length = ghostROSize g := by
  simp [GhostState.allROSalts, ghostROSize]

private structure GhostQueryProps
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
    (g g' : GhostState) : Prop where
  roLe : ghostROSize g' ≤ ghostROSize g + 1
  bgLe : g'.blindGuesses.length ≤ g.blindGuesses.length + 1
  tagLe : ghostTagSize g' ≤ ghostTagSize g + 1
  roCollEq : (∀ i uid pw, q ≠ .inl (i, .storePwdFile uid pw)) →
    (∀ sq, q ≠ .inr (.inr (.sub 1 sq))) → g'.eagerROColl = g.eagerROColl
  blindEq : (∀ sq, q ≠ .inr (.inr (.sub 1 sq))) → g'.eagerBlindHit = g.eagerBlindHit
  tagEq : (∀ sid p c, q ≠ .inr (.inr (.sub 0 (.inr (.newKey sid p c))))) →
    g'.eagerTagHit = g.eagerTagHit

private theorem ghostQueryProps_of_eq
    {q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ} (g : GhostState) :
    GhostQueryProps q g g :=
  ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem ghostStep_inl_saltBad_eq (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (i : Fin 2) (x : APAKEInput) (g : GhostState)
    (hns : ∀ uid pw, x ≠ .storePwdFile uid pw)
    (a : PAKEtoAPAKELocalExecSpec (.inl (i, x))) (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C (.inl (i, x)) g).support) :
    g'.saltBad = g.saltBad := by
  cases x with
  | storePwdFile uid pw => exact absurd rfl (hns uid pw)
  | compromiseFile _ | poll _ | serverSession _ _ | clientSession _ _ _ =>
    dsimp only [ghostStep] at hm
    repeat' first | supp_cases hm <;> rfl | split at hm

private theorem ghostEvalRO_support_props (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sq : _) (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (v : List Bool) (g' : GhostState)
    (hm : (v, g') ∈ (ghostEvalRO outLen κ C hq g).support) :
    GhostQueryProps (.inr (.inr (.sub 1 sq))) g g' := by
  have hfilt : (g.honestKeys.filter (· != hq)).length ≤ g.honestKeys.length :=
    List.length_filter_le _ _
  dsimp only [ghostEvalRO] at hm
  repeat' focus first
    | supp_cases hm
      refine ⟨?_, Nat.le_succ _, Nat.le_succ _,
        fun _ hn => absurd rfl (hn _), fun hn => absurd rfl (hn _), fun _ => rfl⟩
      simp only [ghostROSize, List.length_cons]
      omega
    | split at hm

private theorem ghostStep_outer_support_props (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (nq : PAKEtoAPAKENetQ) (g : GhostState)
    (a : PAKEtoAPAKELocalExecSpec (.inr (.inr (.outer nq)))) (g' : GhostState)
    (hm : (a, g') ∈
      (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.outer nq))) g).support) :
    GhostQueryProps (.inr (.inr (.outer nq))) g g' := by
  cases nq <;> dsimp only [ghostStep] at hm
  all_goals
    repeat' focus first
      | rw [PMF.mem_support_map_iff] at hm
        rcases hm with ⟨e', he', heq⟩
        cases heq
        refine ⟨?_, Nat.le_succ _, ?_, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
        · simp only [ghostROSize, confirm_nextE_roCache_eq keyLen κ C _ _ _ _ _ _ _ e' he']
          exact Nat.le_succ _
        · simp only [ghostTagSize]
          split_ifs <;> simp
          omega
      | supp_cases hm
        all_goals first
          | exact ghostQueryProps_of_eq _
          | refine ⟨?_, Nat.le_succ _, Nat.le_succ _, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
            simp only [ghostROSize]
            split_ifs <;> simp
            omega
      | split at hm

private theorem ghostStep_support_props (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ) (g : GhostState)
    (a : PAKEtoAPAKELocalExecSpec q) (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C q g).support) :
    GhostQueryProps q g g' := by
  rcases q with ⟨i, x⟩ | ⟨⟨_, _⟩ | ⟨nq | ⟨j, sq⟩⟩⟩
  · cases x with
    | storePwdFile uid pw =>
      dsimp only [ghostStep] at hm
      repeat' focus first
        | supp_cases hm
          all_goals
            refine ⟨?_, Nat.le_succ _, Nat.le_succ _,
              fun hn _ => absurd rfl (hn i uid pw), fun _ => rfl, fun _ => rfl⟩
            simp only [ghostROSize]
            try split_ifs <;> simp
            omega
        | split at hm
    | compromiseFile _ | poll _ | serverSession _ _ | clientSession _ _ _ =>
      dsimp only [ghostStep] at hm
      repeat' focus first
        | supp_cases hm
          all_goals exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _,
            fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
        | split at hm
  · supp_cases hm [ghostStep]
    exact ghostQueryProps_of_eq _
  · exact ghostStep_outer_support_props saltLen outLen keyLen kcLen κ C nq g a g' hm
  · fin_cases j
    · rcases sq with ⟨_, _⟩ | bq
      · supp_cases hm [ghostStep]
        exact ghostQueryProps_of_eq _
      · cases bq with
        | listSessions | readSession _ _ | testPwd _ _ _ =>
          dsimp only [ghostStep] at hm
          repeat' focus first
            | supp_cases hm
              all_goals first
                | exact ghostQueryProps_of_eq _
                | refine ⟨by simp [ghostROSize, applyTestPwd_roCache_eq_local,
                      applyImpersonate_roCache_eq_local],
                    by split_ifs <;> simp, Nat.le_succ _, fun _ _ => rfl, fun _ => rfl,
                    fun _ => rfl⟩
            | split at hm
        | newKey sid p chosen? =>
          dsimp only [ghostStep] at hm
          repeat' focus first
            | rw [PMF.mem_support_map_iff] at hm
              rcases hm with ⟨_, _, heq⟩
              cases heq
              exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _,
                fun _ _ => rfl, fun _ => rfl, fun hn => absurd rfl (hn sid p chosen?)⟩
            | supp_cases hm
              all_goals exact ghostQueryProps_of_eq _
            | split at hm
    · rcases sq with ⟨i, hq⟩ | hq <;> dsimp only [ghostStep] at hm
      all_goals
        try split at hm
        all_goals first
          | rw [PMF.mem_support_map_iff] at hm
            rcases hm with ⟨⟨v, st⟩, hmem, heq⟩
            cases heq
            exact ghostEvalRO_support_props outLen κ C _ hq g v st hmem
          | supp_cases hm
            exact ghostQueryProps_of_eq _

private theorem ghostStep_preserves_goodInv (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2))
    (q : (Fin 2 × APAKEInput) ⊕ RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ) (g : GhostState)
    (h : g.saltBad = false → GhostInv C g) (a : PAKEtoAPAKELocalExecSpec q) (g' : GhostState)
    (hm : (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C q g).support) :
    g'.saltBad = false → GhostInv C g' := fun hg' =>
  ghostStep_preserves_ghostInv saltLen outLen keyLen kcLen κ C q g
    (h (by
      cases hb : g.saltBad
      · rfl
      · exact absurd (hg' ▸ ghostStep_saltBad_monotone saltLen outLen keyLen kcLen κ C q g hb
          (a, g') hm) Bool.false_ne_true)) a g' hm hg'

/-! ### 3. Eager bad-event bounds in `G₂` -/

private theorem toOuterMeasure_ghostEvalRO_mem_le (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (pred : GhostState → Bool)
    (hnb : pred g = false) (targets : List (List Bool))
    (hpure : ∀ v : List Bool,
      pred { g with
        e := { g.e with roCache := (hq, v) :: g.e.roCache }
        fixedRO := Function.update g.fixedRO hq none
        honestKeys := g.honestKeys.filter (· != hq) } = false)
    (hsub : ∀ v,
      pred { g with
        e := { g.e with roCache := (hq, v) :: g.e.roCache }
        fixedRO := Function.update g.fixedRO hq none
        honestKeys := g.honestKeys.filter (· != hq)
        eagerROColl := g.eagerROColl || decide (v ∈ g.knownROOutputs)
        eagerBlindHit :=
          g.eagerBlindHit ||
            g.blindGuesses.any (fun p => p.1 == hq && p.2 == v) } = true → v ∈ targets) :
    (ghostEvalRO outLen κ C hq g).toOuterMeasure {x | pred x.2 = true} ≤
      (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  have hdraw : ((BitString.uniformList (outLen κ)).map fun v =>
      (v, { g with
        e := { g.e with roCache := (hq, v) :: g.e.roCache }
        fixedRO := Function.update g.fixedRO hq none
        honestKeys := g.honestKeys.filter (· != hq)
        eagerROColl := g.eagerROColl || decide (v ∈ g.knownROOutputs)
        eagerBlindHit :=
          g.eagerBlindHit ||
            g.blindGuesses.any (fun p => p.1 == hq && p.2 == v) })).toOuterMeasure
      {x | pred x.2 = true} ≤ (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
    rw [PMF.toOuterMeasure_map_apply]
    exact ((BitString.uniformList (outLen κ)).toOuterMeasure.mono fun v hv => hsub v hv).trans
      (PMF.toOuterMeasure_uniformList_mem_list_le (outLen κ) targets)
  dsimp only [ghostEvalRO]
  cases g.e.roCache.lookup hq with
  | some _ => simp [hnb]
  | none =>
    by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
    · rcases g.e.files hq.uid with _ | ⟨pwReg, sf⟩
      · exact hdraw
      · by_cases hcond : sf.salt = hq.salt ∧ hq.pw = pwReg
        · simp [hcond, hpure]
        · simpa only [hcond, ↓reduceIte] using hdraw
    · exact hdraw

private theorem toOuterMeasure_ghostEvalRO_eagerROColl_le (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (g : GhostState)
    (hnb : g.eagerROColl = false) :
    (ghostEvalRO outLen κ C hq g).toOuterMeasure {x | x.2.eagerROColl = true} ≤
      (ghostROSize g : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  refine (toOuterMeasure_ghostEvalRO_mem_le outLen κ C hq g GhostState.eagerROColl hnb
    g.knownROOutputs (fun _ => hnb) fun v hv => by simpa [hnb] using hv).trans ?_
  gcongr
  have := ghostROSize_known_add_pending g
  omega

private theorem toOuterMeasure_ghostEvalRO_eagerBlindHit_le (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (g : GhostState)
    (hnb : g.eagerBlindHit = false) :
    (ghostEvalRO outLen κ C hq g).toOuterMeasure {x | x.2.eagerBlindHit = true} ≤
      (g.blindGuesses.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  simpa only [List.length_map] using
    toOuterMeasure_ghostEvalRO_mem_le outLen κ C hq g GhostState.eagerBlindHit hnb
      (g.blindGuesses.map Prod.snd) (fun _ => hnb) fun v hv => by
        simp only [hnb, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
        rcases hv with ⟨⟨q', w'⟩, hmem, _, rfl⟩
        exact List.mem_map.mpr ⟨(q', w'), hmem, rfl⟩

private theorem toOuterMeasure_eq_zero_of_flag_eq {α : Type} (μ : PMF (α × GhostState))
    (flag : GhostState → Bool) {g : GhostState} (hnb : flag g = false)
    (heq : ∀ x ∈ μ.support, flag x.2 = flag g) :
    μ.toOuterMeasure {x | flag x.2 = true} = 0 :=
  PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun x hx hb =>
    Bool.false_ne_true (hnb ▸ heq x hx ▸ hb)

private theorem toOuterMeasure_sub1_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sq : _) (g : GhostState) (flag : GhostState → Bool)
    (hnb : flag g = false) (bound : ℝ≥0∞)
    (hro : ∀ hq', (ghostEvalRO outLen κ C hq' g).toOuterMeasure {x | flag x.2 = true} ≤ bound) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub 1 sq))) g).toOuterMeasure
      {x | flag x.2 = true} ≤ bound := by
  rcases sq with ⟨i, hq'⟩ | hq' <;> dsimp only [ghostStep]
  · by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte, PMF.toOuterMeasure_map_apply]
    · exact hro hq'
    · simp [hnb]
  · rw [PMF.toOuterMeasure_map_apply]
    exact hro hq'

private theorem toOuterMeasure_union4_le {α : Type} (μ : PMF α) {E A B C D : Set α}
    (hsub : E ⊆ (A ∪ B) ∪ (C ∪ D)) :
    μ.toOuterMeasure E ≤
      μ.toOuterMeasure A + μ.toOuterMeasure B + μ.toOuterMeasure C + μ.toOuterMeasure D :=
  le_trans (b := μ.toOuterMeasure ((A ∪ B) ∪ (C ∪ D))) (μ.toOuterMeasure.mono hsub)
    ((measure_union_le (A ∪ B) (C ∪ D)).trans
      ((add_le_add (measure_union_le A B) (measure_union_le C D)).trans_eq (add_assoc _ _ _).symm))

private theorem g2_choose_two_flag_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ)
    (flag : GhostState → Bool) (meas : GhostState → ℕ) (p : ℝ≥0∞)
    (hflag0 : flag ghostInit = false) (hmeas0 : meas ghostInit = 0)
    (hstep : ∀ q g, flag g = false →
      (ghostStep saltLen outLen keyLen kcLen κ C q g).toOuterMeasure {x | flag x.2 = true} ≤
        (meas g : ℝ≥0∞) * p)
    (hinc : ∀ q g a g', (a, g') ∈ (ghostStep saltLen outLen keyLen kcLen κ C q g).support →
      meas g' ≤ meas g + 1) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
      ghostInit).toOuterMeasure {x | flag x.2 = true} ≤ (qZ.choose 2 : ℝ≥0∞) * p := by
  have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := ghostStep saltLen outLen keyLen kcLen κ C)
    (bad := fun g : GhostState => flag g = true) meas p
    (fun q g hnb => hstep q g (Bool.eq_false_iff.mpr hnb))
    (fun q g _ x hx _ => hinc q g x.1 x.2 hx)
    hq (s := ghostInit) (by simp [hflag0])
  simpa only [hmeas0, Nat.cast_zero, zero_mul, mul_zero, zero_add] using h

private theorem g2_saltBad_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
      ghostInit).toOuterMeasure {x | x.2.saltBad = true} ≤
      (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ saltLen κ) :=
  g2_choose_two_flag_prob_le saltLen outLen keyLen kcLen κ C prog hq GhostState.saltBad
    ghostROSize ((1 : ℝ≥0∞) / 2 ^ saltLen κ) rfl rfl
    (fun q g hnbF => by
      by_cases hsp : ∃ i uid pw, q = .inl (i, .storePwdFile uid pw)
      · rcases hsp with ⟨i, uid, pw, rfl⟩
        dsimp only [ghostStep]
        by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
        · simp [hnbF]
        · cases g.e.files uid with
          | some _ => simp [hnbF]
          | none =>
            refine (PMF.toOuterMeasure_bind_failure_le (BitString.uniformList (saltLen κ)) _
              {s | s ∉ g.allROSalts} _ 0 fun salt _ hns => by
                rw [PMF.toOuterMeasure_map_apply]
                exact (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ _ hbad =>
                  hns (by simpa [hnbF] using hbad)).le).trans ?_
            simpa only [Set.compl_ofPred, not_not, add_zero, ghostROSize_allROSalts] using
              PMF.toOuterMeasure_uniformList_mem_list_le (saltLen κ) g.allROSalts
      · exact (toOuterMeasure_eq_zero_of_flag_eq _ GhostState.saltBad hnbF fun x hx => by
          rcases q with ⟨i, xi⟩ | rq
          · exact ghostStep_inl_saltBad_eq saltLen outLen keyLen kcLen κ C i xi g
              (fun u pw hq' => hsp ⟨i, u, pw, congrArg (Sum.inl ∘ Prod.mk i) hq'⟩) x.1 x.2 hx
          · exact ghostStep_inr_saltBad_eq saltLen outLen keyLen kcLen κ C rq g x.1 x.2
              hx).le.trans zero_le)
    fun q g a g' hx => (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a g' hx).roLe

private theorem g2_eagerROColl_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
      ghostInit).toOuterMeasure {x | x.2.eagerROColl = true} ≤
      (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) :=
  g2_choose_two_flag_prob_le saltLen outLen keyLen kcLen κ C prog hq GhostState.eagerROColl
    ghostROSize ((1 : ℝ≥0∞) / 2 ^ outLen κ) rfl rfl
    (fun q g hnbF => by
      by_cases hsp : ∃ i uid pw, q = .inl (i, .storePwdFile uid pw)
      · rcases hsp with ⟨i, uid, pw, rfl⟩
        dsimp only [ghostStep]
        by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
        · simp [hnbF]
        · cases g.e.files uid with
          | some _ => simp [hnbF]
          | none =>
            refine (PMF.toOuterMeasure_bind_le (BitString.uniformList (saltLen κ)) _ _
              (error := (BitString.uniformList (outLen κ)).toOuterMeasure
                {rw | rw ∈ g.knownROOutputs}) fun _ => by
                rw [PMF.toOuterMeasure_map_apply]
                exact (BitString.uniformList (outLen κ)).toOuterMeasure.mono fun rw hbad =>
                  (by simpa [hnbF] using hbad : _ ∧ rw ∈ g.knownROOutputs).2).trans ?_
            refine (PMF.toOuterMeasure_uniformList_mem_list_le (outLen κ) g.knownROOutputs).trans ?_
            gcongr
            have := ghostROSize_known_add_pending g
            omega
      · by_cases hsub1 : ∃ sq, q = .inr (.inr (.sub 1 sq))
        · rcases hsub1 with ⟨sq, rfl⟩
          exact toOuterMeasure_sub1_le saltLen outLen keyLen kcLen κ C sq g GhostState.eagerROColl
            hnbF _ fun hq' => toOuterMeasure_ghostEvalRO_eagerROColl_le outLen κ C hq' g hnbF
        · exact (toOuterMeasure_eq_zero_of_flag_eq _ GhostState.eagerROColl hnbF fun x hx =>
            (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2 hx).roCollEq
              (fun i u pw hq' => hsp ⟨i, u, pw, hq'⟩) (fun sq hq' => hsub1 ⟨sq, hq'⟩)).le.trans
              zero_le)
    fun q g a g' hx => (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a g' hx).roLe

private theorem g2_eagerBlindHit_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
      ghostInit).toOuterMeasure {x | x.2.eagerBlindHit = true} ≤
      (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) :=
  g2_choose_two_flag_prob_le saltLen outLen keyLen kcLen κ C prog hq GhostState.eagerBlindHit
    (fun g => g.blindGuesses.length) ((1 : ℝ≥0∞) / 2 ^ outLen κ) rfl rfl
    (fun q g hnbF => by
      by_cases hsub1 : ∃ sq, q = .inr (.inr (.sub 1 sq))
      · rcases hsub1 with ⟨sq, rfl⟩
        exact toOuterMeasure_sub1_le saltLen outLen keyLen kcLen κ C sq g GhostState.eagerBlindHit
          hnbF _ fun hq' => toOuterMeasure_ghostEvalRO_eagerBlindHit_le outLen κ C hq' g hnbF
      · exact (toOuterMeasure_eq_zero_of_flag_eq _ GhostState.eagerBlindHit hnbF fun x hx =>
          (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2 hx).blindEq
            (fun sq hq' => hsub1 ⟨sq, hq'⟩)).le.trans zero_le)
    fun q g a g' hx => (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a g' hx).bgLe

private theorem toOuterMeasure_newKey_eagerTagHit_le {α : Type} (keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (sid : PAKESessionId) (st : PAKEStatus) (chosen? : Option PAKEKeyBundle)
    (tags : List (PAKESessionId × List Bool)) (proj : PAKEKeyBundle → List Bool)
    (hproj : (sampleKeyBundle keyLen kcLen κ).eval.map proj = BitString.uniformList (kcLen κ))
    (f : PAKEKeyBundle → α × GhostState)
    (hf : ∀ b, (f b).2.eagerTagHit =
      ((st != .compromised) && tags.any (fun p => p.1 == sid && p.2 == proj b))) :
    ((match st, chosen? with
        | .compromised, some c => PMF.pure c
        | _, _ => (sampleKeyBundle keyLen kcLen κ).eval).map f).toOuterMeasure
        {x | x.2.eagerTagHit = true} ≤
      (tags.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := by
  cases hst : st with
  | compromised =>
    cases chosen? <;>
    · rw [PMF.toOuterMeasure_map_apply]
      exact (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b _ hb => by
        simp [hf b, hst] at hb).le.trans zero_le
  | interrupted | fresh =>
    rw [PMF.toOuterMeasure_map_apply]
    refine le_trans (b := (sampleKeyBundle keyLen kcLen κ).eval.toOuterMeasure
        (proj ⁻¹' {t | t ∈ tags.map Prod.snd}))
      ((sampleKeyBundle keyLen kcLen κ).eval.toOuterMeasure.mono fun b hb => by
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hf b, show (st != .compromised) = true by
          simp [hst], Bool.true_and, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
        rcases hb with ⟨⟨s', t'⟩, hmem, _, ht⟩
        exact List.mem_map.mpr ⟨(s', t'), hmem, ht⟩) ?_
    rw [← PMF.toOuterMeasure_map_apply proj (sampleKeyBundle keyLen kcLen κ).eval
      {t | t ∈ tags.map Prod.snd}, hproj]
    simpa only [List.length_map] using
      PMF.toOuterMeasure_uniformList_mem_list_le (kcLen κ) (tags.map Prod.snd)

private theorem g2_eagerTagHit_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
      ghostInit).toOuterMeasure {x | x.2.eagerTagHit = true} ≤
      (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) :=
  g2_choose_two_flag_prob_le saltLen outLen keyLen kcLen κ C prog hq GhostState.eagerTagHit
    ghostTagSize ((1 : ℝ≥0∞) / 2 ^ kcLen κ) rfl rfl
    (fun q g hnbF => by
      by_cases hnk : ∃ sid p c, q = .inr (.inr (.sub 0 (.inr (.newKey sid p c))))
      · rcases hnk with ⟨sid, p, chosen?, rfl⟩
        dsimp only [ghostStep]
        by_cases hp : p = 0 <;> simp only [hp, ↓reduceIte]
        · by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte]
          · simp [hnbF]
          · rcases g.e.simServers sid with _ | ⟨_, _, st, _ | _, _⟩
            on_goal 2 =>
              refine (toOuterMeasure_newKey_eagerTagHit_le keyLen kcLen κ sid st chosen? g.blindTagS
                PAKEKeyBundle.kcS (map_kcS_sampleKeyBundle keyLen kcLen κ) _
                (fun _ => by simp [hnbF])).trans ?_
              gcongr
              exact_mod_cast Nat.le_add_right g.blindTagS.length g.blindTagC.length
            all_goals simp [hnbF]
        · rcases g.e.simClients sid with _ | ⟨_, _, st, _ | _, _⟩
          on_goal 2 =>
            refine (toOuterMeasure_newKey_eagerTagHit_le keyLen kcLen κ sid st chosen? g.blindTagC
              PAKEKeyBundle.kcC (map_kcC_sampleKeyBundle keyLen kcLen κ) _
              (fun _ => by simp [hnbF])).trans ?_
            gcongr
            exact_mod_cast Nat.le_add_left g.blindTagC.length g.blindTagS.length
          all_goals simp [hnbF]
      · exact (toOuterMeasure_eq_zero_of_flag_eq _ GhostState.eagerTagHit hnbF fun x hx =>
          (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2 hx).tagEq
            (fun sid p c hq' => hnk ⟨sid, p, c, hq'⟩)).le.trans zero_le)
    fun q g a g' hx => (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a g' hx).tagLe

/-! ### 4. Deferred bad-event bounds under `g2Relate` on good `GhostInv` states -/

private theorem samplePendingRO_notNodup_prob_le (outLen : ℕ → ℕ) (κ : ℕ)
    (qs : List PAKEtoAPAKEHashQuery) (hnd : qs.Nodup) :
    ∀ (known : List (List Bool)), known.Nodup →
      (samplePendingRO outLen κ qs).toOuterMeasure
        {roFn | ¬(known ++ qs.filterMap roFn).Nodup} ≤
        ((qs.length * known.length + qs.length.choose 2 : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  induction qs with
  | nil => exact fun _ hkn => by simp [samplePendingRO, hkn]
  | cons hd tl ih =>
    intro known hkn
    simp only [List.nodup_cons] at hnd
    dsimp only [samplePendingRO]
    refine (PMF.toOuterMeasure_bind_failure_le (BitString.uniformList (outLen κ)) _
      {v | v ∉ known} _
      (((tl.length * (known.length + 1) + tl.length.choose 2 : ℕ) : ℝ≥0∞) *
        ((1 : ℝ≥0∞) / 2 ^ outLen κ)) fun v _ hv => by
        rw [PMF.toOuterMeasure_map_apply, show (fun f => Function.update f hd (some v)) ⁻¹'
            {roFn | ¬(known ++ (hd :: tl).filterMap roFn).Nodup} =
            {f | ¬((v :: known) ++ tl.filterMap f).Nodup} from Set.ext fun f => by
          simpa only [Set.mem_preimage, Set.mem_ofPred_eq, List.filterMap_cons,
            Function.update_self, List.filterMap_congr rfl fun q hq =>
              Function.update_of_ne (f := f) (fun (heq : q = hd) => hnd.1 (heq ▸ hq)) (some v),
            List.cons_append] using not_congr List.perm_middle.nodup_iff]
        simpa only [List.length_cons] using ih hnd.2 (v :: known) (List.nodup_cons.mpr ⟨hv, hkn⟩)
      ).trans ?_
    simp only [Set.compl_ofPred, not_not]
    refine (add_le_add (PMF.toOuterMeasure_uniformList_mem_list_le (outLen κ) known)
      le_rfl).trans ?_
    rw [← add_mul, ← Nat.cast_add]
    exact le_of_eq (congrArg (fun n : ℕ => (n : ℝ≥0∞) * _) (by
      simp only [List.length_cons, Nat.choose_succ_succ tl.length 1, Nat.choose_one_right]
      ring))

private theorem g2Relate_roColl_prob_le (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (hinv : GhostInv C g) (hnc : g.eagerROColl = false) :
    (g2Relate outLen keyLen kcLen κ C g).toOuterMeasure
        {m | ¬m.allROOutputs.Nodup} ≤
      ((ghostROSize g).choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  dsimp only [g2Relate]
  refine (PMF.toOuterMeasure_bind_failure_le (samplePendingRO outLen κ g.pendingRO) _
    {roFn | (g.knownROOutputs ++ g.pendingRO.filterMap roFn).Nodup} _ 0 fun roFn _ hnd =>
      (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun m hm hbad => by
        supp_cases hm
        exact hbad ((buildMidState_allROOutputs_perm C g roFn _).nodup_iff.mpr hnd)).le).trans ?_
  rw [add_zero]
  refine (samplePendingRO_notNodup_prob_le outLen κ g.pendingRO (hinv.nodupHonest.filter _)
    g.knownROOutputs (hinv.knownNodup hnc)).trans ?_
  gcongr
  have hle (p : ℕ) : p * g.knownROOutputs.length + p.choose 2 ≤
      (g.knownROOutputs.length + p).choose 2 := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [← Nat.succ_eq_add_one, Nat.add_succ, Nat.choose_succ_succ, Nat.choose_succ_succ,
        show Nat.succ 1 = 2 from rfl, Nat.choose_one_right, Nat.choose_one_right, Nat.succ_mul]
      omega
  exact_mod_cast ghostROSize_known_add_pending g ▸ hle g.pendingRO.length

private theorem g2Relate_blindHit_prob_le (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (hinv : GhostInv C g) (hnb : g.eagerBlindHit = false) :
    (g2Relate outLen keyLen kcLen κ C g).toOuterMeasure
        {m : MidState | g.blindGuesses.any (fun (hq, rwG) => m.roLookup hq == some rwG) = true} ≤
      (g.blindGuesses.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  refine PMF.toOuterMeasure_any_le _ g.blindGuesses
    (fun p (m : MidState) => m.roLookup p.1 == some p.2) fun ⟨hq, rwG⟩ hmem => ?_
  obtain ⟨hfix, hknown, hmiss⟩ := hinv.blindGuessesInv hq rwG hmem
  cases hlk : g.e.roCache.lookup hq with
  | some v =>
    refine (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun m hm hhit => ?_).le.trans
      zero_le
    supp_cases hm [g2Relate]
    simp only [Set.mem_ofPred_eq, MidState.roLookup, buildMidState, hlk, Option.some_or, beq_iff_eq,
      Option.some.injEq] at hhit
    exact hmiss hnb (hhit ▸ hlk)
  | none =>
    have hpend : hq ∈ g.pendingRO := List.mem_filter.mpr
      ⟨hknown.resolve_left (by simp [hlk]), by simp [hfix]⟩
    dsimp only [g2Relate]
    rw [samplePendingRO_pull outLen κ g.pendingRO hq hpend, PMF.bind_bind]
    refine (PMF.toOuterMeasure_bind_failure_le (BitString.uniformList (outLen κ)) _
      {v | v ≠ rwG} _ 0 fun v _ hne =>
        (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun m hm hhit => by
          supp_cases hm
          simp only [Set.mem_ofPred_eq, MidState.roLookup, buildMidState, hlk, hfix,
            Option.none_or, Function.update_self, beq_iff_eq, Option.some.injEq] at hhit
          exact hne hhit).le).trans ?_
    simpa only [Set.compl_ofPred, not_not, add_zero, Set.ofPred_eq_eq_singleton,
      PMF.toOuterMeasure_apply_singleton] using BitString.uniformList_apply_le (outLen κ) rwG

private theorem g2Relate_tagHit_list_prob_le (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState)
    (tags : List (PAKESessionId × List Bool))
    (getBundle : MidState → PAKESessionId → Option PAKEKeyBundle)
    (proj : PAKEKeyBundle → List Bool)
    (hproj : (sampleKeyBundle keyLen kcLen κ).eval.map proj = BitString.uniformList (kcLen κ))
    (useSnd : Bool)
    (hact : ∀ sid tag, (sid, tag) ∈ tags → sid ∈ g.activeSids)
    (hmiss : ∀ sid tag, (sid, tag) ∈ tags → g.isFreshMatch C sid = true → ∀ roFn extras,
      (match getBundle (buildMidState C g roFn extras) sid with
        | some b => proj b == tag | none => false) ≠ true)
    (hdet : ∀ sid tag, (sid, tag) ∈ tags → g.isFreshMatch C sid = false →
      ∀ roFn exKeep exDrop fRest,
        (match getBundle (buildMidState C g roFn
            (Function.update fRest sid
              (if useSnd then (exDrop, exKeep) else (exKeep, exDrop)))) sid with
          | some b => proj b == tag | none => false) = (proj exKeep == tag)) :
    (g2Relate outLen keyLen kcLen κ C g).toOuterMeasure
        {m : MidState | tags.any (fun (sid, tag) =>
          match getBundle m sid with | some b => proj b == tag | none => false) = true} ≤
      (tags.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := by
  refine PMF.toOuterMeasure_any_le _ tags
    (fun p (m : MidState) => match getBundle m p.1 with | some b => proj b == p.2 | none => false)
    fun ⟨sid, tag⟩ hmem => PMF.toOuterMeasure_bind_le _ _ _ fun roFn => ?_
  by_cases hfm : g.isFreshMatch C sid = true
  · refine (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun m hm hhit => ?_).le.trans
      zero_le
    supp_cases hm
    exact hmiss sid tag hmem hfm roFn _ hhit
  · have hfmF : g.isFreshMatch C sid = false := Bool.eq_false_iff.mpr hfm
    rw [sampleSessionExtras_pull keyLen kcLen κ g.activeSids sid (hact sid tag hmem),
      show ((sampleKeyBundle keyLen kcLen κ).eval.bind fun ex0 =>
          (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex1 =>
            (sampleSessionExtras keyLen kcLen κ (g.activeSids.filter (· != sid))).map fun fRest =>
              Function.update fRest sid (ex0, ex1)) =
          (sampleKeyBundle keyLen kcLen κ).eval.bind fun exKeep =>
            (sampleKeyBundle keyLen kcLen κ).eval.bind fun exDrop =>
              (sampleSessionExtras keyLen kcLen κ (g.activeSids.filter (· != sid))).map fun fRest =>
                Function.update fRest sid
                  (if useSnd then (exDrop, exKeep) else (exKeep, exDrop)) from
        match useSnd with | false => rfl | true => PMF.bind_comm _ _ _, PMF.map_bind]
    refine (PMF.toOuterMeasure_bind_failure_le (sampleKeyBundle keyLen kcLen κ).eval _
      {exKeep | proj exKeep ≠ tag} _ 0 fun exKeep _ hne =>
        (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun m hm hhit => by
          supp_cases hm
          exact hne (beq_iff_eq.mp (by
            simpa only [Set.mem_ofPred_eq, hdet sid tag hmem hfmF roFn exKeep _ _] using hhit))).le
      ).trans ?_
    have hmap :=
      PMF.toOuterMeasure_map_apply proj (sampleKeyBundle keyLen kcLen κ).eval {t | t = tag}
    rw [Set.preimage_ofPred_eq, hproj, Set.ofPred_eq_eq_singleton,
      PMF.toOuterMeasure_apply_singleton] at hmap
    simpa only [Set.compl_ofPred, not_not, add_zero, ← hmap] using
      BitString.uniformList_apply_le (kcLen κ) tag

private theorem g2Relate_tagSHit_prob_le (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (hinv : GhostInv C g) (hnt : g.eagerTagHit = false) :
    (g2Relate outLen keyLen kcLen κ C g).toOuterMeasure
        {m : MidState | g.blindTagS.any (fun (sid, tagS) =>
          match (m.clients sid).bind MidClientRec.pakeBundle with
          | some b => b.kcS == tagS | none => false) = true} ≤
      (g.blindTagS.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := by
  refine g2Relate_tagHit_list_prob_le outLen keyLen kcLen κ C g g.blindTagS
    (fun m sid => (m.clients sid).bind MidClientRec.pakeBundle) PAKEKeyBundle.kcS
    (map_kcS_sampleKeyBundle keyLen kcLen κ) true
    (fun sid tagS hmem => (hinv.blindTagSInv sid tagS hmem).1)
    (fun sid tagS hmem hfm roFn extras h => ?_)
    (fun sid tagS hmem hfmF roFn ex1 ex0 fRest => ?_)
  · obtain ⟨_, ⟨cl, hsc, hcb_s, hnc⟩, hmiss⟩ := hinv.blindTagSInv sid tagS hmem
    rcases Option.isSome_iff_exists.mp hcb_s with ⟨b₁, hcb⟩
    obtain ⟨_, ⟨_, _, hfs1, _⟩, _⟩ := hinv.simCl sid cl hsc
    obtain ⟨⟨sv, hss, _, hsb_s⟩, _⟩ := isFreshMatch_status hfm
    rcases Option.isSome_iff_exists.mp hsb_s with ⟨b₀, hsb⟩
    simp only [buildMidState, hfs1, hsc, hcb, hfm, hss, hsb, Option.map_some, Option.bind_some,
      Option.elim_some, ↓reduceIte] at h
    cases hst : cl.pakeStatus with
    | compromised => exact absurd hst hnc
    | interrupted | fresh => exact hmiss hnt hfm sv b₀ hss hsb (beq_iff_eq.mp h).symm
  · obtain ⟨_, ⟨cl, hsc, hcb_s, _⟩, _⟩ := hinv.blindTagSInv sid tagS hmem
    rcases Option.isSome_iff_exists.mp hcb_s with ⟨b₁, hcb⟩
    obtain ⟨_, ⟨_, _, hfs1, _⟩, _⟩ := hinv.simCl sid cl hsc
    simp [buildMidState, hfs1, hsc, hcb, hfmF]

private theorem g2Relate_tagCHit_prob_le (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (hinv : GhostInv C g) (hnt : g.eagerTagHit = false) :
    (g2Relate outLen keyLen kcLen κ C g).toOuterMeasure
        {m : MidState | g.blindTagC.any (fun (sid, tagC) =>
          match (m.servers sid).bind MidServerRec.pakeBundle with
          | some b => b.kcC == tagC | none => false) = true} ≤
      (g.blindTagC.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := by
  refine g2Relate_tagHit_list_prob_le outLen keyLen kcLen κ C g g.blindTagC
    (fun m sid => (m.servers sid).bind MidServerRec.pakeBundle) PAKEKeyBundle.kcC
    (map_kcC_sampleKeyBundle keyLen kcLen κ) false
    (fun sid tagC hmem => (hinv.blindTagCInv sid tagC hmem).1)
    (fun sid tagC hmem hfm roFn extras h => ?_)
    (fun sid tagC hmem hfmF roFn ex0 ex1 fRest => ?_)
  · obtain ⟨_, ⟨sv, hss, hsb_s, hnc⟩, hmiss⟩ := hinv.blindTagCInv sid tagC hmem
    rcases Option.isSome_iff_exists.mp hsb_s with ⟨b₀, hsb⟩
    obtain ⟨_, ⟨cl, hsc, _, hcb_s⟩⟩ := isFreshMatch_status hfm
    rcases Option.isSome_iff_exists.mp hcb_s with ⟨b₁, hcb⟩
    simp only [buildMidState, hss, hsb, hfm, hsc, hcb, Option.map_some, Option.bind_some,
      Option.elim_some, ↓reduceIte] at h
    cases hst : sv.pakeStatus with
    | compromised => exact absurd hst hnc
    | interrupted | fresh => exact hmiss hnt hfm cl b₁ hsc hcb (beq_iff_eq.mp h).symm
  · obtain ⟨_, ⟨sv, hss, hsb_s, _⟩, _⟩ := hinv.blindTagCInv sid tagC hmem
    rcases Option.isSome_iff_exists.mp hsb_s with ⟨b₀, hsb⟩
    simp [buildMidState, hss, hsb, hfmF]

private theorem g2Relate_bad_prob_le_of_good (outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (g : GhostState) (hinv : GhostInv C g)
    (hns : g.saltBad = false) (hnc : g.eagerROColl = false)
    (hnb : g.eagerBlindHit = false) (hnt : g.eagerTagHit = false) :
    (g2Relate outLen keyLen kcLen κ C g).toOuterMeasure {m | m.bad = true} ≤
      ((ghostROSize g).choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) +
      (g.blindGuesses.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) +
      (g.blindTagS.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) +
      (g.blindTagC.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := by
  rw [PMF.toOuterMeasure_congr_on_support _ (s := {m | m.bad = true})
    (t := {m | m.bad = true} ∩ (g2Relate outLen keyLen kcLen κ C g).support)
    (fun _ hm => ⟨fun h => ⟨h, hm⟩, fun h => h.1⟩)]
  refine le_trans ?_
    (add_le_add (add_le_add (add_le_add
      (g2Relate_roColl_prob_le outLen keyLen kcLen κ C g hinv hnc)
      (g2Relate_blindHit_prob_le outLen keyLen kcLen κ C g hinv hnb))
      (g2Relate_tagSHit_prob_le outLen keyLen kcLen κ C g hinv hnt))
      (g2Relate_tagCHit_prob_le outLen keyLen kcLen κ C g hinv hnt))
  refine toOuterMeasure_union4_le _ fun m ⟨hbad, hsupp⟩ => ?_
  supp_cases hsupp [g2Relate]
  dsimp only [Set.mem_ofPred_eq] at hbad
  rw [buildMidState_bad_eq C g hinv _ _, hns] at hbad
  simp only [Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hbad
  exact hbad.elim (fun h => h.elim (fun h => h.elim (fun h => .inl (.inl h))
    (fun h => .inl (.inr h))) (fun h => .inr (.inl h))) (fun h => .inr (.inr h))

/-! ### 5. Concrete error bound and end-to-end `CloseTo` theorem -/

/-- Concrete `ℝ≥0` distinguishing error bound between `pakeToApakeStaticProtocol` (with the dummy
adversary) and `fapakeStaticUniform` (with `pakeToApakeSim`) for a `qZ`-query environment:
`3 · C(qZ, 2) / 2^{saltLen κ} + (3 · C(qZ, 2) + qZ) / 2^{outLen κ} +
(C(qZ, 2) + 2 · qZ) / 2^{kcLen κ}`. -/
@[expose] noncomputable def pakeToApakeLocalDummyError (saltLen outLen kcLen : ℕ → ℕ)
    (qZ : ℕ) (κ : ℕ) : ℝ≥0 :=
  ((3 * qZ.choose 2 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ saltLen κ +
    ((3 * qZ.choose 2 + qZ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ outLen κ +
    ((qZ.choose 2 + 2 * qZ : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ kcLen κ

private theorem g2_relate_bad_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ) :
    ((ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog ghostInit).bind
        fun (v, g') => (g2Relate outLen keyLen kcLen κ C g').map (v, ·)).toOuterMeasure
        {x | x.2.bad = true} ≤
      (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ saltLen κ) +
      ((3 * qZ.choose 2 + qZ : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) +
      ((qZ.choose 2 + 2 * qZ : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := by
  let runG2 := ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog ghostInit
  let good : Set (α × GhostState) :=
    {x | x.2.saltBad = false ∧ x.2.eagerROColl = false ∧
      x.2.eagerBlindHit = false ∧ x.2.eagerTagHit = false}
  let defErr : ℝ≥0∞ :=
    (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) +
    (qZ : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) +
    (qZ : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) +
    (qZ : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ)
  have hfail := PMF.toOuterMeasure_bind_failure_le runG2
    (fun (v, g') => (g2Relate outLen keyLen kcLen κ C g').map (v, ·))
    good {x | x.2.bad = true} defErr fun ⟨v, g'⟩ hsupp ⟨hns, hnc, hnb, hnt⟩ => by
    have hinv' : GhostInv C g' := ProbOracleComp.runWith_invariant
      (ghostStep saltLen outLen keyLen kcLen κ C) (fun g => g.saltBad = false → GhostInv C g)
      (ghostStep_preserves_goodInv saltLen outLen keyLen kcLen κ C) prog ghostInit
      (fun _ => ghostInv_init C) v g' hsupp hns
    have hmeas (m : GhostState → ℕ) (h0 : m ghostInit = 0)
        (hst : ∀ q g a st, (a, st) ∈ (ghostStep saltLen outLen keyLen kcLen κ C q g).support →
          m st ≤ m g + 1) : m g' ≤ qZ := by
      simpa only [h0, zero_add] using ProbOracleComp.IsCostBounded.measure_runWith_le hq
        (ghostStep saltLen outLen keyLen kcLen κ C) m hst hsupp
    have htagSz := hmeas ghostTagSize rfl fun q g a st hm =>
      (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a st hm).tagLe
    rw [PMF.toOuterMeasure_map_apply]
    refine (g2Relate_bad_prob_le_of_good outLen keyLen kcLen κ C g' hinv' hns hnc hnb hnt).trans ?_
    have hch := Nat.choose_le_choose 2 (hmeas ghostROSize rfl fun q g a st hm =>
      (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a st hm).roLe)
    have hbgSz := hmeas (fun g => g.blindGuesses.length) rfl fun q g a st hm =>
      (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a st hm).bgLe
    have hts : g'.blindTagS.length ≤ qZ := (Nat.le_add_right _ _).trans htagSz
    have htc : g'.blindTagC.length ≤ qZ := (Nat.le_add_left _ _).trans htagSz
    dsimp only [defErr]
    gcongr
  refine hfail.trans ((add_le_add (toOuterMeasure_union4_le runG2 (E := goodᶜ)
      (A := {x | x.2.saltBad = true}) (B := {x | x.2.eagerROColl = true})
      (C := {x | x.2.eagerBlindHit = true}) (D := {x | x.2.eagerTagHit = true}) fun x hx => by
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Bool.not_eq_true] at hnot
        exact hx ⟨hnot.1.1, hnot.1.2, hnot.2.1, hnot.2.2⟩) le_rfl).trans
    ((add_le_add (add_le_add (add_le_add (add_le_add
      (g2_saltBad_prob_le saltLen outLen keyLen kcLen κ C prog hq)
      (g2_eagerROColl_prob_le saltLen outLen keyLen kcLen κ C prog hq))
      (g2_eagerBlindHit_prob_le saltLen outLen keyLen kcLen κ C prog hq))
      (g2_eagerTagHit_prob_le saltLen outLen keyLen kcLen κ C prog hq)) le_rfl).trans_eq (by
      dsimp only [defErr]
      push_cast
      ring)))

private theorem ofNNReal_pakeToApakeLocalDummyError (saltLen outLen kcLen : ℕ → ℕ)
    (qZ κ : ℕ) :
    ((pakeToApakeLocalDummyError saltLen outLen kcLen qZ κ : ℝ≥0) : ℝ≥0∞) =
      ((3 * qZ.choose 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ saltLen κ) +
      ((3 * qZ.choose 2 + qZ : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) +
      ((qZ.choose 2 + 2 * qZ : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := by
  simp only [pakeToApakeLocalDummyError, ENNReal.coe_add,
    show ∀ m n : ℕ, ((((m : ℝ≥0) / (2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ≥0∞) =
        (m : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) from fun m n => by
      simp [div_eq_mul_inv]]

/-- End-to-end concrete dummy-adversary distinguishing advantage bound between
`pakeToApakeStaticProtocol` and `fapakeStaticUniform` (with `pakeToApakeSim`) across every static
corruption set `C : Finset (Fin 2)` and every `qZ`-query environment `Z κ z`. -/
theorem advantage_pakeToApakeStatic_dummy_le (saltLen outLen keyLen kcLen : ℕ → ℕ)
    (C : Finset (Fin 2))
    (Z : Environment 2 APAKEInput (APAKEOutput (List Bool))
      (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
      (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
    (κ : ℕ) (z : List Bool) {qZ : ℕ} (hq : (Z κ z).IsQueryBounded qZ) :
    advantage (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (fapakeStaticUniform keyLen).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR))
      (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ z ≤
      pakeToApakeLocalDummyError saltLen outLen kcLen qZ κ := by
  refine Crypto.Game.closeTo_iff_advantage_le.mp ?_
  change CloseTo
    (exec (composeHetFamily (pakeToApakeLocalHybrid false saltLen keyLen)
      (pakeToApakeSubProtocols outLen keyLen kcLen)) _ C Z κ z).eval
    (exec (selectFapake false keyLen).toProtocol _ C Z κ z).eval _
  rw [eval_exec_pakeToApakeLocal_eq_runWith false, eval_realLocal_eq_g0,
    eval_exec_fapake_sim_eq_runWith false, eval_idealLocal_eq_idealEager]
  refine ((closeTo_g0_g1 saltLen outLen keyLen kcLen C Z κ z).trans
    (closeTo_g1_idealEager saltLen outLen keyLen kcLen C Z κ z)).mono ?_
  have hsalt := g2_saltBad_prob_le saltLen outLen keyLen kcLen κ C (Z κ z) hq
  rw [ofNNReal_pakeToApakeLocalDummyError]
  refine (add_le_add ((g1_bad_le_g2 saltLen outLen keyLen kcLen C Z κ z).trans
    (add_le_add (g2_relate_bad_prob_le saltLen outLen keyLen kcLen κ C (Z κ z) hq) hsalt))
    hsalt).trans_eq ?_
  push_cast
  ring

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
