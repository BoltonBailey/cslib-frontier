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
  cases st <;> dsimp only at he' <;>
    first
    | (split_ifs at he'
       · exact applyNewKey_roCache_eq_local keyLen κ C sid p _ eMarked e' he'
       · supp_cases he'
         exact applyAbort_roCache_eq_local eMarked sid p)
    | (supp_cases he'
       exact applyAbort_roCache_eq_local eMarked sid p)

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
    GhostQueryProps q g g where
  roLe := Nat.le_succ _
  bgLe := Nat.le_succ _
  tagLe := Nat.le_succ _
  roCollEq _ _ := rfl
  blindEq _ := rfl
  tagEq _ := rfl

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
  repeat'
    focus
      first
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
    repeat'
      focus
        first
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
          all_goals
            first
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
          all_goals
            exact ⟨Nat.le_succ _, Nat.le_succ _, Nat.le_succ _,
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
                | refine ⟨?_, ?_, Nat.le_succ _, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
                  · simp [ghostROSize, applyTestPwd_roCache_eq_local,
                      applyImpersonate_roCache_eq_local]
                  · split_ifs <;> simp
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
    · rcases sq with ⟨i, hq⟩ | hq <;>
      · dsimp only [ghostStep] at hm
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
    g'.saltBad = false → GhostInv C g' := by
  intro hg'
  have hg : g.saltBad = false := by
    cases hb : g.saltBad with
    | false => rfl
    | true =>
      exfalso
      have hbad := ghostStep_saltBad_monotone saltLen outLen keyLen kcLen κ C q g hb (a, g') hm
      rw [hg'] at hbad
      cases hbad
  exact ghostStep_preserves_ghostInv saltLen outLen keyLen kcLen κ C q g (h hg) a g' hm hg'

/-! ### 3. Eager bad-event bounds in `G₂` -/

private theorem toOuterMeasure_ghostEvalRO_le (outLen : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (hq : PAKEtoAPAKEHashQuery) (g : GhostState) (pred : GhostState → Bool)
    (hnb : pred g = false) (bound : ℝ≥0∞)
    (hpure : ∀ v : List Bool,
      pred { g with
        e := { g.e with roCache := (hq, v) :: g.e.roCache }
        fixedRO := Function.update g.fixedRO hq none
        honestKeys := g.honestKeys.filter (· != hq) } = false)
    (hdraw : ((BitString.uniformList (outLen κ)).map fun v =>
        (v, { g with
          e := { g.e with roCache := (hq, v) :: g.e.roCache }
          fixedRO := Function.update g.fixedRO hq none
          honestKeys := g.honestKeys.filter (· != hq)
          eagerROColl := g.eagerROColl || decide (v ∈ g.knownROOutputs)
          eagerBlindHit :=
            g.eagerBlindHit ||
              g.blindGuesses.any (fun p => p.1 == hq && p.2 == v) })).toOuterMeasure
        {x | pred x.2 = true} ≤ bound) :
    (ghostEvalRO outLen κ C hq g).toOuterMeasure {x | pred x.2 = true} ≤ bound := by
  dsimp only [ghostEvalRO]
  cases hlk : g.e.roCache.lookup hq with
  | some _ => simp [hnb]
  | none =>
    by_cases h0 : (0 : Fin 2) ∈ C
    · cases hgf : g.e.files hq.uid with
      | none =>
        simp only [h0, ↓reduceIte]
        exact hdraw
      | some x =>
        rcases x with ⟨pwReg, sf⟩
        by_cases hcond : sf.salt = hq.salt ∧ hq.pw = pwReg
        · simp [h0, hcond, hpure]
        · simp only [h0, hcond, ↓reduceIte]
          exact hdraw
    · simp only [h0, ↓reduceIte]
      exact hdraw

private theorem toOuterMeasure_ghostEvalRO_eagerROColl_le (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (g : GhostState)
    (hnb : g.eagerROColl = false) :
    (ghostEvalRO outLen κ C hq g).toOuterMeasure {x | x.2.eagerROColl = true} ≤
      (ghostROSize g : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  have hk_le : g.knownROOutputs.length ≤ ghostROSize g := by
    have := ghostROSize_known_add_pending g
    omega
  refine toOuterMeasure_ghostEvalRO_le outLen κ C hq g GhostState.eagerROColl hnb _
    (fun _ => hnb) ?_
  rw [PMF.toOuterMeasure_map_apply]
  have hpre : (fun v => (v, { g with
        e := { g.e with roCache := (hq, v) :: g.e.roCache }
        fixedRO := Function.update g.fixedRO hq none
        honestKeys := g.honestKeys.filter (· != hq)
        eagerROColl := g.eagerROColl || decide (v ∈ g.knownROOutputs)
        eagerBlindHit :=
          g.eagerBlindHit || g.blindGuesses.any (fun p => p.1 == hq && p.2 == v) })) ⁻¹'
      {x | x.2.eagerROColl = true} = {v | v ∈ g.knownROOutputs} := by
    ext v
    simp [hnb]
  rw [hpre]
  refine (PMF.toOuterMeasure_uniformList_mem_list_le (outLen κ) g.knownROOutputs).trans ?_
  gcongr

private theorem toOuterMeasure_ghostEvalRO_eagerBlindHit_le (outLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (hq : PAKEtoAPAKEHashQuery) (g : GhostState)
    (hnb : g.eagerBlindHit = false) :
    (ghostEvalRO outLen κ C hq g).toOuterMeasure {x | x.2.eagerBlindHit = true} ≤
      (g.blindGuesses.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  refine toOuterMeasure_ghostEvalRO_le outLen κ C hq g GhostState.eagerBlindHit hnb _
    (fun _ => hnb) ?_
  rw [PMF.toOuterMeasure_map_apply]
  have hsub : (fun v => (v, { g with
        e := { g.e with roCache := (hq, v) :: g.e.roCache }
        fixedRO := Function.update g.fixedRO hq none
        honestKeys := g.honestKeys.filter (· != hq)
        eagerROColl := g.eagerROColl || decide (v ∈ g.knownROOutputs)
        eagerBlindHit :=
          g.eagerBlindHit || g.blindGuesses.any (fun p => p.1 == hq && p.2 == v) })) ⁻¹'
      {x | x.2.eagerBlindHit = true} ⊆ {v | v ∈ g.blindGuesses.map Prod.snd} := by
    intro v hv
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hnb, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨⟨q', w'⟩, hmem, _, rfl⟩
    exact List.mem_map.mpr ⟨(q', w'), hmem, rfl⟩
  refine ((BitString.uniformList (outLen κ)).toOuterMeasure.mono hsub).trans ?_
  change (BitString.uniformList (outLen κ)).toOuterMeasure {v | v ∈ g.blindGuesses.map Prod.snd} ≤ _
  simpa only [List.length_map] using
    PMF.toOuterMeasure_uniformList_mem_list_le (outLen κ) (g.blindGuesses.map Prod.snd)

private theorem toOuterMeasure_eq_zero_of_flag_eq {α : Type} (μ : PMF (α × GhostState))
    (flag : GhostState → Bool) {g : GhostState} (hnb : flag g = false)
    (heq : ∀ x ∈ μ.support, flag x.2 = flag g) :
    μ.toOuterMeasure {x | flag x.2 = true} = 0 :=
  PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun x hx hb => by
    dsimp only [Set.mem_ofPred_eq] at hb
    rw [heq x hx, hnb] at hb
    cases hb

private theorem toOuterMeasure_sub1_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (sq : _) (g : GhostState) (flag : GhostState → Bool)
    (hnb : flag g = false) (bound : ℝ≥0∞)
    (hro : ∀ hq', (ghostEvalRO outLen κ C hq' g).toOuterMeasure {x | flag x.2 = true} ≤ bound) :
    (ghostStep saltLen outLen keyLen kcLen κ C (.inr (.inr (.sub 1 sq))) g).toOuterMeasure
      {x | flag x.2 = true} ≤ bound := by
  rcases sq with ⟨i, hq'⟩ | hq'
  · dsimp only [ghostStep]
    by_cases hi : i ∈ C
    · simp only [hi, ↓reduceIte, PMF.toOuterMeasure_map_apply]
      exact hro hq'
    · simp [hi, hnb]
  · dsimp only [ghostStep]
    rw [PMF.toOuterMeasure_map_apply]
    exact hro hq'

private theorem toOuterMeasure_union4_le {α : Type} (μ : PMF α) {E A B C D : Set α}
    (hsub : E ⊆ (A ∪ B) ∪ (C ∪ D)) :
    μ.toOuterMeasure E ≤
      μ.toOuterMeasure A + μ.toOuterMeasure B + μ.toOuterMeasure C + μ.toOuterMeasure D := by
  calc μ.toOuterMeasure E
      ≤ μ.toOuterMeasure ((A ∪ B) ∪ (C ∪ D)) := μ.toOuterMeasure.mono hsub
    _ ≤ μ.toOuterMeasure (A ∪ B) + μ.toOuterMeasure (C ∪ D) := measure_union_le _ _
    _ ≤ (μ.toOuterMeasure A + μ.toOuterMeasure B) + (μ.toOuterMeasure C + μ.toOuterMeasure D) :=
        add_le_add (measure_union_le _ _) (measure_union_le _ _)
    _ = _ := by ring

private theorem g2_saltBad_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
      ghostInit).toOuterMeasure {x | x.2.saltBad = true} ≤
      (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ saltLen κ) := by
  have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := ghostStep saltLen outLen keyLen kcLen κ C)
    (bad := fun g : GhostState => g.saltBad = true) ghostROSize ((1 : ℝ≥0∞) / 2 ^ saltLen κ)
    (fun q g hnb => by
      have hnbF : g.saltBad = false := Bool.eq_false_iff.mpr hnb
      by_cases hsp : ∃ i uid pw, q = .inl (i, .storePwdFile uid pw)
      · rcases hsp with ⟨i, uid, pw, rfl⟩
        dsimp only [ghostStep]
        by_cases hi : i ∈ C
        · simp [hi, hnbF]
        · simp only [hi, ↓reduceIte]
          cases hgf : g.e.files uid with
          | some _ => simp [hnbF]
          | none =>
            refine (PMF.toOuterMeasure_bind_failure_le (BitString.uniformList (saltLen κ)) _
              {s | s ∉ g.allROSalts} _ 0 fun salt _ hns => by
                rw [PMF.toOuterMeasure_map_apply]
                exact (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun _ _ hbad => by
                  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hnbF, Bool.false_or,
                    decide_eq_true_eq] at hbad
                  exact hns hbad).le).trans ?_
            simp only [Set.compl_ofPred, not_not, add_zero]
            simpa only [ghostROSize_allROSalts] using
              PMF.toOuterMeasure_uniformList_mem_list_le (saltLen κ) g.allROSalts
      · exact (toOuterMeasure_eq_zero_of_flag_eq _ GhostState.saltBad hnbF fun x hx => by
          rcases q with ⟨i, xi⟩ | rq
          · exact ghostStep_inl_saltBad_eq saltLen outLen keyLen kcLen κ C i xi g
              (fun u pw hq' => hsp ⟨i, u, pw, congrArg (Sum.inl ∘ Prod.mk i) hq'⟩) x.1 x.2 hx
          · exact ghostStep_inr_saltBad_eq saltLen outLen keyLen kcLen κ C rq g x.1 x.2
              hx).le.trans zero_le)
    (fun q g _ x hx _ => (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2
      hx).roLe)
    hq (s := ghostInit) (by simp [ghostInit])
  simpa only [ghostROSize, ghostInit, eagerIdealInit, List.length_nil, add_zero, mul_zero,
    zero_add] using h

private theorem g2_eagerROColl_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
      ghostInit).toOuterMeasure {x | x.2.eagerROColl = true} ≤
      (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := ghostStep saltLen outLen keyLen kcLen κ C)
    (bad := fun g : GhostState => g.eagerROColl = true) ghostROSize ((1 : ℝ≥0∞) / 2 ^ outLen κ)
    (fun q g hnb => by
      have hnbF : g.eagerROColl = false := Bool.eq_false_iff.mpr hnb
      have hk_le : g.knownROOutputs.length ≤ ghostROSize g := by
        have := ghostROSize_known_add_pending g
        omega
      by_cases hsp : ∃ i uid pw, q = .inl (i, .storePwdFile uid pw)
      · rcases hsp with ⟨i, uid, pw, rfl⟩
        dsimp only [ghostStep]
        by_cases hi : i ∈ C
        · simp [hi, hnbF]
        · simp only [hi, ↓reduceIte]
          cases hgf : g.e.files uid with
          | some _ => simp [hnbF]
          | none =>
            refine (PMF.toOuterMeasure_bind_le (BitString.uniformList (saltLen κ)) _ _
              (error := (BitString.uniformList (outLen κ)).toOuterMeasure
                {rw | rw ∈ g.knownROOutputs}) fun _ => by
                rw [PMF.toOuterMeasure_map_apply]
                refine (BitString.uniformList (outLen κ)).toOuterMeasure.mono fun rw hbad => ?_
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, hnbF, Bool.false_or,
                  Bool.and_eq_true, decide_eq_true_eq] at hbad
                exact hbad.2).trans ?_
            refine (PMF.toOuterMeasure_uniformList_mem_list_le (outLen κ) g.knownROOutputs).trans ?_
            gcongr
      · by_cases hsub1 : ∃ sq, q = .inr (.inr (.sub 1 sq))
        · rcases hsub1 with ⟨sq, rfl⟩
          exact toOuterMeasure_sub1_le saltLen outLen keyLen kcLen κ C sq g GhostState.eagerROColl
            hnbF _ fun hq' => toOuterMeasure_ghostEvalRO_eagerROColl_le outLen κ C hq' g hnbF
        · exact (toOuterMeasure_eq_zero_of_flag_eq _ GhostState.eagerROColl hnbF fun x hx =>
            (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2 hx).roCollEq
              (fun i u pw hq' => hsp ⟨i, u, pw, hq'⟩) (fun sq hq' => hsub1 ⟨sq, hq'⟩)).le.trans
              zero_le)
    (fun q g _ x hx _ => (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2
      hx).roLe)
    hq (s := ghostInit) (by simp [ghostInit])
  simpa only [ghostROSize, ghostInit, eagerIdealInit, List.length_nil, add_zero, mul_zero,
    zero_add] using h

private theorem g2_eagerBlindHit_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
      ghostInit).toOuterMeasure {x | x.2.eagerBlindHit = true} ≤
      (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := ghostStep saltLen outLen keyLen kcLen κ C)
    (bad := fun g : GhostState => g.eagerBlindHit = true)
    (fun g => g.blindGuesses.length) ((1 : ℝ≥0∞) / 2 ^ outLen κ)
    (fun q g hnb => by
      have hnbF : g.eagerBlindHit = false := Bool.eq_false_iff.mpr hnb
      by_cases hsub1 : ∃ sq, q = .inr (.inr (.sub 1 sq))
      · rcases hsub1 with ⟨sq, rfl⟩
        exact toOuterMeasure_sub1_le saltLen outLen keyLen kcLen κ C sq g GhostState.eagerBlindHit
          hnbF _ fun hq' => toOuterMeasure_ghostEvalRO_eagerBlindHit_le outLen κ C hq' g hnbF
      · exact (toOuterMeasure_eq_zero_of_flag_eq _ GhostState.eagerBlindHit hnbF fun x hx =>
          (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2 hx).blindEq
            (fun sq hq' => hsub1 ⟨sq, hq'⟩)).le.trans zero_le)
    (fun q g _ x hx _ =>
      (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2 hx).bgLe)
    hq (s := ghostInit) (by simp [ghostInit])
  simpa only [ghostInit, List.length_nil, mul_zero, zero_add] using h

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
  have hnonComp : st ≠ .compromised →
      ((sampleKeyBundle keyLen kcLen κ).eval.map f).toOuterMeasure {x | x.2.eagerTagHit = true} ≤
        (tags.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := fun hnc => by
    rw [PMF.toOuterMeasure_map_apply]
    have hst : (st != .compromised) = true := bne_iff_ne.mpr hnc
    have hsub : f ⁻¹' {x | x.2.eagerTagHit = true} ⊆
        proj ⁻¹' {t | t ∈ tags.map Prod.snd} := by
      intro b hb
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hf b, hst, Bool.true_and,
        List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with ⟨⟨s', t'⟩, hmem, _, ht⟩
      exact List.mem_map.mpr ⟨(s', t'), hmem, ht⟩
    refine ((sampleKeyBundle keyLen kcLen κ).eval.toOuterMeasure.mono hsub).trans ?_
    have hmap := PMF.toOuterMeasure_map_apply proj (sampleKeyBundle keyLen kcLen κ).eval
      {t | t ∈ tags.map Prod.snd}
    change (sampleKeyBundle keyLen kcLen κ).eval.toOuterMeasure
        (proj ⁻¹' {t | t ∈ tags.map Prod.snd}) ≤ _
    rw [← hmap, hproj]
    simpa only [List.length_map] using
      PMF.toOuterMeasure_uniformList_mem_list_le (kcLen κ) (tags.map Prod.snd)
  cases hst : st with
  | compromised =>
    cases chosen? <;>
    · rw [PMF.toOuterMeasure_map_apply]
      exact (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b _ hb => by
        simp [hf b, hst] at hb).le.trans zero_le
  | interrupted => exact hnonComp (by simp [hst])
  | fresh => exact hnonComp (by simp [hst])

private theorem g2_eagerTagHit_prob_le (saltLen outLen keyLen kcLen : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) {α : Type} (prog : ProbOracleComp PAKEtoAPAKELocalExecSpec α)
    {qZ : ℕ} (hq : prog.IsQueryBounded qZ) :
    (ProbOracleComp.runWith (ghostStep saltLen outLen keyLen kcLen κ C) prog
      ghostInit).toOuterMeasure {x | x.2.eagerTagHit = true} ≤
      (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := by
  have h := ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (handler := ghostStep saltLen outLen keyLen kcLen κ C)
    (bad := fun g : GhostState => g.eagerTagHit = true)
    ghostTagSize ((1 : ℝ≥0∞) / 2 ^ kcLen κ)
    (fun q g hnb => by
      have hnbF : g.eagerTagHit = false := Bool.eq_false_iff.mpr hnb
      by_cases hnk : ∃ sid p c, q = .inr (.inr (.sub 0 (.inr (.newKey sid p c))))
      · rcases hnk with ⟨sid, p, chosen?, rfl⟩
        dsimp only [ghostStep]
        by_cases hp : p = 0
        · simp only [hp, ↓reduceIte]
          by_cases h0 : (0 : Fin 2) ∈ C
          · simp [h0, hnbF]
          · simp only [h0, ↓reduceIte]
            cases hss : g.e.simServers sid with
            | none => simp [hnbF]
            | some sv =>
              dsimp only
              by_cases hsome : sv.pakeBundle.isSome
              · simp [hsome, hnbF]
              · simp only [hsome, Bool.false_eq_true, ↓reduceIte]
                refine (toOuterMeasure_newKey_eagerTagHit_le keyLen kcLen κ sid sv.pakeStatus
                  chosen? g.blindTagS PAKEKeyBundle.kcS (map_kcS_sampleKeyBundle keyLen kcLen κ) _
                  (fun b => by simp [hnbF])).trans ?_
                gcongr
                exact_mod_cast Nat.le_add_right g.blindTagS.length g.blindTagC.length
        · simp only [hp, ↓reduceIte]
          cases hsc : g.e.simClients sid with
          | none => simp [hnbF]
          | some cl =>
            dsimp only
            by_cases hsome : cl.pakeBundle.isSome
            · simp [hsome, hnbF]
            · simp only [hsome, Bool.false_eq_true, ↓reduceIte]
              refine (toOuterMeasure_newKey_eagerTagHit_le keyLen kcLen κ sid cl.pakeStatus
                chosen? g.blindTagC PAKEKeyBundle.kcC (map_kcC_sampleKeyBundle keyLen kcLen κ) _
                (fun b => by simp [hnbF])).trans ?_
              gcongr
              exact_mod_cast Nat.le_add_left g.blindTagC.length g.blindTagS.length
      · exact (toOuterMeasure_eq_zero_of_flag_eq _ GhostState.eagerTagHit hnbF fun x hx =>
          (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2 hx).tagEq
            (fun sid p c hq' => hnk ⟨sid, p, c, hq'⟩)).le.trans zero_le)
    (fun q g _ x hx _ =>
      (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g x.1 x.2 hx).tagLe)
    hq (s := ghostInit) (by simp [ghostInit])
  simpa only [ghostTagSize, ghostInit, List.length_nil, add_zero, mul_zero, zero_add] using h

/-! ### 4. Deferred bad-event bounds under `g2Relate` on good `GhostInv` states -/

private theorem samplePendingRO_notNodup_prob_le (outLen : ℕ → ℕ) (κ : ℕ)
    (qs : List PAKEtoAPAKEHashQuery) (hnd : qs.Nodup) :
    ∀ (known : List (List Bool)), known.Nodup →
      (samplePendingRO outLen κ qs).toOuterMeasure
        {roFn | ¬(known ++ qs.filterMap roFn).Nodup} ≤
        ((qs.length * known.length + qs.length.choose 2 : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
  induction qs with
  | nil =>
    intro known hkn
    simp only [samplePendingRO, List.filterMap_nil, List.append_nil, List.length_nil, zero_mul,
      Nat.choose_zero_succ, zero_add, Nat.cast_zero, PMF.toOuterMeasure_pure_apply]
    simp [hkn]
  | cons hd tl ih =>
    intro known hkn
    simp only [List.nodup_cons] at hnd
    dsimp only [samplePendingRO]
    have hsplit : ((BitString.uniformList (outLen κ)).bind fun v =>
        (samplePendingRO outLen κ tl).map fun f => Function.update f hd (some v)).toOuterMeasure
          {roFn | ¬(known ++ (hd :: tl).filterMap roFn).Nodup} ≤
        (BitString.uniformList (outLen κ)).toOuterMeasure {v | v ∈ known} +
          ((tl.length * (known.length + 1) + tl.length.choose 2 : ℕ) : ℝ≥0∞) *
            ((1 : ℝ≥0∞) / 2 ^ outLen κ) := by
      have hfail := PMF.toOuterMeasure_bind_failure_le
        (BitString.uniformList (outLen κ))
        (fun v => (samplePendingRO outLen κ tl).map fun f => Function.update f hd (some v))
        {v | v ∉ known} {roFn | ¬(known ++ (hd :: tl).filterMap roFn).Nodup}
        (((tl.length * (known.length + 1) + tl.length.choose 2 : ℕ) : ℝ≥0∞) *
          ((1 : ℝ≥0∞) / 2 ^ outLen κ))
        fun v _ hv => by
          rw [PMF.toOuterMeasure_map_apply]
          have hpre : (fun f => Function.update f hd (some v)) ⁻¹'
              {roFn | ¬(known ++ (hd :: tl).filterMap roFn).Nodup} =
              {f | ¬((v :: known) ++ tl.filterMap f).Nodup} := by
            ext f
            have hfm : tl.filterMap (Function.update f hd (some v)) = tl.filterMap f := by
              refine List.filterMap_congr rfl fun q hq => ?_
              exact Function.update_of_ne (fun (heq : q = hd) => hnd.1 (heq ▸ hq)) _ _
            have hperm : List.Perm (known ++ v :: tl.filterMap f)
                ((v :: known) ++ tl.filterMap f) := by
              simpa only [List.cons_append] using List.perm_middle
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.filterMap_cons,
              Function.update_self, hfm, hperm.nodup_iff]
          rw [hpre]
          simpa only [List.length_cons] using ih hnd.2 (v :: known) (List.nodup_cons.mpr ⟨hv, hkn⟩)
      simpa only [Set.compl_ofPred, not_not] using hfail
    refine hsplit.trans ?_
    refine (add_le_add (PMF.toOuterMeasure_uniformList_mem_list_le (outLen κ) known)
      le_rfl).trans ?_
    rw [← add_mul]
    have hch : (tl.length + 1).choose 2 = tl.length.choose 2 + tl.length := by
      simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ tl.length 1
    have hnat : known.length + (tl.length * (known.length + 1) + tl.length.choose 2) =
        (hd :: tl).length * known.length + (hd :: tl).length.choose 2 := by
      simp only [List.length_cons, hch]
      have h1 : (tl.length + 1) * known.length = tl.length * known.length + known.length :=
        Nat.add_one_mul _ _
      have h2 : tl.length * (known.length + 1) = tl.length * known.length + tl.length :=
        Nat.mul_add_one _ _
      omega
    rw [← Nat.cast_add, hnat]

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
  have hle : ∀ p, p * g.knownROOutputs.length + p.choose 2 ≤
      (g.knownROOutputs.length + p).choose 2 := fun p => by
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
    fun ⟨sid, tag⟩ hmem => ?_
  dsimp only [g2Relate]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun roFn => ?_
  by_cases hfm : g.isFreshMatch C sid = true
  · refine (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun m hm hhit => ?_).le.trans
      zero_le
    supp_cases hm
    exact hmiss sid tag hmem hfm roFn _ hhit
  · have hfmF : g.isFreshMatch C sid = false := Bool.eq_false_iff.mpr hfm
    rw [sampleSessionExtras_pull keyLen kcLen κ g.activeSids sid (hact sid tag hmem)]
    have hpull : (sampleKeyBundle keyLen kcLen κ).eval.bind (fun ex0 =>
        (sampleKeyBundle keyLen kcLen κ).eval.bind fun ex1 =>
          (sampleSessionExtras keyLen kcLen κ (g.activeSids.filter (· != sid))).map fun fRest =>
            Function.update fRest sid (ex0, ex1)) =
        (sampleKeyBundle keyLen kcLen κ).eval.bind fun exKeep =>
          (sampleKeyBundle keyLen kcLen κ).eval.bind fun exDrop =>
            (sampleSessionExtras keyLen kcLen κ (g.activeSids.filter (· != sid))).map fun fRest =>
              Function.update fRest sid
                (if useSnd then (exDrop, exKeep) else (exKeep, exDrop)) := by
      cases useSnd
      · rfl
      · exact PMF.bind_comm _ _ _
    rw [hpull, PMF.map_bind]
    refine (PMF.toOuterMeasure_bind_failure_le (sampleKeyBundle keyLen kcLen κ).eval _
      {exKeep | proj exKeep ≠ tag} _ 0 fun exKeep _ hne =>
        (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun m hm hhit => by
          supp_cases hm
          simp only [Set.mem_ofPred_eq, hdet sid tag hmem hfmF roFn exKeep _ _,
            beq_iff_eq] at hhit
          exact hne hhit).le).trans ?_
    have hmap := PMF.toOuterMeasure_map_apply proj (sampleKeyBundle keyLen kcLen κ).eval
      {t | t = tag}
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
    obtain ⟨_, ⟨rec1, _, hfs1, _⟩, _⟩ := hinv.simCl sid cl hsc
    obtain ⟨⟨sv, hss, _, hsb_s⟩, _⟩ := isFreshMatch_status hfm
    rcases Option.isSome_iff_exists.mp hsb_s with ⟨b₀, hsb⟩
    have hne : tagS ≠ b₀.kcS := hmiss hnt hfm sv b₀ hss hsb
    dsimp only [buildMidState] at h
    simp only [hfs1, hsc, hcb, hfm, hss, hsb, Option.map_some, Option.bind_some, Option.elim_some,
      ↓reduceIte] at h
    cases hst : cl.pakeStatus with
    | compromised => exact absurd hst hnc
    | interrupted | fresh =>
      simp only [beq_iff_eq] at h
      exact hne h.symm
  · obtain ⟨_, ⟨cl, hsc, hcb_s, _⟩, _⟩ := hinv.blindTagSInv sid tagS hmem
    rcases Option.isSome_iff_exists.mp hcb_s with ⟨b₁, hcb⟩
    obtain ⟨_, ⟨rec1, _, hfs1, _⟩, _⟩ := hinv.simCl sid cl hsc
    dsimp only [buildMidState]
    simp only [hfs1, hsc, hcb, hfmF, Bool.false_eq_true, ↓reduceIte, Function.update_self,
      Option.map_some, Option.bind_some]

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
    have hne : tagC ≠ b₁.kcC := hmiss hnt hfm cl b₁ hsc hcb
    dsimp only [buildMidState] at h
    simp only [hss, hsb, hfm, hsc, hcb, Option.map_some, Option.bind_some, Option.elim_some,
      ↓reduceIte] at h
    cases hst : sv.pakeStatus with
    | compromised => exact absurd hst hnc
    | interrupted | fresh =>
      simp only [beq_iff_eq] at h
      exact hne h.symm
  · obtain ⟨_, ⟨sv, hss, hsb_s, _⟩, _⟩ := hinv.blindTagCInv sid tagC hmem
    rcases Option.isSome_iff_exists.mp hsb_s with ⟨b₀, hsb⟩
    dsimp only [buildMidState]
    simp only [hss, hsb, hfmF, Bool.false_eq_true, ↓reduceIte, Function.update_self,
      Option.map_some, Option.bind_some]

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
  have hbound := add_le_add (add_le_add (add_le_add
    (g2Relate_roColl_prob_le outLen keyLen kcLen κ C g hinv hnc)
    (g2Relate_blindHit_prob_le outLen keyLen kcLen κ C g hinv hnb))
    (g2Relate_tagSHit_prob_le outLen keyLen kcLen κ C g hinv hnt))
    (g2Relate_tagCHit_prob_le outLen keyLen kcLen κ C g hinv hnt)
  refine le_trans ?_ hbound
  refine toOuterMeasure_union4_le _ fun m ⟨hbad, hsupp⟩ => ?_
  supp_cases hsupp [g2Relate]
  dsimp only [Set.mem_ofPred_eq] at hbad
  rw [buildMidState_bad_eq C g hinv _ _, hns] at hbad
  simp only [Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hbad
  rcases hbad with (((h1 | h2) | h3) | h4)
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr h4)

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
    good {x | x.2.bad = true} defErr fun ⟨v, g'⟩ hsupp hgood => by
    rcases hgood with ⟨hns, hnc, hnb, hnt⟩
    have hinv' : GhostInv C g' := ProbOracleComp.runWith_invariant
      (ghostStep saltLen outLen keyLen kcLen κ C) (fun g => g.saltBad = false → GhostInv C g)
      (ghostStep_preserves_goodInv saltLen outLen keyLen kcLen κ C) prog ghostInit
      (fun _ => ghostInv_init C) v g' hsupp hns
    have hmeas : ∀ (m : GhostState → ℕ), m ghostInit = 0 →
        (∀ q g a st, (a, st) ∈ (ghostStep saltLen outLen keyLen kcLen κ C q g).support →
          m st ≤ m g + 1) → m g' ≤ qZ := fun m h0 hst => by
      simpa only [h0, zero_add] using
        ProbOracleComp.IsCostBounded.measure_runWith_le hq
          (ghostStep saltLen outLen keyLen kcLen κ C) m hst hsupp
    have hroSz : ghostROSize g' ≤ qZ := hmeas ghostROSize rfl fun q g a st hm =>
      (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a st hm).roLe
    have hbgSz : g'.blindGuesses.length ≤ qZ :=
      hmeas (fun g => g.blindGuesses.length) rfl fun q g a st hm =>
        (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a st hm).bgLe
    have htagSz : ghostTagSize g' ≤ qZ := hmeas ghostTagSize rfl fun q g a st hm =>
      (ghostStep_support_props saltLen outLen keyLen kcLen κ C q g a st hm).tagLe
    rw [PMF.toOuterMeasure_map_apply]
    refine (g2Relate_bad_prob_le_of_good outLen keyLen kcLen κ C g' hinv' hns hnc hnb hnt).trans ?_
    have hch : (ghostROSize g').choose 2 ≤ qZ.choose 2 := Nat.choose_le_choose 2 hroSz
    have hts : g'.blindTagS.length ≤ qZ := (Nat.le_add_right _ _).trans htagSz
    have htc : g'.blindTagC.length ≤ qZ := (Nat.le_add_left _ _).trans htagSz
    dsimp only [defErr]
    gcongr
  have hcompl : runG2.toOuterMeasure goodᶜ ≤
      runG2.toOuterMeasure {x | x.2.saltBad = true} +
      runG2.toOuterMeasure {x | x.2.eagerROColl = true} +
      runG2.toOuterMeasure {x | x.2.eagerBlindHit = true} +
      runG2.toOuterMeasure {x | x.2.eagerTagHit = true} :=
    toOuterMeasure_union4_le runG2 fun x hx => by
      by_contra hnot
      apply hx
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
      exact ⟨Bool.eq_false_iff.mpr hnot.1.1, Bool.eq_false_iff.mpr hnot.1.2,
        Bool.eq_false_iff.mpr hnot.2.1, Bool.eq_false_iff.mpr hnot.2.2⟩
  refine hfail.trans ((add_le_add hcompl le_rfl).trans ?_)
  have hs := g2_saltBad_prob_le saltLen outLen keyLen kcLen κ C prog hq
  have hc := g2_eagerROColl_prob_le saltLen outLen keyLen kcLen κ C prog hq
  have hb := g2_eagerBlindHit_prob_le saltLen outLen keyLen kcLen κ C prog hq
  have ht := g2_eagerTagHit_prob_le saltLen outLen keyLen kcLen κ C prog hq
  calc _ ≤ (((qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ saltLen κ) +
              (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ)) +
              (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ)) +
              (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) + defErr :=
        add_le_add (add_le_add (add_le_add (add_le_add hs hc) hb) ht) le_rfl
    _ = _ := by
        dsimp only [defErr]
        push_cast
        ring

private theorem ofNNReal_pakeToApakeLocalDummyError (saltLen outLen kcLen : ℕ → ℕ)
    (qZ κ : ℕ) :
    ((pakeToApakeLocalDummyError saltLen outLen kcLen qZ κ : ℝ≥0) : ℝ≥0∞) =
      ((3 * qZ.choose 2 : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ saltLen κ) +
      ((3 * qZ.choose 2 + qZ : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) +
      ((qZ.choose 2 + 2 * qZ : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ) := by
  dsimp only [pakeToApakeLocalDummyError]
  have hdiv : ∀ (m n : ℕ), ((((m : ℝ≥0) / (2 : ℝ≥0) ^ n) : ℝ≥0) : ℝ≥0∞) =
      (m : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := fun m n => by
    rw [ENNReal.coe_div (pow_ne_zero n (by norm_num : (2 : ℝ≥0) ≠ 0)), div_eq_mul_inv, one_div]
    simp [ENNReal.coe_pow]
  simp only [ENNReal.coe_add, hdiv]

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
  have hreal : (exec (pakeToApakeStaticProtocol saltLen outLen keyLen kcLen)
      (dummyAdversary 2 (RoutedNetQ 2 APAKEInput PAKEtoAPAKELocalNetQ)
        (RoutedNetR (APAKEOutput (List Bool)) PAKEtoAPAKELocalNetR)) C Z κ z).eval =
      (ProbOracleComp.runWith (midStep true saltLen outLen keyLen kcLen κ C)
        (Z κ z) midInit).map Prod.fst := by
    change (exec (composeHetFamily (pakeToApakeLocalHybrid false saltLen)
      (pakeToApakeSubProtocols outLen keyLen kcLen)) _ C Z κ z).eval = _
    rw [eval_exec_pakeToApakeLocal_eq_runWith false, eval_realLocal_eq_g0]
  have hideal : (exec (fapakeStaticUniform keyLen).toProtocol
      (pakeToApakeSim saltLen outLen keyLen kcLen) C Z κ z).eval =
      (ProbOracleComp.runWith (idealEagerStep saltLen outLen keyLen kcLen κ C)
        (Z κ z) eagerIdealInit).map Prod.fst := by
    change (exec (selectFapake false keyLen).toProtocol _ C Z κ z).eval = _
    rw [eval_exec_fapake_sim_eq_runWith false, eval_idealLocal_eq_idealEager]
  rw [hreal, hideal]
  have h01 := closeTo_g0_g1 saltLen outLen keyLen kcLen C Z κ z
  have h12 := closeTo_g1_idealEager saltLen outLen keyLen kcLen C Z κ z
  refine (h01.trans h12).mono ?_
  have hbad1 := g1_bad_le_g2 saltLen outLen keyLen kcLen C Z κ z
  have hbad2 := g2_relate_bad_prob_le saltLen outLen keyLen kcLen κ C (Z κ z) hq
  have hsalt := g2_saltBad_prob_le saltLen outLen keyLen kcLen κ C (Z κ z) hq
  rw [ofNNReal_pakeToApakeLocalDummyError]
  calc _ ≤ (((qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ saltLen κ) +
              ((3 * qZ.choose 2 + qZ : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ outLen κ) +
              ((qZ.choose 2 + 2 * qZ : ℕ) : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ kcLen κ)) +
              (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ saltLen κ)) +
              (qZ.choose 2 : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ saltLen κ) :=
        add_le_add (hbad1.trans (add_le_add hbad2 hsalt)) hsalt
    _ = _ := by
        push_cast
        ring

end Cslib.Crypto.Protocols.UC.PAKEtoAPAKE
