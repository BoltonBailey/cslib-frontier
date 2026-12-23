/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Protocols.MPC.CDS.Concrete
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.DesignsConcrete
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Shamir
import CslibFrontier.Probability.PMF.Coin
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Usability Tests for Secret-Sharing Designs and CDS

Temporary `module` usability client exercising the currently callerless
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Concrete`,
`CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.DesignsConcrete`, and
`CslibFrontier.Crypto.Protocols.MPC.CDS.Concrete` APIs together with `DistributionDesign.pullView`
(to be retired once downstream `#4088` / `#11047` library callers land; `0` non-`Init` public
imports, `0` user test exports).
-/

namespace CslibFrontierTests.Crypto.ConcreteSecretSharingDesigns

open Cslib
open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal ENNReal

/-! ### 1. `shareViewGame`, coin-query reduction lifting, and `shareViewGame_composeDesign_eq` -/

example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params : Shamir.Params (ZMod 5) (Fin 3) :=
      { threshold := 1
        threshold_lt_card := by decide
        point i := ((i.val + 1 : ℕ) : ZMod 5)
        point_injective := by decide
        point_nonzero := by decide }
    let assign := (ThresholdDesign.toTwoTwo (t' := 2) (n' := 3) (by decide) (by decide)).assign
    let S := shamirUniformAccessScheme params
    let P := PMF.uniformOfFintype (Shamir.Randomness params)
    let WithinCoinQueries {View : Type} (_κ : ℕ) (cap : ℕ) (D : ∀ _κ : ℕ, View → Game) : Prop :=
      ∃ prog : View → ProbComp Bool,
        (∀ v, (prog v).IsQueryBounded cap) ∧ ∀ k v, D k v = ProbComp.eval (prog v)
    let game := shareViewGame
      (fun _ k m (i : Fin 2) (j : assign i) => S.share k m j.val)
      (fun _ => P) (fun _ => {0}) (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
    let gameBase := accessSchemeViewGame (fun _ => S) (fun _ => P)
      (fun _ => ({0} : Finset (Fin 2)).biUnion assign)
      (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5))
    let D : ∀ _κ : ℕ, ((i : ({0} : Finset (Fin 2))) → (j : assign i.val) → ZMod 5) → Game :=
      fun _ v => ProbComp.eval do
        let coin ← ProbComp.unifFin 1
        return decide (coin.val = 0 && v ⟨0, by decide⟩ ⟨0, by decide⟩ == 0)
    WithinCoinQueries 0 1 D ∧
      Game.IndistinguishableWithin (game false) (game true) WithinCoinQueries (fun _ _ => 0) ∧
      game false D 0 = gameBase false (projectViewDistinguisher (Share' := fun _ _ => ZMod 5)
        (fun _ => assign) (fun _ => {0}) D) 0 := by
  intro params assign S P WithinCoinQueries game gameBase D
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hD : WithinCoinQueries 0 1 D :=
    ⟨fun v => do
        let coin ← ProbComp.unifFin 1
        return decide (coin.val = 0 && v ⟨0, by decide⟩ ⟨0, by decide⟩ == 0),
      fun _ => ((OracleComp.IsCostBounded.query (cost := fun _ => 1) 1).bind fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by decide : 1 + 0 ≤ 1),
      fun _ _ => rfl⟩
  have hbase : Game.IndistinguishableWithin (gameBase false) (gameBase true)
      WithinCoinQueries (fun _ _ => 0) :=
    accessSchemeView_indistinguishableWithin (fun _ => S) (fun _ => P)
      (fun _ => ({0} : Finset (Fin 2)).biUnion assign) (fun _ => Set.mem_singleton _)
      (fun _ => by
        rw [shamirUniformAccessScheme_access, Finset.singleton_biUnion,
          shamirAccessStructure_authorized_iff]
        simp [assign, ThresholdDesign.toTwoTwo_assign_zero, Shamir.authorized, params])
      (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)) WithinCoinQueries
  have hred : Game.IndistinguishableWithin (game false) (game true)
      WithinCoinQueries (fun _ _ => 0) := by
    simpa only [one_mul, add_zero, mul_zero] using
      hbase.of_reduction
        (projectViewDistinguisher (Share' := fun _ _ => ZMod 5) (fun _ => assign) (fun _ => {0}))
        (fun _ cap => cap + 1) (fun _ _ => 1) (fun _ _ => 0)
        (fun _ _ _ ⟨prog, hq, hEq⟩ =>
          ⟨fun v' => prog (DistributionDesign.projectView (Share' := fun _ => ZMod 5)
              assign {0} v'),
            fun v' => (hq _).mono (Nat.le_succ _),
            fun k v' => hEq k (DistributionDesign.projectView (Share' := fun _ => ZMod 5)
              assign {0} v')⟩)
        fun κ _ D' _ => by
          simp only [game, gameBase, accessSchemeViewGame, shareViewGame_composeDesign_eq,
            one_mul, add_zero]
          rfl
  exact ⟨hD, hred, shareViewGame_composeDesign_eq (fun _ => S.share) (fun _ => assign)
    (fun _ => P) (fun _ => {0}) (fun _ => (1 : ZMod 5)) (fun _ => (2 : ZMod 5)) false D 0⟩

/-! ### 2. Tight `3 / 5` statistical privacy via `PMF.coin` (`< 1 / 2` refuted) -/

example :
    let P : PMF Bool := PMF.coin ⟨1 / 5, by norm_num⟩
    let share : Bool → Bool → Fin 2 → Bool := fun k m i => if i = 0 then k else xor k m
    let WithinZeroCoin (_κ : ℕ) (_r : ℕ)
        (D : ∀ _κ : ℕ, ((i : ({1} : Finset (Fin 2))) → Bool) → Game) : Prop :=
      ∃ prog : ((i : ({1} : Finset (Fin 2))) → Bool) → ProbComp Bool,
        (∀ v, (prog v).IsQueryBounded 0) ∧ ∀ k v, D k v = ProbComp.eval (prog v)
    let D0 : ∀ _κ : ℕ, ((i : ({1} : Finset (Fin 2))) → Bool) → Game :=
      fun _ v => pure (decide (v ⟨1, by decide⟩ = false))
    let g := shareViewGame (fun _ => share) (fun _ => P) (fun _ => {1})
      (fun _ => false) (fun _ => true)
    Game.IndistinguishableWithin (g false) (g true) WithinZeroCoin (fun _ _ => 3 / 5) ∧
      Game.advantage (g false D0 0) (g true D0 0) = 3 / 5 ∧
      ¬ Game.IndistinguishableWithin (g false) (g true) WithinZeroCoin (fun _ _ => 1 / 2) := by
  intro P share WithinZeroCoin D0 g
  have hdistB : dist P (PMF.uniformOfFintype Bool) ≤ (3 / 10 : ℝ) := by
    rw [dist_eq, Fintype.sum_bool]
    simp only [P, PMF.coin_apply_toReal, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hstat : StatisticallyPrivate (AccessStructure.threshold (Fin 2) 2) {P} share (3 / 5) := by
    intro Q hQ s hs m₀ m₁
    rw [Set.mem_singleton_iff.mp hQ]
    rw [AccessStructure.threshold_authorized_iff] at hs
    by_cases h1 : (1 : Fin 2) ∈ s
    · obtain rfl : s = {1} :=
        (by decide : ∀ t : Finset (Fin 2), ¬2 ≤ t.card → (1 : Fin 2) ∈ t → t = {1}) s hs h1
      have hu : AccessStructure.viewDistOf (PMF.uniformOfFintype Bool) share {1} m₀ =
          AccessStructure.viewDistOf (PMF.uniformOfFintype Bool) share {1} m₁ := by
        ext v
        simp only [AccessStructure.viewDistOf, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
          share, funext_iff, Subtype.forall, Finset.mem_singleton]
        cases m₀ <;> cases m₁ <;> simp [add_comm]
      have h2 : dist (AccessStructure.viewDistOf (PMF.uniformOfFintype Bool) share {1} m₀)
          (AccessStructure.viewDistOf P share {1} m₁) ≤ (3 / 10 : ℝ) := by
        rw [hu, dist_comm]
        exact (dist_map_le _ _ _).trans hdistB
      exact ((dist_triangle _ _ _).trans
        (add_le_add ((dist_map_le _ _ _).trans hdistB) h2)).trans (by norm_num)
    · have h0 : (fun k (i : s) => share k m₀ i.val) = fun k i => share k m₁ i.val :=
        funext fun _ => funext fun ⟨i, hi⟩ => match i with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => absurd hi h1
      change dist _ _ ≤ (3 / 5 : ℝ≥0)
      simp [AccessStructure.viewDistOf, h0]
      norm_num
  have hup := statisticallyPrivate_indistinguishableWithin (fun _ => hstat) (fun _ => P)
    (fun _ => Set.mem_singleton _) (fun _ => {1}) (fun _ => by
      rw [AccessStructure.threshold_authorized_iff]
      decide)
    (fun _ => false) (fun _ => true) WithinZeroCoin
  have hD0 : WithinZeroCoin 0 0 D0 := ⟨fun v => pure (decide (v ⟨1, by decide⟩ = false)),
    fun _ => OracleComp.IsCostBounded.pure _ 0, fun _ _ => rfl⟩
  have hprob (b : Bool) : g b D0 0 true = if b then (1 : ℝ≥0∞) / 5 else 4 / 5 := by
    have h45 : ENNReal.ofReal ((1 : ℝ) - 5⁻¹) = 4 / 5 :=
      (congrArg ENNReal.ofReal (by norm_num : (1 : ℝ) - 5⁻¹ = 4 / 5)).trans
        ((ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 5)).trans (by norm_num))
    have h15 : ENNReal.ofReal (5⁻¹ : ℝ) = 1 / 5 :=
      (ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 5)).trans (by norm_num)
    cases b <;> simp [g, shareViewGame, AccessStructure.viewDistOf, PMF.bind_map, PMF.bind_apply,
      D0, share, P, PMF.coin_apply, h45, h15]
  have hadv : Game.advantage (g false D0 0) (g true D0 0) = 3 / 5 := by
    rw [Game.advantage, Game.succProbability, Game.succProbability, hprob false, hprob true,
      NNReal.nnDist_eq]
    have hle : (1 : ℝ≥0) / 5 ≤ 4 / 5 := NNReal.coe_le_coe.mp (by norm_num)
    norm_num [Bool.false_eq_true, ↓reduceIte, ENNReal.toNNReal_div, ENNReal.toNNReal_inv,
      ENNReal.toNNReal_ofNat]
    rw [tsub_eq_zero_of_le hle, max_eq_left zero_le]
    exact NNReal.coe_injective ((NNReal.coe_sub hle).trans (by norm_num))
  exact ⟨hup, hadv, Game.IndistinguishableWithin.not_of_lt 0 0 D0 hD0
    (lt_of_lt_of_eq (by norm_num) hadv.symm)⟩

/-! ### 3. Tight `1 / 5` guessing witness and `= 1` authorized prediction -/

example :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let params : Shamir.Params (ZMod 5) (Fin 3) :=
      { threshold := 1
        threshold_lt_card := by decide
        point i := ((i.val + 1 : ℕ) : ZMod 5)
        point_injective := by decide
        point_nonzero := by decide }
    let d := ThresholdDesign.toTwoTwo (t' := 2) (n' := 3) (by decide) (by decide)
    let S := shamirUniformAccessScheme params
    let WithinConstOrAffineGuess (_κ : ℕ) (c : ZMod 5)
        (guess : ∀ _κ : ℕ,
          ((i : ({1} : Finset (Fin 2))) → (j : d.assign i.val) → ZMod 5) →
            ProbComp (ZMod 5)) : Prop :=
      ∃ b : ZMod 5, ∀ k v,
        guess k v = pure (b + c * (v ⟨1, by decide⟩ ⟨1, by simp [d]⟩))
    let game := accessSchemePredictGame (fun _ => S.composeDesign d)
      (fun _ => PMF.uniformOfFintype (Shamir.Randomness params)) (fun _ => {1})
    Game.SuccWithin game WithinConstOrAffineGuess (fun _ _ => (5 : ℝ≥0)⁻¹) ∧
      ¬ Game.SuccWithin game WithinConstOrAffineGuess (fun _ _ => (6 : ℝ≥0)⁻¹) ∧
      Game.succProbability
        (accessSchemePredictGame (fun _ => S.composeDesign d)
          (fun _ => PMF.uniformOfFintype (Shamir.Randomness params))
          (fun _ => {0, 1})
          (fun _ v => pure ((S.composeDesign d).reconstruct {0, 1} v)) 0) = 1 := by
  intro params d S WithinConstOrAffineGuess game
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let guess3 : ∀ _κ : ℕ, ((i : ({1} : Finset (Fin 2))) → (j : d.assign i.val) → ZMod 5) →
      ProbComp (ZMod 5) := fun _ _ => pure 3
  have hP : PMF.uniformOfFintype (Shamir.Randomness params) ∈ (S.composeDesign d).sources := by
    change PMF.uniformOfFintype (Shamir.Randomness params) ∈ ({_} : Set _)
    exact Set.mem_singleton _
  have hs : ¬ (S.composeDesign d).access.authorized {1} := by
    change ¬ (AccessStructure.threshold (Fin 2) 2).authorized {1}
    decide
  have hup := accessSchemePredict_succWithin (fun _ => S.composeDesign d)
    (fun _ => PMF.uniformOfFintype (Shamir.Randomness params)) (fun _ => {1})
    (fun _ => hP) (fun _ => hs) WithinConstOrAffineGuess
  have hg3 : WithinConstOrAffineGuess 0 0 guess3 := ⟨3, fun _ _ => by simp [guess3]⟩
  have hprob : Game.succProbability (game guess3 0) = (5 : ℝ≥0)⁻¹ := by
    simp [game, accessSchemePredictGame, guess3, Game.succProbability, ZMod.card,
      ENNReal.toNNReal_ofNat, ProbComp.eval_pure, PMF.pure_map]
  have hauth : (S.composeDesign d).access.authorized {0, 1} := by
    change (AccessStructure.threshold (Fin 2) 2).authorized {0, 1}
    decide
  have hrec := succProbability_accessSchemePredictGame_authorized (fun _ => S.composeDesign d)
    (fun _ => PMF.uniformOfFintype (Shamir.Randomness params)) (fun _ => {0, 1}) 0
    (fun _ v => pure ((S.composeDesign d).reconstruct {0, 1} v)) (fun _ => rfl) hauth
  refine ⟨hup, Game.SuccWithin.not_of_lt 0 0 guess3 hg3 ?_, hrec⟩
  rw [hprob]
  norm_num

/-! ### 4. Symmetric `Or.inl` and `Or.inr` branches of `threshold_two_two_candidate_separation` -/

example :
    let assignConst : Fin 3 → Finset (Fin 2) := fun _ => {0}
    let S := additiveUniformAccessScheme 1 (ZMod 5)
    let P := PMF.uniformOfFintype (Fin 1 → ZMod 5)
    let WithinZeroCoin (s : Finset (Fin 3)) (_κ _cap : ℕ)
        (D : ∀ _κ, ((i : s) → (j : assignConst i.val) → ZMod 5) → Game) : Prop :=
      ∃ prog : ((i : s) → (j : assignConst i.val) → ZMod 5) → ProbComp Bool,
        (∀ v, (prog v).IsQueryBounded 0) ∧ ∀ k v, D k v = ProbComp.eval (prog v)
    ∃ s : Finset (Fin 3), s.card = 2 ∧
      Game.IndistinguishableWithin
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignConst i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false)
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignConst i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) true)
        (WithinZeroCoin s) (fun _ _ => 0) ∧
      ∀ rec : ((i : s) → (j : assignConst i.val) → ZMod 5) → ZMod 5,
        ¬ ((∀ k ∈ P.support,
              rec (fun (i : s) (j : assignConst i.val) => S.share k 1 j.val) = 1) ∧
            (∀ k ∈ P.support,
              rec (fun (i : s) (j : assignConst i.val) => S.share k 4 j.val) = 4)) := by
  intro assignConst S P WithinZeroCoin
  have hacc : S.access = AccessStructure.threshold (Fin 2) 2 :=
    additiveUniformAccessScheme_access 1 (ZMod 5)
  have hsep := threshold_two_two_candidate_separation (t := 2) (n := 3) (by decide) (by decide)
    (by decide) assignConst S hacc P (Set.mem_singleton _)
    (by decide : (1 : ZMod 5) ≠ 4) WithinZeroCoin
  refine hsep.resolve_left ?_
  rintro ⟨s, _, hadv⟩
  have h0 := hadv 0
  let D : ∀ _κ : ℕ, ((i : s) → (j : assignConst i.val) → ZMod 5) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher
      (fun w => S.reconstruct (s.biUnion assignConst)
        (DistributionDesign.pullView (Share' := fun _ => ZMod 5) assignConst s w)) (4 : ZMod 5) v)
  rw [shareViewGame_composeDesign_eq (fun _ => S.share) (fun _ => assignConst) (fun _ => P)
      (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false D 0,
    shareViewGame_composeDesign_eq (fun _ => S.share) (fun _ => assignConst) (fun _ => P)
      (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) true D 0] at h0
  have hunauth : ¬ S.access.authorized (s.biUnion assignConst) := by
    rw [hacc, AccessStructure.threshold_authorized_iff]
    have hcard := Finset.card_le_card
      (Finset.biUnion_subset.mpr fun _ _ => Finset.Subset.rfl : s.biUnion assignConst ⊆ {0})
    simp only [Finset.card_singleton] at hcard
    omega
  simp only [shareViewGame, Bool.false_eq_true, ↓reduceIte,
    S.view_indist P (Set.mem_singleton _) (s.biUnion assignConst) hunauth 1 4,
    Game.advantage_self] at h0
  exact zero_ne_one h0

example :
    let assignFull : Fin 3 → Finset (Fin 2) := fun _ => {0, 1}
    let S := additiveUniformAccessScheme 1 (ZMod 5)
    let P := PMF.uniformOfFintype (Fin 1 → ZMod 5)
    let WithinZeroCoin (s : Finset (Fin 3)) (_κ _cap : ℕ)
        (D : ∀ _κ, ((i : s) → (j : assignFull i.val) → ZMod 5) → Game) : Prop :=
      ∃ prog : ((i : s) → (j : assignFull i.val) → ZMod 5) → ProbComp Bool,
        (∀ v, (prog v).IsQueryBounded 0) ∧ ∀ k v, D k v = ProbComp.eval (prog v)
    ∃ s : Finset (Fin 3), s.card = 1 ∧
      ¬ Game.IndistinguishableWithin
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) false)
        (shareViewGame (fun _ k m (i : Fin 3) (j : assignFull i) => S.share k m j.val)
          (fun _ => P) (fun _ => s) (fun _ => (1 : ZMod 5)) (fun _ => (4 : ZMod 5)) true)
        (WithinZeroCoin s) (fun _ _ => 3 / 4) := by
  intro assignFull S P WithinZeroCoin
  have hacc : S.access = AccessStructure.threshold (Fin 2) 2 :=
    additiveUniformAccessScheme_access 1 (ZMod 5)
  have hsep := threshold_two_two_candidate_separation (t := 2) (n := 3) (by decide) (by decide)
    (by decide) assignFull S hacc P (Set.mem_singleton _)
    (by decide : (1 : ZMod 5) ≠ 4) WithinZeroCoin
  obtain ⟨s, hs, hadv⟩ := hsep.resolve_right (by
    rintro ⟨s, hs, _, hnorec⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hauth : S.access.authorized (s.biUnion assignFull) := by
      rw [hacc, AccessStructure.threshold_authorized_iff]
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ s.biUnion assignFull :=
        Finset.subset_biUnion_of_mem assignFull hi₀
      simpa using Finset.card_le_card hsub
    exact hnorec (fun v => S.reconstruct (s.biUnion assignFull)
        (DistributionDesign.pullView (Share' := fun _ => ZMod 5) assignFull s v))
      ⟨fun k _ => S.reconstruct_view_eq_secret k 1 hauth,
        fun k _ => S.reconstruct_view_eq_secret k 4 hauth⟩)
  let recOf : ((i : s) → (j : assignFull i.val) → ZMod 5) → ZMod 5 := fun v =>
    S.reconstruct (s.biUnion assignFull)
      (DistributionDesign.pullView (Share' := fun _ => ZMod 5) assignFull s v)
  let D : ∀ _κ : ℕ, ((i : s) → (j : assignFull i.val) → ZMod 5) → Game := fun _ v =>
    ProbComp.eval (accessSchemeReconstructDistinguisher recOf (4 : ZMod 5) v)
  have hD : WithinZeroCoin s 0 0 D :=
    ⟨fun v => accessSchemeReconstructDistinguisher recOf (4 : ZMod 5) v,
      fun _ => OracleComp.IsCostBounded.pure _ 0, fun _ _ => rfl⟩
  refine ⟨s, hs, Game.IndistinguishableWithin.not_of_lt 0 0 D hD ?_⟩
  rw [hadv 0]
  norm_num

section CDSTests

open Cslib.Crypto.Protocols.MPC

/-! Concrete statistical correctness and privacy perturbation (`withRandDist`,
`isApproxCorrect_withRandDist`, `cdsCorrectError_succWithin`,
`isStatisticallyPrivate_withRandDist`, and
`cdsMsg_indistinguishableWithin_of_isStatisticallyPrivate`) using `1 / 8`-close coin randomness. -/
example :
    let Q : PMF Bool := PMF.coin ⟨5 / 8, by norm_num⟩
    let exactEq : CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Bool Bool :=
      { randDist := PMF.uniformOfFintype Bool
        enc := fun i b s r =>
          if i = 0 then (if b then xor s r else r) else (if b then r else xor s r)
        dec := fun _ m => xor (m 0) (m 1) }
    let xorCDS : CDSScheme Unit (fun _ => Bool) (fun _ => Bool) Bool Bool :=
      { randDist := PMF.uniformOfFintype Bool
        enc := fun _ b s r => if b then xor s r else r
        dec := fun _ m => m () }
    Game.SuccWithin
        (cdsCorrectErrorGame (fun _ => exactEq.withRandDist Q) (fun _ x => x 0 = x 1))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0)) ∧
      Game.IndistinguishableWithin
        (cdsMsgGame (fun _ => xorCDS.withRandDist Q) (fun _ _ => false)
          (fun _ => false) (fun _ => true) false)
        (cdsMsgGame (fun _ => xorCDS.withRandDist Q) (fun _ _ => false)
          (fun _ => false) (fun _ => true) true)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) := by
  intro Q exactEq xorCDS
  have hQ : CloseTo Q (PMF.uniformOfFintype Bool) ((1 / 8 : ℝ≥0) : ℝ≥0∞) := fun event => by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype,
      Fintype.sum_bool, Fintype.sum_bool]
    have hcoeff : ((1 / 8 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    have hunif : ∀ b : Bool, PMF.uniformOfFintype Bool b = ENNReal.ofReal (1 / 2) := fun _ => by
      rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, one_div,
        ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    by_cases hf : false ∈ event <;> by_cases ht : true ∈ event <;>
      simp only [hf, ht, not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem,
        zero_add, add_zero, Q, PMF.coin_apply, Bool.false_eq_true, ↓reduceIte, hunif, hcoeff]
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    · exact zero_le
  have hcorr0 : exactEq.IsApproxCorrect (fun x => x 0 = x 1) 0 :=
    (exactEq.isCorrect_iff_isApproxCorrect_zero _).mp
      (CDSScheme.isCorrect_of_forall _ _ fun x hx s r => by
        have hx' : x 1 = x 0 := hx.symm
        cases h0 : x 0 <;>
          simp only [CDSScheme.msg, exactEq, h0, h0 ▸ hx', ↓reduceIte, Fin.isValue,
            one_ne_zero] <;>
          cases s <;> cases r <;> rfl)
  have hcorrQ : (exactEq.withRandDist Q).IsApproxCorrect (fun x => x 0 = x 1)
      ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
    simpa only [zero_add] using exactEq.isApproxCorrect_withRandDist hcorr0 hQ
  have hpriv0 : xorCDS.IsStatisticallyPrivate (fun x => x () = true) 0 :=
    (xorCDS.isPrivate_iff_isStatisticallyPrivate_zero _).mp fun x s s' hx => by
      have hx0 : x () = false := Bool.eq_false_iff.mpr hx
      refine congrArg xorCDS.randDist.map (funext fun r => funext fun i => ?_)
      simp only [CDSScheme.msg, xorCDS, hx0, Bool.false_eq_true, ↓reduceIte]
  have hprivQ : (xorCDS.withRandDist Q).IsStatisticallyPrivate (fun x => x () = true)
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    have hcoeff : (0 : ℝ≥0∞) + 2 * ((1 / 8 : ℝ≥0) : ℝ≥0∞) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      rw [zero_add]
      exact_mod_cast (by norm_num : (2 : ℝ≥0) * (1 / 8) = 1 / 4)
    exact hcoeff ▸ xorCDS.isStatisticallyPrivate_withRandDist hpriv0 hQ
  exact ⟨cdsCorrectError_succWithin (fun _ => exactEq.withRandDist Q) (fun _ x => x 0 = x 1)
      (δ := fun _ => (1 / 8 : ℝ≥0)) (fun _ => hcorrQ) (fun (_ : ℕ) (_ : Unit) _ => True),
    cdsMsg_indistinguishableWithin_of_isStatisticallyPrivate
      (Resource := Unit) (fun _ => xorCDS.withRandDist Q) (fun _ x => x () = true)
      (ε := fun _ => (1 / 4 : ℝ≥0)) (fun _ => hprivQ)
      (x := fun _ _ => false) (fun _ h => Bool.false_ne_true h)
      (fun _ => false) (fun _ => true) (fun _ _ _ => True)⟩

/-! Concrete `cdsPredict_succWithin` bound on a 2-party equality CDS at `ε = 0`. -/
example :
    let exactEq : CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Bool Bool :=
      { randDist := PMF.uniformOfFintype Bool
        enc := fun i b s r =>
          if i = 0 then (if b then xor s r else r) else (if b then r else xor s r)
        dec := fun _ m => xor (m 0) (m 1) }
    Game.SuccWithin (cdsPredictGame (fun _ => exactEq) (fun _ => ![true, false]))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (Fintype.card Bool : ℝ≥0)⁻¹) := by
  intro exactEq
  let P : (Fin 2 → Bool) → Prop := fun x => x 0 = x 1
  have hpriv0 : exactEq.IsStatisticallyPrivate P 0 :=
    (exactEq.isPrivate_iff_isStatisticallyPrivate_zero P).mp fun x s s' hx => by
      cases h0 : x 0 <;> cases h1 : x 1
      · exact absurd (h0.trans h1.symm) hx
      · refine congrArg exactEq.randDist.map (funext fun r => funext fun i => ?_)
        fin_cases i <;> simp [CDSScheme.msg, exactEq, h0, h1]
      · have hmask (u : Bool) :
            exactEq.randDist.map (fun r => xor u r) = exactEq.randDist := by
          ext b
          simp only [exactEq, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
            PMF.uniformOfFintype_apply]
          cases u <;> cases b <;> simp
        have hmsg (u : Bool) : exactEq.msgDist x u =
            (exactEq.randDist.map (fun r => xor u r)).map (fun y _ => y) := by
          rw [CDSScheme.msgDist, PMF.map_comp]
          refine congrArg exactEq.randDist.map (funext fun r => funext fun i => ?_)
          fin_cases i <;> simp [CDSScheme.msg, exactEq, h0, h1]
        rw [hmsg s, hmsg s', hmask s, hmask s']
      · exact absurd (h0.trans h1.symm) hx
  simpa only [add_zero] using
    cdsPredict_succWithin (Resource := Unit) (fun _ => exactEq)
      (fun _ => P) (ε := fun _ => 0) (fun _ => hpriv0)
      (x := fun _ => ![true, false]) (fun _ => by decide) (fun _ _ _ => True)

/-! Tight `1 / 4 = 2 * (1 / 8)` distinguishing separation on `exactEq.withRandDist Q`
(`¬ Game.IndistinguishableWithin ... (1 / 8)` via `Game.IndistinguishableWithin.not_of_lt`). -/
example :
    let Q : PMF Bool := PMF.coin ⟨5 / 8, by norm_num⟩
    let exactEq : CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Bool Bool :=
      { randDist := PMF.uniformOfFintype Bool
        enc := fun i b s r =>
          if i = 0 then (if b then xor s r else r) else (if b then r else xor s r)
        dec := fun _ m => xor (m 0) (m 1) }
    ¬ Game.IndistinguishableWithin
      (cdsMsgGame (fun _ => exactEq.withRandDist Q) (fun _ => ![true, false])
        (fun _ => false) (fun _ => true) false)
      (cdsMsgGame (fun _ => exactEq.withRandDist Q) (fun _ => ![true, false])
        (fun _ => false) (fun _ => true) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0)) := by
  intro Q exactEq
  let D : ∀ _n : ℕ, (Fin 2 → Bool) → Game := fun _ m => PMF.pure (decide (m 0 = false))
  refine Game.IndistinguishableWithin.not_of_lt 0 () D trivial ?_
  have hg0 : Game.succProbability (cdsMsgGame (fun _ => exactEq.withRandDist Q)
      (fun _ => ![true, false]) (fun _ => false) (fun _ => true) false D 0) = 3 / 8 := by
    rw [Game.succProbability, cdsMsgGame]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [CDSScheme.msgDist, CDSScheme.withRandDist, PMF.bind_map]
    have hcomp : (D 0 ∘ (exactEq.withRandDist Q).msg ![true, false] false) =
        PMF.pure ∘ fun r => !r := funext fun r => by cases r <;> rfl
    change (((exactEq.withRandDist Q).randDist.bind
        (D 0 ∘ (exactEq.withRandDist Q).msg ![true, false] false)) true).toNNReal =
      3 / 8
    rw [hcomp, PMF.bind_pure_comp]
    dsimp only [CDSScheme.withRandDist, Q]
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.coin_apply, Bool.not_false, Bool.not_true, Bool.true_eq_false, ↓reduceIte,
      zero_add]
    have hcast : ENNReal.ofReal (1 - 5 / 8) = ((3 / 8 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      norm_num
    rw [show (1 : ℝ) - (⟨5 / 8, by norm_num⟩ : unitInterval) = 1 - 5 / 8 from rfl, hcast]
    rfl
  have hg1 : Game.succProbability (cdsMsgGame (fun _ => exactEq.withRandDist Q)
      (fun _ => ![true, false]) (fun _ => false) (fun _ => true) true D 0) = 5 / 8 := by
    rw [Game.succProbability, cdsMsgGame]
    simp only [↓reduceIte]
    rw [CDSScheme.msgDist, CDSScheme.withRandDist, PMF.bind_map]
    have hcomp : (D 0 ∘ (exactEq.withRandDist Q).msg ![true, false] true) =
        PMF.pure ∘ fun r => r := funext fun r => by cases r <;> rfl
    change (((exactEq.withRandDist Q).randDist.bind
        (D 0 ∘ (exactEq.withRandDist Q).msg ![true, false] true)) true).toNNReal =
      5 / 8
    rw [hcomp, PMF.bind_pure_comp]
    dsimp only [CDSScheme.withRandDist, Q]
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [PMF.coin_apply, Bool.true_eq_false, ↓reduceIte]
    have hcast : ENNReal.ofReal (5 / 8 : ℝ) = ((5 / 8 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    rw [add_zero, hcast]
    rfl
  have hsub := Game.tsub_le_advantage_of_le (le_of_eq hg1.symm) (le_of_eq hg0)
  rw [Game.advantage_comm] at hsub
  have hq : (5 / 8 : ℝ≥0) - 3 / 8 = 1 / 4 := tsub_eq_of_eq_add (by norm_num)
  rw [hq] at hsub
  exact lt_of_lt_of_le (by norm_num) hsub

/-! Positive-`δ = 1 / 8` `cds_of_psm_bool_statistical` lift and tight `cdsCorrectErrorGame`
lower-bound check (`¬ Game.SuccWithin ... (1 / 16)`). -/
example :
    let psm : PSMScheme Unit (fun _ => Bool × Bool) (fun _ => Bool) Bool Bool :=
      { randDist := PMF.coin ⟨1 / 8, by norm_num⟩
        enc := fun _ xs r => xor (xs.1 && xs.2) r
        dec := fun m => m () }
    Game.SuccWithin (cdsCorrectErrorGame (fun _ => cdsOfPSMBool psm) (fun _ x => x () = true))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 8 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (cdsCorrectErrorGame (fun _ => cdsOfPSMBool psm) (fun _ x => x () = true))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 16 : ℝ≥0)) := by
  intro psm
  have hpsm_corr : psm.IsApproxCorrect (fun xs => (xs ()).1 && (xs ()).2) ((1 / 8 : ℝ≥0) : ℝ≥0∞) :=
    fun xs => by
      rw [closeTo_pure_iff, PSMScheme.outDist, PSMScheme.msgDist, PMF.map_comp,
        PMF.toOuterMeasure_map_apply]
      have hpre : (psm.dec ∘ psm.msg xs) ⁻¹' {((xs ()).1 && (xs ()).2)}ᶜ = {true} := by
        ext r
        simp only [Set.mem_preimage, Function.comp_apply, PSMScheme.msg, psm,
          Set.mem_compl_singleton_iff, Set.mem_singleton_iff]
        cases (xs ()).1 && (xs ()).2 <;> cases r <;> decide
      have hcoeff : ((1 / 8 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 8) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        push_cast
        rfl
      rw [hpre, PMF.toOuterMeasure_apply_singleton, hcoeff]
      simp [psm, PMF.coin_apply]
  have hpsm_priv : psm.IsStatisticallyPrivate (fun xs => (xs ()).1 && (xs ()).2) 0 :=
    ⟨fun b => (PMF.coin ⟨1 / 8, by norm_num⟩).map (fun r _ => xor b r), fun _ => CloseTo.refl _⟩
  have hcds_psm := cds_of_psm_bool_statistical psm (fun x => x ()) () hpsm_corr hpsm_priv
  refine ⟨cdsCorrectError_succWithin (fun _ => cdsOfPSMBool psm)
    (fun _ x => x () = true) (fun _ => hcds_psm.1) (fun (_ : ℕ) (_ : Unit) _ => True), ?_⟩
  let A_err : ∀ _n : ℕ, ProbComp ({x : Unit → Bool // x () = true} × Bool) :=
    fun _ => pure (⟨fun _ => true, rfl⟩, true)
  refine Game.SuccWithin.not_of_lt 0 () A_err trivial ?_
  have hsucc : Game.succProbability
      (cdsCorrectErrorGame (fun _ => cdsOfPSMBool psm) (fun _ x => x () = true) A_err 0) =
      1 / 8 := by
    rw [Game.succProbability, cdsCorrectErrorGame]
    dsimp only [A_err]
    rw [ProbComp.eval_pure, PMF.pure_bind, CDSScheme.msgDist, PMF.map_comp, PMF.map_apply,
      tsum_fintype, Fintype.sum_bool]
    dsimp only [cdsOfPSMBool, psm]
    simp only [Function.comp_def, CDSScheme.msg, PMF.coin_apply, Bool.true_and, Bool.true_bne,
      Bool.not_false, Bool.not_true]
    rw [show decide (false ≠ true) = true by decide,
      show decide (true ≠ true) = false by decide]
    simp only [Bool.true_eq_false, ↓reduceIte, add_zero]
    have hcast : ENNReal.ofReal (1 / 8 : ℝ) = ((1 / 8 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    rw [hcast]
    rfl
  rw [hsucc]
  norm_num

/-! Forward concrete `cdsOfAccessScheme` privacy & prediction transfers on
`additiveUniformAccessScheme 1 (ZMod 2)` (allowed vs `1 / 4`-close off-source key distributions,
yielding `2 * (1 / 4) = 1 / 2`-statistical privacy). -/
example :
    let scheme := additiveUniformAccessScheme 1 (ZMod 2)
    let P : PMF (Fin 1 → ZMod 2) := PMF.uniformOfFintype _
    let Q : PMF (Fin 1 → ZMod 2) :=
      (PMF.coin ⟨1 / 4, by norm_num⟩).bind fun b => if b then PMF.pure 0 else P
    Game.IndistinguishableWithin
        (cdsMsgGame (fun _ => cdsOfAccessScheme scheme P) (fun _ => ![true, false])
          (fun _ => 0) (fun _ => 1) false)
        (cdsMsgGame (fun _ => cdsOfAccessScheme scheme P) (fun _ => ![true, false])
          (fun _ => 0) (fun _ => 1) true)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      Game.SuccWithin
        (cdsPredictGame (fun _ => cdsOfAccessScheme scheme P) (fun _ => ![true, false]))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (Fintype.card (ZMod 2) : ℝ≥0)⁻¹) ∧
      (cdsOfAccessScheme scheme Q).IsStatisticallyPrivate (accessPred scheme.access)
        (2 * ((1 / 4 : ℝ≥0) : ℝ≥0∞)) := by
  intro scheme P Q
  have hP : P ∈ scheme.sources := Set.mem_singleton _
  have hunauth : ∀ _n : ℕ, ¬ accessPred scheme.access ![true, false] := fun _ hauth => by
    rw [accessPred, additiveUniformAccessScheme_access, additiveAccessStructure,
      AccessStructure.threshold] at hauth
    revert hauth
    decide
  have hQ : CloseTo Q P ((1 / 4 : ℝ≥0) : ℝ≥0∞) := fun event => by
    have hcoeff : ((1 / 4 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 4) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    have hpt (a : Fin 1 → ZMod 2) :
        Q a ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) * (PMF.pure 0 a) + P a := by
      simp only [Q, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true, PMF.coin_apply, hcoeff]
      exact add_le_add le_rfl (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr (by norm_num)))
    rw [add_comm, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    have hpure_le :
        (∑' a, event.indicator (fun a => ((1 / 4 : ℝ≥0) : ℝ≥0∞) * PMF.pure 0 a) a) ≤
          ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
      calc ∑' a, event.indicator (fun a => ((1 / 4 : ℝ≥0) : ℝ≥0∞) * PMF.pure 0 a) a
          = ((1 / 4 : ℝ≥0) : ℝ≥0∞) * ∑' a, event.indicator (PMF.pure 0) a := by
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun a => ?_
              by_cases ha : a ∈ event <;> simp [ha]
        _ ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) * 1 :=
            mul_le_mul_right ((tsum_le_tsum fun a => by
              by_cases ha : a ∈ event <;> simp [ha]).trans_eq
              (PMF.pure (0 : Fin 1 → ZMod 2)).tsum_coe) _
        _ = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := mul_one _
    calc ∑' a, event.indicator Q a
        ≤ ∑' a, (event.indicator (fun a => ((1 / 4 : ℝ≥0) : ℝ≥0∞) * PMF.pure 0 a) a +
            event.indicator P a) := tsum_le_tsum fun a => by
              by_cases ha : a ∈ event
              · simpa only [Set.indicator_of_mem ha] using hpt a
              · simp [ha]
      _ = (∑' a, event.indicator (fun a => ((1 / 4 : ℝ≥0) : ℝ≥0∞) * PMF.pure 0 a) a) +
            ∑' a, event.indicator P a := tsum_add
      _ ≤ ((1 / 4 : ℝ≥0) : ℝ≥0∞) + ∑' a, event.indicator P a :=
          add_le_add hpure_le le_rfl
  have hfwd_msg := cdsOfAccessScheme_indistinguishableWithin (Resource := Unit)
    (fun _ => scheme) (fun _ => P) (fun _ => hP) (fun _ => ![true, false])
    hunauth (fun _ => 0) (fun _ => 1) (fun _ _ _ => True)
  have hfwd_pred := cdsOfAccessScheme_predict_succWithin (Resource := Unit)
    (fun _ => scheme) (fun _ => P) (fun _ => hP) (fun _ => ![true, false])
    hunauth (fun _ _ _ => True)
  exact ⟨hfwd_msg, hfwd_pred, cdsOfAccessScheme_isStatisticallyPrivate_of_closeTo scheme hP hQ⟩

/-! Tight `= 1` authorized-input `cdsMsgGame` and `cdsPredictGame` lower bounds on
`cdsOfAccessScheme` via `advantage_cdsMsgGame_authorized_ge` and
`succProbability_cdsPredictGame_authorized_ge`. -/
example :
    let scheme := additiveUniformAccessScheme 1 (ZMod 2)
    let P : PMF (Fin 1 → ZMod 2) := PMF.uniformOfFintype _
    ¬ Game.IndistinguishableWithin
        (cdsMsgGame (fun _ => cdsOfAccessScheme scheme P) (fun _ => ![true, true])
          (fun _ => 0) (fun _ => 1) false)
        (cdsMsgGame (fun _ => cdsOfAccessScheme scheme P) (fun _ => ![true, true])
          (fun _ => 0) (fun _ => 1) true)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
      ¬ Game.SuccWithin
        (cdsPredictGame (fun _ => cdsOfAccessScheme scheme P) (fun _ => ![true, true]))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  intro scheme P
  have hcorr_zero : (cdsOfAccessScheme scheme P).IsApproxCorrect
      (accessPred scheme.access) ((0 : ℝ≥0) : ℝ≥0∞) :=
    ((cdsOfAccessScheme scheme P).isCorrect_iff_isApproxCorrect_zero _).mp
      (cdsOfAccessScheme_isCorrect scheme P)
  have hauth_all : accessPred scheme.access ![true, true] := by
    rw [accessPred, additiveUniformAccessScheme_access, additiveAccessStructure,
      AccessStructure.threshold]
    decide
  have hauth_ge := advantage_cdsMsgGame_authorized_ge
    (fun _ => cdsOfAccessScheme scheme P) (fun _ => accessPred scheme.access)
    (δ := fun _ => 0) 0 hcorr_zero
    (fun _ => ![true, true]) (fun _ => 0) (fun _ => 1) hauth_all (by decide)
    (fun _ m => ProbComp.eval
      (cdsDecodeDistinguisher (cdsOfAccessScheme scheme P) ![true, true] 1 m))
    (fun _ => rfl)
  have hnot_auth : ¬ Game.IndistinguishableWithin
      (cdsMsgGame (fun _ => cdsOfAccessScheme scheme P) (fun _ => ![true, true])
        (fun _ => 0) (fun _ => 1) false)
      (cdsMsgGame (fun _ => cdsOfAccessScheme scheme P) (fun _ => ![true, true])
        (fun _ => 0) (fun _ => 1) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
    refine Game.IndistinguishableWithin.not_of_lt 0 ()
      (fun _ m => ProbComp.eval
        (cdsDecodeDistinguisher (cdsOfAccessScheme scheme P) ![true, true] 1 m)) trivial ?_
    refine lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ≥0) < 1) ?_
    simpa only [mul_zero, tsub_zero] using hauth_ge
  have hpred_ge := succProbability_cdsPredictGame_authorized_ge
    (fun _ => cdsOfAccessScheme scheme P) (fun _ => accessPred scheme.access)
    (δ := fun _ => 0) 0 hcorr_zero
    (fun _ => ![true, true]) hauth_all
    (fun _ m => pure ((cdsOfAccessScheme scheme P).dec ![true, true] m))
    (fun _ => ProbComp.eval_pure _)
  have hnot_pred : ¬ Game.SuccWithin
      (cdsPredictGame (fun _ => cdsOfAccessScheme scheme P) (fun _ => ![true, true]))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
    refine Game.SuccWithin.not_of_lt 0 ()
      (fun _ m => pure ((cdsOfAccessScheme scheme P).dec ![true, true] m)) trivial ?_
    refine lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ≥0) < 1) ?_
    simpa only [tsub_zero] using hpred_ge
  exact ⟨hnot_auth, hnot_pred⟩

/-! Backward transfers (`accessSchemeView_indistinguishableWithin_of_cdsMsg` and
`accessSchemePredict_succWithin_of_cdsPredict`) on a silent 2-party `CDSScheme`. -/
example :
    ∃ (silentCDS : CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Option Bool) Bool Bool)
      (hsilent : ∀ i s r, silentCDS.enc i false s r = none)
      (hscorr : silentCDS.IsCorrect (accessPred (AccessStructure.all (Fin 2))))
      (hspriv : silentCDS.IsPrivate (accessPred (AccessStructure.all (Fin 2)))),
      Game.IndistinguishableWithin
          (accessSchemeViewGame
            (fun _ => accessSchemeOfCDS (AccessStructure.all (Fin 2)) silentCDS (fun _ => none)
              hsilent hscorr hspriv)
            (fun _ => restrictSupport silentCDS.randDist) (fun _ => {0})
            (fun _ => false) (fun _ => true) false)
          (accessSchemeViewGame
            (fun _ => accessSchemeOfCDS (AccessStructure.all (Fin 2)) silentCDS (fun _ => none)
              hsilent hscorr hspriv)
            (fun _ => restrictSupport silentCDS.randDist) (fun _ => {0})
            (fun _ => false) (fun _ => true) true)
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
        Game.SuccWithin
          (accessSchemePredictGame
            (fun _ => accessSchemeOfCDS (AccessStructure.all (Fin 2)) silentCDS (fun _ => none)
              hsilent hscorr hspriv)
            (fun _ => restrictSupport silentCDS.randDist) (fun _ => {0}))
          (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (Fintype.card Bool : ℝ≥0)⁻¹) := by
  let silentCDS : CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Option Bool) Bool Bool :=
    { randDist := PMF.uniformOfFintype Bool
      enc := fun i b s r => if b then some (if i = 0 then xor s r else r) else none
      dec := fun x m =>
        if x 0 && x 1 then xor ((m 0).getD false) ((m 1).getD false) else false }
  have hsilent : ∀ i s r, silentCDS.enc i false s r = none := fun _ _ _ => rfl
  have hscorr : silentCDS.IsCorrect (accessPred (AccessStructure.all (Fin 2))) :=
    CDSScheme.isCorrect_of_forall _ _ fun x hx s r => by
      have h0 : x 0 = true := (Finset.mem_filter.mp (hx 0)).2
      have h1 : x 1 = true := (Finset.mem_filter.mp (hx 1)).2
      simp [silentCDS, CDSScheme.msg, h0, h1]
  have hspriv : silentCDS.IsPrivate (accessPred (AccessStructure.all (Fin 2))) :=
      fun x s s' hx => by
    obtain ⟨i₀, hi₀⟩ := not_forall.mp hx
    have hxi : x i₀ = false := by
      cases hb : x i₀
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hb⟩) hi₀
    fin_cases i₀
    · have hx0 : x 0 = false := hxi
      refine congrArg silentCDS.randDist.map (funext fun r => funext fun i => ?_)
      fin_cases i <;> simp [silentCDS, CDSScheme.msg, hx0]
    · have hx1 : x 1 = false := hxi
      have hmask (u : Bool) : silentCDS.randDist.map (fun r => xor u r) = silentCDS.randDist := by
        ext b
        simp only [silentCDS, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
          PMF.uniformOfFintype_apply]
        cases u <;> cases b <;> simp
      have hmsg (u : Bool) : silentCDS.msgDist x u =
          (silentCDS.randDist.map (fun r => xor u r)).map fun y i =>
            if i = 0 then (if x 0 then some y else none) else none := by
        rw [CDSScheme.msgDist, PMF.map_comp]
        refine congrArg silentCDS.randDist.map (funext fun r => funext fun i => ?_)
        fin_cases i <;> simp [CDSScheme.msg, silentCDS, hx1]
      rw [hmsg s, hmsg s', hmask s, hmask s']
  have hspriv_zero : silentCDS.IsStatisticallyPrivate
      (accessPred (AccessStructure.all (Fin 2))) 0 :=
    (silentCDS.isPrivate_iff_isStatisticallyPrivate_zero _).mp hspriv
  have hx : ∀ _n : ℕ, ¬ accessPred (AccessStructure.all (Fin 2))
      (fun i => decide (i ∈ ({0} : Finset (Fin 2)))) :=
    fun _ h => absurd (Finset.mem_filter.mp (h 1)).2 Bool.false_ne_true
  have hcds_msg := cdsMsg_indistinguishableWithin_of_isStatisticallyPrivate (Resource := Unit)
    (fun _ => silentCDS) (fun _ => accessPred (AccessStructure.all (Fin 2)))
    (fun _ => hspriv_zero) (x := fun _ i => decide (i ∈ ({0} : Finset (Fin 2))))
    hx (fun _ => false) (fun _ => true) (fun _ _ _ => True)
  have hcds_pred := cdsPredict_succWithin (Resource := Unit) (fun _ => silentCDS)
    (fun _ => accessPred (AccessStructure.all (Fin 2))) (fun _ => hspriv_zero)
    (x := fun _ i => decide (i ∈ ({0} : Finset (Fin 2)))) hx (fun _ _ _ => True)
  refine ⟨silentCDS, hsilent, hscorr, hspriv,
    accessSchemeView_indistinguishableWithin_of_cdsMsg (TargetResource := Unit)
      (TargetWithin := fun _ _ _ => True)
      (fun _ => AccessStructure.all (Fin 2)) (fun _ => silentCDS) (fun _ _ => none)
      (fun _ => hsilent) (fun _ => hscorr) (fun _ => hspriv) (fun _ => {0})
      (fun _ => false) (fun _ => true) hcds_msg (fun _ _ => ()) (fun _ _ _ _ => trivial), ?_⟩
  simpa only [add_zero] using
    accessSchemePredict_succWithin_of_cdsPredict (TargetResource := Unit)
      (TargetWithin := fun _ _ _ => True)
      (fun _ => AccessStructure.all (Fin 2)) (fun _ => silentCDS) (fun _ _ => none)
      (fun _ => hsilent) (fun _ => hscorr) (fun _ => hspriv) (fun _ => {0})
      hcds_pred (fun _ _ => ()) (fun _ _ _ _ => trivial)

/-! Unbundled `statisticallyPrivate_of_cds` → `statisticallyPrivate_indistinguishableWithin`
on a non-correct 2-party CDS (without requiring correctness). -/
example :
    let nonCorrectCDS : CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Bool Bool :=
      { randDist := PMF.uniformOfFintype Bool
        enc := fun i b s r => if b && decide (i = 0) then xor s r else false
        dec := fun _ _ => false }
    Game.IndistinguishableWithin
      (shareViewGame (fun _ r s i => nonCorrectCDS.enc i true s r)
        (fun _ => nonCorrectCDS.randDist) (fun _ => {0}) (fun _ => false) (fun _ => true) false)
      (shareViewGame (fun _ r s i => nonCorrectCDS.enc i true s r)
        (fun _ => nonCorrectCDS.randDist) (fun _ => {0}) (fun _ => false) (fun _ => true) true)
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) := by
  intro nonCorrectCDS
  have hpriv : nonCorrectCDS.IsStatisticallyPrivate
      (accessPred (AccessStructure.all (Fin 2))) 0 :=
    (nonCorrectCDS.isPrivate_iff_isStatisticallyPrivate_zero _).mp fun x s s' _ => by
      by_cases h0 : x 0 = true
      · have hmask (u : Bool) :
            nonCorrectCDS.randDist.map (fun r => xor u r) = nonCorrectCDS.randDist := by
          ext b
          simp only [nonCorrectCDS, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
            PMF.uniformOfFintype_apply]
          cases u <;> cases b <;> simp
        have hmsg (u : Bool) : nonCorrectCDS.msgDist x u =
            (nonCorrectCDS.randDist.map (fun r => xor u r)).map fun y i =>
              if i = 0 then y else false := by
          rw [CDSScheme.msgDist, PMF.map_comp]
          refine congrArg nonCorrectCDS.randDist.map (funext fun r => funext fun i => ?_)
          fin_cases i <;> simp [CDSScheme.msg, nonCorrectCDS, h0]
        rw [hmsg s, hmsg s', hmask s, hmask s']
      · refine congrArg nonCorrectCDS.randDist.map (funext fun r => funext fun i => ?_)
        fin_cases i <;> simp [CDSScheme.msg, nonCorrectCDS, h0]
  have hstat := statisticallyPrivate_of_cds nonCorrectCDS hpriv
  exact statisticallyPrivate_indistinguishableWithin (Resource := Unit)
    (fun _ => hstat) (fun _ => nonCorrectCDS.randDist) (fun _ => Set.mem_singleton _)
    (fun _ => {0}) (fun _ h => by
      have h1 := h 1
      simp at h1)
    (fun _ => false) (fun _ => true) (fun _ _ _ => True)

/-! Non-silent sharpness separation (`exists_nonSilent_cds_no_share_reconstruct`). -/
example :
    ∃ (A : AccessStructure (Fin 2))
      (cds : CDSScheme (Fin 2) (fun _ => Bool) (fun _ => Bool) Bool Bool),
      A.authorized {0} ∧
      cds.IsCorrect (accessPred A) ∧
      cds.IsPrivate (accessPred A) ∧
      (∀ bot : Fin 2 → Bool, ∃ i s r, cds.enc i false s r ≠ bot i) ∧
      Game.IndistinguishableWithin
        (shareViewGame (fun _ r s i => cds.enc i true s r) (fun _ => cds.randDist)
          (fun _ => {0}) (fun _ => false) (fun _ => true) false)
        (shareViewGame (fun _ r s i => cds.enc i true s r) (fun _ => cds.randDist)
          (fun _ => {0}) (fun _ => false) (fun _ => true) true)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => 0) ∧
      ∀ rec : ((i : ({0} : Finset (Fin 2))) → Bool) → Bool,
        ¬ ((∀ r ∈ cds.randDist.support,
              rec (fun i => cds.enc i.val true false r) = false) ∧
            (∀ r ∈ cds.randDist.support,
              rec (fun i => cds.enc i.val true true r) = true)) :=
  exists_nonSilent_cds_no_share_reconstruct (fun (_ : ℕ) (_ : Unit) _ => True)

/-! Out-of-`sources` sharpness separation
(`exists_cdsOfAccessScheme_advantage_one_of_notMem_sources`) refuting `Game.IndistinguishableWithin`
at `1 / 2`. -/
example :
    ∃ (scheme : AccessScheme Bool Bool (Fin 2) (fun _ => Bool)) (μ : PMF Bool)
      (x : Fin 2 → Bool),
      μ ∉ scheme.sources ∧
      (cdsOfAccessScheme scheme μ).IsCorrect (accessPred scheme.access) ∧
      ¬ accessPred scheme.access x ∧
      ¬ Game.IndistinguishableWithin
        (cdsMsgGame (fun _ => cdsOfAccessScheme scheme μ) (fun _ => x)
          (fun _ => false) (fun _ => true) false)
        (cdsMsgGame (fun _ => cdsOfAccessScheme scheme μ) (fun _ => x)
          (fun _ => false) (fun _ => true) true)
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) := by
  obtain ⟨scheme, μ, x, D, hnot, hscorr, hunauth, hadv⟩ :=
    exists_cdsOfAccessScheme_advantage_one_of_notMem_sources
  refine ⟨scheme, μ, x, hnot, hscorr, hunauth,
    Game.IndistinguishableWithin.not_of_lt 0 () D trivial ?_⟩
  rw [hadv]
  norm_num

end CDSTests

end CslibFrontierTests.Crypto.ConcreteSecretSharingDesigns
