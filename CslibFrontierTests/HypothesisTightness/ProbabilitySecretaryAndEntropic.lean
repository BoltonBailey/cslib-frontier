/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Probability.AlmostEntropicCone
public import CslibFrontier.Probability.OptimalStopping.MatroidSecretary
public import CslibFrontier.Probability.OptimalStopping.TransversalSecretary
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.VamosLowerBounds
import CslibFrontier.Probability.EntropicConeNonClosure

set_option linter.privateModule false

/-!
# Hypothesis-Tightness Counterexamples: Secretary Problems and Entropic Cone Bounds (Wave 4)

Kernel-checked necessity counterexamples showing that dropping individual structural hypotheses
(while retaining all remaining hypotheses) breaks the conclusions of flagship theorems in:

1. `CslibFrontier/Probability/OptimalStopping/MatroidSecretary.lean`
   (`exp_neg_one_le_successProb_optimalCutoff`, `sum_le_sixtyFour_clog_mul_expectedThresholdPrice`)
2. `CslibFrontier/Probability/OptimalStopping/TransversalSecretary.lean`
   (`sum_le_four_mul_degree_mul_expectedPriceSampling`, `priceSamplingUSV_truthful`)
3. `CslibFrontier/Probability/EntropicConeNonClosure.lean`
   (`entropic_xor3_eq_logb_nat`, `ingleton_of_condMutualInfo_eq_zero`)

Witnesses already covered in `CslibFrontierTests/Probability/MatroidSecretary.lean`
(`|α| = 1` / `|L| = 1` failing `2 ≤ card` for both `thresholdPriceRun` and `priceSamplingMatch`)
are intentionally omitted here to avoid duplication.
-/

public section

namespace CslibFrontierTests.HypothesisTightness

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.Matroid
open Cslib.Probability.OptimalStopping
open Cslib.Probability.OptimalStopping.MatroidSecretary
open Cslib.Probability.OptimalStopping.TransversalSecretary
open Cslib.Probability.PMF
open scoped ENNReal Cslib.Probability.OptimalStopping.MatroidSecretary

/-! ### 1. Matroid Secretary & Optimal Classical Cutoff (`MatroidSecretary`) -/

/-- Necessity of `hn : 1 ≤ n` in `exp_neg_one_le_successProb_optimalCutoff`:
at `n = 0`, no arrival exists so `Secretary.successProb _ 0 = 0 < Real.exp (-1)`. -/
theorem matroidSecretary_optimalCutoff_drop_pos :
    ∃ n : ℕ, ¬ (1 ≤ n) ∧
      ¬ (Real.exp (-1) ≤
        Secretary.successProb (Secretary.cutoffRule (Secretary.optimalCutoff n)) n) := by
  refine ⟨0, by decide, ?_⟩
  have hempty : {σ : Equiv.Perm (Fin 0) |
      Secretary.Wins (Secretary.cutoffRule (Secretary.optimalCutoff 0)) σ} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨i, _⟩ => i.elim0
  have hprob : Secretary.successProb (Secretary.cutoffRule (Secretary.optimalCutoff 0)) 0 = 0 := by
    unfold Secretary.successProb
    rw [hempty]
    simp
  rw [hprob]
  exact not_le_of_gt (Real.exp_pos (-1))

private theorem matroid_free01_run_empty
    [inst : DecidablePred fun S : Finset (Fin 5) =>
      (Matroid.freeOn ({0, 1} : Set (Fin 5))).Indep (S : Set (Fin 5))]
    (hrk : (Matroid.freeOn ({0, 1} : Set (Fin 5))).eRank.toNat = 2)
    (σ : Fin (Fintype.card (Fin 5)) ≃ Fin 5)
    (j : Fin (Nat.clog 2 (Matroid.freeOn ({0, 1} : Set (Fin 5))).eRank.toNat + 1)) :
    @thresholdPriceRun _ _ _ (Matroid.freeOn ({0, 1} : Set (Fin 5))) inst
      (![1, 2, 100, 101, 102] : Fin 5 → ℝ) σ j = ∅ := by
  let w : Fin 5 → ℝ := ![1, 2, 100, 101, 102]
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  have hwx : w x ≤ 2 := by
    have hind := Matroid.freeOn_indep_iff.mp
      ((@thresholdPriceRun_indep _ _ _ _ inst w σ j).subset (Set.singleton_subset_iff.mpr hx))
    rcases hind (Set.mem_singleton x) with rfl | rfl <;> norm_num [w]
  have hex : ∃ y ∈ sampleSet σ ((Fintype.card (Fin 5) + 1) / 2),
      y ∉ ({0, 1} : Finset (Fin 5)) := Finset.not_subset.mp fun hsub => by
    have hcard : (sampleSet σ ((Fintype.card (Fin 5) + 1) / 2)).card = 3 := by
      rw [sampleSet, Finset.card_image_of_injective _ σ.injective]
      decide
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_pair (by decide : (0 : Fin 5) ≠ 1)] at hle
    omega
  obtain ⟨y, hyS, hy01⟩ := hex
  have hwy : (100 : ℝ) ≤ w y := by
    fin_cases y <;> first | exact absurd (by decide) hy01 | norm_num [w]
  have hj_le : (j : ℕ) ≤ 1 := by
    have hclog : Nat.clog 2 (Matroid.freeOn ({0, 1} : Set (Fin 5))).eRank.toNat = 1 := by
      rw [hrk]
      decide
    have hjlt := j.isLt
    omega
  have hpow : (2 : ℝ) ^ (j : ℕ) ≤ 2 := by interval_cases (j : ℕ) <;> norm_num
  have htau := (div_le_iff₀ (show (0 : ℝ) < (2 : ℝ) ^ (j : ℕ) by positivity)).mp
    (@thresholdPriceRun_subset_post _ _ _ _ inst w σ j x hx).2.2
  nlinarith [hwy.trans (le_sampleMax_of_mem hyS), pow_pos (two_pos : (0 : ℝ) < 2) (j : ℕ)]

/-- Necessity of `hnl : ∀ x, M.Indep {x}` (looplessness) in
`sum_le_sixtyFour_clog_mul_expectedThresholdPrice`: on `Fin 5` with free matroid on `{0, 1}`
(rank `2`, loops `{2, 3, 4}`) and weights `![1, 2, 100, 101, 102]`, every 3-element sample contains
a loop of weight `≥ 100`, setting `τ ≥ 50 > 2` so `thresholdPriceRun` always returns `∅`. -/
theorem matroidSecretary_drop_loopless :
    ∃ (M : Matroid (Fin 5))
      (inst : DecidablePred fun S : Finset (Fin 5) => M.Indep (S : Set (Fin 5)))
      (w : Fin 5 → ℝ) (I : Finset (Fin 5)),
      (∀ x, 0 ≤ w x) ∧
      (∀ x y, x ≠ y → w x = w y → w x = 0) ∧
      ¬ (∀ x, M.Indep ({x} : Set (Fin 5))) ∧
      2 ≤ Fintype.card (Fin 5) ∧
      2 ≤ M.eRank.toNat ∧
      M.Indep (I : Set (Fin 5)) ∧
      ¬ (∑ x ∈ I, w x ≤
        64 * (Nat.clog 2 M.eRank.toNat : ℝ) * @expectedThresholdPrice _ _ _ M inst w) := by
  classical
  let R : Set (Fin 5) := {0, 1}
  let M : Matroid (Fin 5) := Matroid.freeOn R
  let w : Fin 5 → ℝ := ![1, 2, 100, 101, 102]
  have hrk : M.eRank.toNat = 2 := by
    have hcard : R.encard = 2 := by
      rw [show R = (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) by simp [R],
        Set.encard_coe_eq_coe_finsetCard, Finset.card_pair (by decide : (0 : Fin 5) ≠ 1)]
      rfl
    have he : M.eRank = 2 := by
      rw [Matroid.eRank_def]
      simpa [M, hcard] using Matroid.eRk_freeOn (Set.Subset.refl R)
    simp [he]
  have hexp : expectedThresholdPrice M w = 0 := by
    have hempty := matroid_free01_run_empty hrk
    simp only [expectedThresholdPrice, M, R, w, hempty, Finset.sum_empty, mul_zero,
      Finset.sum_const_zero]
  refine ⟨M, inferInstance, w, {0, 1},
    fun x => by fin_cases x <;> norm_num [w],
    fun x y hne heq => by fin_cases x <;> fin_cases y <;> simp [w] at hne heq,
    fun h => by
      have hm : (2 : Fin 5) ∈ R := Matroid.freeOn_indep_iff.mp (h 2) rfl
      simp [R] at hm,
    by decide, by omega,
    Matroid.freeOn_indep_iff.mpr fun _ hx => by simpa [R] using hx, ?_⟩
  rw [hexp, mul_zero, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)]
  norm_num [w]

private theorem unitPartitionMatroid_eRank_toNat {α β : Type*} [Fintype β] (f : α → β)
    (hsurj : Function.Surjective f) :
    (unitPartitionMatroid f).eRank.toNat = Fintype.card β := by
  have hle : (unitPartitionMatroid f).eRank ≤ Fintype.card β := by
    rw [Matroid.eRank_def, Matroid.eRk_le_iff]
    intro I _ hI
    simpa [Set.encard_univ, ENat.card_eq_coe_fintype_card] using
      Set.encard_le_encard_of_injOn (Set.mapsTo_univ f I) (unitPartitionMatroid_indep_iff.mp hI)
  choose g hg using hsurj
  have hge : (Fintype.card β : ℕ∞) ≤ (unitPartitionMatroid f).eRank := by
    have hind : (unitPartitionMatroid f).Indep (Set.range g) :=
      unitPartitionMatroid_indep_iff.mpr fun _ ⟨b₁, hb₁⟩ _ ⟨b₂, hb₂⟩ h => by
        rw [← hb₁, ← hb₂, hg, hg] at h
        rw [← hb₁, ← hb₂, h]
    calc (Fintype.card β : ℕ∞) = (Set.univ : Set β).encard := by
          simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
      _ ≤ (Set.range g).encard := Set.encard_le_encard_of_injOn (Set.mapsTo_range g Set.univ)
          fun _ _ _ _ h => by simpa [hg] using congrArg f h
      _ = (unitPartitionMatroid f).eRk (Set.range g) := hind.eRk_eq_encard.symm
      _ ≤ (unitPartitionMatroid f).eRank := (unitPartitionMatroid f).eRk_le_eRank _
  simp [le_antisymm hle hge]

/-- Necessity of `hr : 2 ≤ M.eRank.toNat` in `sum_le_sixtyFour_clog_mul_expectedThresholdPrice`:
on a rank-`1` loopless matroid over `Fin 2`, `Nat.clog 2 1 = 0`, collapsing the RHS to `0` while
`w 1 = 2 > 0`. -/
theorem matroidSecretary_drop_rank_ge_two :
    ∃ (M : Matroid (Fin 2))
      (inst : DecidablePred fun S : Finset (Fin 2) => M.Indep (S : Set (Fin 2)))
      (w : Fin 2 → ℝ) (I : Finset (Fin 2)),
      (∀ x, 0 ≤ w x) ∧
      (∀ x y, x ≠ y → w x = w y → w x = 0) ∧
      (∀ x, M.Indep ({x} : Set (Fin 2))) ∧
      2 ≤ Fintype.card (Fin 2) ∧
      ¬ (2 ≤ M.eRank.toNat) ∧
      M.Indep (I : Set (Fin 2)) ∧
      ¬ (∑ x ∈ I, w x ≤
        64 * (Nat.clog 2 M.eRank.toNat : ℝ) * @expectedThresholdPrice _ _ _ M inst w) := by
  classical
  let M : Matroid (Fin 2) := unitPartitionMatroid (fun _ : Fin 2 => ())
  let w : Fin 2 → ℝ := ![1, 2]
  have hnl : ∀ x : Fin 2, M.Indep ({x} : Set (Fin 2)) :=
    fun x => unitPartitionMatroid_indep_iff.mpr (Set.injOn_singleton _ x)
  have hrk : M.eRank.toNat = 1 :=
    unitPartitionMatroid_eRank_toNat (fun _ : Fin 2 => ()) (fun _ => ⟨0, rfl⟩)
  refine ⟨M, inferInstance, w, {1},
    fun x => by fin_cases x <;> norm_num [w],
    fun x y hne heq => by fin_cases x <;> fin_cases y <;> simp [w] at hne heq,
    hnl, by decide, by omega, by simpa using hnl 1, ?_⟩
  rw [hrk]
  simp only [Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, Finset.sum_singleton]
  norm_num [w]

private theorem sum_uniform_toReal (α : Type*) [Fintype α] [Nonempty α] :
    ∑ a : α, (uniformOfFintype α a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), ← ENNReal.toReal_one]
  exact congrArg ENNReal.toReal ((tsum_fintype _).symm.trans (PMF.tsum_coe _))

/-- Uniform expectation upper bound on `expectedThresholdPrice`: if every run has weight `≤ B`,
then `expectedThresholdPrice M w ≤ B`. -/
private theorem expectedThresholdPrice_le_of_forall {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) [DecidablePred fun S : Finset α => M.Indep (S : Set α)]
    (w : α → ℝ) (B : ℝ)
    (hB : ∀ (σ : Fin (Fintype.card α) ≃ α) (j : Fin (Nat.clog 2 M.eRank.toNat + 1)),
      ∑ x ∈ thresholdPriceRun M w σ j, w x ≤ B) :
    expectedThresholdPrice M w ≤ B := by
  unfold expectedThresholdPrice
  calc ∑ σ, ∑ j, _
      ≤ ∑ σ, ∑ j, (uniformOfFintype _ σ).toReal * ((uniformOfFintype _ j).toReal * B) :=
        Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun j _ => by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hB σ j) (by positivity)) (by positivity)
    _ = (∑ σ : Fin (Fintype.card α) ≃ α, (uniformOfFintype _ σ).toReal) *
          ((∑ j : Fin (Nat.clog 2 M.eRank.toNat + 1), (uniformOfFintype _ j).toReal) * B) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = B := by rw [sum_uniform_toReal, sum_uniform_toReal, one_mul, one_mul]

private def part300 : Fin 300 → Fin 2 := fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Necessity of `hI : M.Indep (I : Set α)` in `sum_le_sixtyFour_clog_mul_expectedThresholdPrice`:
on a rank-`2` loopless partition matroid over `Fin 300` with distinct weights in `[1, 2]`, every
independent output has weight at most `4`, so `64 * 1 * expectedThresholdPrice ≤ 256 < 300 ≤ ∑ w`
for `I = Finset.univ`. -/
theorem matroidSecretary_drop_indep :
    ∃ (M : Matroid (Fin 300))
      (inst : DecidablePred fun S : Finset (Fin 300) => M.Indep (S : Set (Fin 300)))
      (w : Fin 300 → ℝ) (I : Finset (Fin 300)),
      (∀ x, 0 ≤ w x) ∧
      (∀ x y, x ≠ y → w x = w y → w x = 0) ∧
      (∀ x, M.Indep ({x} : Set (Fin 300))) ∧
      2 ≤ Fintype.card (Fin 300) ∧
      2 ≤ M.eRank.toNat ∧
      ¬ M.Indep (I : Set (Fin 300)) ∧
      ¬ (∑ x ∈ I, w x ≤
        64 * (Nat.clog 2 M.eRank.toNat : ℝ) * @expectedThresholdPrice _ _ _ M inst w) := by
  classical
  let M : Matroid (Fin 300) := unitPartitionMatroid part300
  let w : Fin 300 → ℝ := fun i => 1 + (i.val : ℝ) / 300
  have hrk : M.eRank.toNat = 2 := by
    simpa using unitPartitionMatroid_eRank_toNat part300
      fun b => ⟨⟨b.val, by omega⟩, Fin.ext (Nat.mod_eq_of_lt b.isLt)⟩
  have hnot_I : ¬ M.Indep ((Finset.univ : Finset (Fin 300)) : Set (Fin 300)) := fun hinj =>
    absurd (unitPartitionMatroid_indep_iff.mp hinj (Finset.mem_coe.mpr (Finset.mem_univ 0))
      (Finset.mem_coe.mpr (Finset.mem_univ 2)) (by decide)) (by decide)
  have hexp_le : expectedThresholdPrice M w ≤ 4 :=
    expectedThresholdPrice_le_of_forall M w 4 fun σ j => by
      have hcard : (thresholdPriceRun M w σ j).card ≤ 2 := by
        rw [← Finset.card_image_of_injOn
          (unitPartitionMatroid_indep_iff.mp (thresholdPriceRun_indep M w σ j))]
        exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
      calc ∑ x ∈ thresholdPriceRun M w σ j, w x
          ≤ ∑ _x ∈ thresholdPriceRun M w σ j, (2 : ℝ) := Finset.sum_le_sum fun x _ => by
            have hx : (x.val : ℝ) ≤ 300 := by exact_mod_cast x.isLt.le
            dsimp only [w]
            linarith
        _ = ((thresholdPriceRun M w σ j).card : ℝ) * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 := by
            have hc : ((thresholdPriceRun M w σ j).card : ℝ) ≤ 2 := by exact_mod_cast hcard
            linarith
  have hsum_ge : (300 : ℝ) ≤ ∑ x : Fin 300, w x :=
    calc (300 : ℝ) = ∑ _x : Fin 300, (1 : ℝ) := by simp
      _ ≤ ∑ x : Fin 300, w x := Finset.sum_le_sum fun x _ => by
          dsimp only [w]
          linarith [Nat.cast_nonneg (α := ℝ) x.val]
  refine ⟨M, inferInstance, w, Finset.univ,
    fun x => by
      dsimp only [w]
      positivity,
    fun x y hne heq => by
      dsimp only [w] at heq
      have hval : (x.val : ℝ) = y.val := by linarith
      exact absurd (Fin.ext (by exact_mod_cast hval)) hne,
    fun x => unitPartitionMatroid_indep_iff.mpr (Set.injOn_singleton _ x),
    by
      rw [Fintype.card_fin]
      omega,
    by omega, hnot_I, ?_⟩
  rw [hrk, show Nat.clog 2 2 = 1 by decide]
  push_cast
  linarith

/-! ### 2. Transversal Matroid Secretary & USV Mechanism (`TransversalSecretary`) -/

private theorem isMatching_singleton {α β : Type*}
    {G : α × β → Bool} {a : α} {b : β} (h : G (a, b) = true) :
    IsMatching G {(a, b)} :=
  ⟨fun _ he => (Finset.mem_singleton.mp he) ▸ h,
   fun _ _ _ h₁ h₂ => (Prod.mk.inj (Finset.mem_singleton.mp h₁)).2.trans
     (Prod.mk.inj (Finset.mem_singleton.mp h₂)).2.symm,
   fun _ _ _ h₁ h₂ => (Prod.mk.inj (Finset.mem_singleton.mp h₁)).1.trans
     (Prod.mk.inj (Finset.mem_singleton.mp h₂)).1.symm⟩

private theorem priceSamplingMatch_singleton_of_post {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (G : α × β → Bool) (w : α → ℝ) (σ : Fin (Fintype.card α) ≃ α)
    (S : Finset α) (l : α) (r : β)
    (hS : sampleSet σ ((Fintype.card α + 1) / 2) = S)
    (hpost : postSampleList σ ((Fintype.card α + 1) / 2) = [l])
    (hcand : (Finset.univ.filter fun b : β =>
      G (l, b) = true ∧ itemPrice G w S b < w l ∧
        b ∉ (∅ : Finset (α × β)).image Prod.snd) = {r}) :
    priceSamplingMatch G w σ = {(l, r)} := by
  unfold priceSamplingMatch
  dsimp only
  rw [hS, hpost, List.foldl_cons, List.foldl_nil]
  unfold priceSamplingStep
  simp only [hcand, Finset.singleton_nonempty, ↓reduceDIte]
  have hch := Finset.mem_singleton.mp
    (Classical.choose_spec (Finset.exists_min_image ({r} : Finset β) (itemPrice G w S)
      (Finset.singleton_nonempty r))).1
  rw [hch]
  rfl

private def transNegGraph : Fin 3 × Fin 2 → Bool := fun e =>
  decide ((e.1 = 0 ∧ e.2 = 1) ∨ (e.1 = 1 ∧ e.2 = 0) ∨ (e.1 = 2 ∧ e.2 = 1))

private def transNegWeights : Fin 3 → ℝ := ![-200, 1, -100]

private def reflFin3 : Fin (Fintype.card (Fin 3)) ≃ Fin 3 := Equiv.refl (Fin 3)

private theorem transNeg_refl_match :
    priceSamplingMatch transNegGraph transNegWeights reflFin3 = {(2, 1)} := by
  have hp1 : itemPrice transNegGraph transNegWeights {0, 1} 1 = -200 := by
    rw [itemPrice, show (({0, 1} : Finset (Fin 3)).filter fun l =>
        transNegGraph (l, 1) = true) = {0} by decide,
      sampleMax_nonempty (Finset.singleton_nonempty 0), Finset.sup'_singleton]
    rfl
  refine priceSamplingMatch_singleton_of_post _ _ reflFin3 {0, 1} 2 1 ?_ (by decide) ?_
  · ext x
    fin_cases x <;> decide
  · ext r
    fin_cases r
    · simp [transNegGraph]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Finset.image_empty, Finset.notMem_empty, not_false_eq_true, and_true, Fin.mk_one,
        Fin.isValue]
      rw [hp1]
      norm_num [transNegGraph, transNegWeights]

private theorem transNeg_match_le_one (σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3) :
    ∑ e ∈ priceSamplingMatch transNegGraph transNegWeights σ, transNegWeights e.1 ≤ 1 := by
  have hm := (priceSamplingMatch_isMatching transNegGraph transNegWeights σ).1
  calc ∑ e ∈ priceSamplingMatch transNegGraph transNegWeights σ, transNegWeights e.1
      ≤ ∑ e ∈ priceSamplingMatch transNegGraph transNegWeights σ,
          (if e = (1, 0) then (1 : ℝ) else 0) := Finset.sum_le_sum fun ⟨l, r⟩ he => by
        have hG := hm (l, r) he
        fin_cases l <;> fin_cases r <;> simp [transNegGraph, transNegWeights] at hG ⊢
    _ ≤ 1 := by
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num

/-- Necessity of `hw : ∀ l, 0 ≤ w l` in `sum_le_four_mul_degree_mul_expectedPriceSampling`:
on a degree-`1` bipartite graph over `Fin 3 × Fin 2` with weights `![-200, 1, -100]`, sampling
`{0, 1}` prices right vertex `1` at `-200 < -100`, matching vertex `2` for `-100` and driving
`expectedPriceSamplingWeight ≤ -95 / 6 < 0 < 1`. -/
theorem transversalSecretary_drop_nonneg :
    ∃ (G : Fin 3 × Fin 2 → Bool) (w : Fin 3 → ℝ) (d : ℕ) (M : Finset (Fin 3 × Fin 2)),
      ¬ (∀ l, 0 ≤ w l) ∧
      (∀ x y, x ≠ y → w x = w y → w x = 0) ∧
      (∀ l : Fin 3, (Finset.univ.filter fun r : Fin 2 => G (l, r) = true).card ≤ d) ∧
      2 ≤ Fintype.card (Fin 3) ∧
      IsMatching G M ∧
      ¬ (∑ e ∈ M, w e.1 ≤ 4 * (d : ℝ) * expectedPriceSamplingWeight G w) := by
  have hcard : Fintype.card (Fin (Fintype.card (Fin 3)) ≃ Fin 3) = 6 := by
    rw [Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
    decide
  have hprob : ∀ σ : Fin (Fintype.card (Fin 3)) ≃ Fin 3,
      (uniformOfFintype (Fin (Fintype.card (Fin 3)) ≃ Fin 3) σ).toReal = 1 / 6 := fun σ => by
    rw [uniformOfFintype_apply, hcard, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]
    norm_num
  have hexp_lt : expectedPriceSamplingWeight transNegGraph transNegWeights < 0 := by
    unfold expectedPriceSamplingWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ reflFin3),
      transNeg_refl_match, Finset.sum_singleton, hprob reflFin3]
    have herase : ∑ σ ∈ Finset.univ.erase reflFin3,
        (uniformOfFintype (Fin (Fintype.card (Fin 3)) ≃ Fin 3) σ).toReal *
          ∑ e ∈ priceSamplingMatch transNegGraph transNegWeights σ, transNegWeights e.1 ≤ 5 / 6 :=
      calc _ ≤ ∑ _σ ∈ Finset.univ.erase reflFin3, (1 / 6 : ℝ) :=
            Finset.sum_le_sum fun σ _ => by
              rw [hprob σ]
              linarith [transNeg_match_le_one σ]
        _ = 5 / 6 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, hcard, nsmul_eq_mul]
            norm_num
    change (1 / 6 : ℝ) * (-100) + _ < 0
    linarith
  refine ⟨transNegGraph, transNegWeights, 1, {(1, 0)},
    fun h => by
      have h0 := h 0
      norm_num [transNegWeights] at h0,
    fun x y hne heq => by
      fin_cases x <;> fin_cases y <;> simp [transNegWeights] at hne heq <;> norm_num at heq,
    fun l => by fin_cases l <;> decide,
    by decide, isMatching_singleton (by decide : transNegGraph (1, 0) = true), ?_⟩
  simp only [Finset.sum_singleton, Nat.cast_one, mul_one, show transNegWeights 1 = 1 from rfl]
  linarith

/-- Necessity of `hwb` (no nonzero tied weights) in
`sum_le_four_mul_degree_mul_expectedPriceSampling`: on `Fin 2 × Fin 1` with `G _ = true` and
`w = ![1, 1]`, strict `<` pricing sets `itemPrice = 1` for every arrival order, so
`priceSamplingMatch = ∅` and `expectedPriceSamplingWeight = 0 < 1`. -/
theorem transversalSecretary_drop_wellBehaved :
    ∃ (G : Fin 2 × Fin 1 → Bool) (w : Fin 2 → ℝ) (d : ℕ) (M : Finset (Fin 2 × Fin 1)),
      (∀ l, 0 ≤ w l) ∧
      ¬ (∀ x y, x ≠ y → w x = w y → w x = 0) ∧
      (∀ l : Fin 2, (Finset.univ.filter fun r : Fin 1 => G (l, r) = true).card ≤ d) ∧
      2 ≤ Fintype.card (Fin 2) ∧
      IsMatching G M ∧
      ¬ (∑ e ∈ M, w e.1 ≤ 4 * (d : ℝ) * expectedPriceSamplingWeight G w) := by
  let G : Fin 2 × Fin 1 → Bool := fun _ => true
  let w : Fin 2 → ℝ := ![1, 1]
  have hempty : ∀ σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2, priceSamplingMatch G w σ = ∅ := by
    intro σ
    have hS : (sampleSet σ ((Fintype.card (Fin 2) + 1) / 2)).Nonempty :=
      ⟨σ 0, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩)⟩
    have hp : itemPrice G w (sampleSet σ ((Fintype.card (Fin 2) + 1) / 2)) 0 = 1 := by
      unfold itemPrice
      have hf : ((sampleSet σ ((Fintype.card (Fin 2) + 1) / 2)).filter fun l => G (l, 0) = true) =
          sampleSet σ ((Fintype.card (Fin 2) + 1) / 2) := by simp [G]
      rw [hf, sampleMax_nonempty hS]
      refine le_antisymm (Finset.sup'_le hS w fun a _ => by fin_cases a <;> norm_num [w]) ?_
      obtain ⟨a, ha⟩ := hS
      have hwa : w a = 1 := by fin_cases a <;> norm_num [w]
      exact hwa ▸ Finset.le_sup' w ha
    have hstep : ∀ (xs : List (Fin 2)),
        xs.foldl (priceSamplingStep G w
          (itemPrice G w (sampleSet σ ((Fintype.card (Fin 2) + 1) / 2)))) ∅ = ∅ := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a t ih =>
        rw [List.foldl_cons]
        have h0 : priceSamplingStep G w
            (itemPrice G w (sampleSet σ ((Fintype.card (Fin 2) + 1) / 2))) ∅ a = ∅ := by
          unfold priceSamplingStep
          have hno : ¬ (Finset.univ.filter fun r : Fin 1 =>
              G (a, r) = true ∧
                itemPrice G w (sampleSet σ ((Fintype.card (Fin 2) + 1) / 2)) r < w a ∧
                r ∉ (∅ : Finset (Fin 2 × Fin 1)).image Prod.snd).Nonempty := by
            rintro ⟨r, hr⟩
            have hlt := (Finset.mem_filter.mp hr).2.2.1
            rw [Subsingleton.elim r (0 : Fin 1), hp] at hlt
            fin_cases a <;> norm_num [w] at hlt
          simp only [hno, ↓reduceDIte]
        rw [h0, ih]
    exact hstep _
  have hexp : expectedPriceSamplingWeight G w = 0 := by
    simp only [expectedPriceSamplingWeight, hempty, Finset.sum_empty, mul_zero,
      Finset.sum_const_zero]
  refine ⟨G, w, 1, {(0, 0)},
    fun l => by fin_cases l <;> norm_num [w],
    fun h => by
      have h0 := h 0 1 (by decide) (by norm_num [w])
      norm_num [w] at h0,
    fun l => by fin_cases l <;> decide,
    by decide, isMatching_singleton rfl, ?_⟩
  rw [hexp, mul_zero, Finset.sum_singleton]
  norm_num [w]

/-- Necessity of `hd` (left-degree bound) in `sum_le_four_mul_degree_mul_expectedPriceSampling`:
with `d = 0` on a degree-`1` bipartite graph over `Fin 2 × Fin 1` (`w = ![1, 2]`), the RHS is
`4 * 0 * _ = 0 < 2`. -/
theorem transversalSecretary_drop_degree :
    ∃ (G : Fin 2 × Fin 1 → Bool) (w : Fin 2 → ℝ) (d : ℕ) (M : Finset (Fin 2 × Fin 1)),
      (∀ l, 0 ≤ w l) ∧
      (∀ x y, x ≠ y → w x = w y → w x = 0) ∧
      ¬ (∀ l : Fin 2, (Finset.univ.filter fun r : Fin 1 => G (l, r) = true).card ≤ d) ∧
      2 ≤ Fintype.card (Fin 2) ∧
      IsMatching G M ∧
      ¬ (∑ e ∈ M, w e.1 ≤ 4 * (d : ℝ) * expectedPriceSamplingWeight G w) := by
  let G : Fin 2 × Fin 1 → Bool := fun _ => true
  let w : Fin 2 → ℝ := ![1, 2]
  refine ⟨G, w, 0, {(1, 0)},
    fun l => by fin_cases l <;> norm_num [w],
    fun x y hne heq => by fin_cases x <;> fin_cases y <;> simp [w] at hne heq,
    fun h => by
      have h0 := h 0
      simp [G] at h0,
    by decide, isMatching_singleton rfl, ?_⟩
  simp only [Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul]
  norm_num [w]

/-- Necessity of `hM : IsMatching G M` in `sum_le_four_mul_degree_mul_expectedPriceSampling`:
on the edgeless graph `G _ = false`, `priceSamplingMatch = ∅` so `expectedPriceSamplingWeight = 0`,
while the non-matching `M = {(0, 0)}` has weight `1 > 0`. -/
theorem transversalSecretary_drop_matching :
    ∃ (G : Fin 2 × Fin 1 → Bool) (w : Fin 2 → ℝ) (d : ℕ) (M : Finset (Fin 2 × Fin 1)),
      (∀ l, 0 ≤ w l) ∧
      (∀ x y, x ≠ y → w x = w y → w x = 0) ∧
      (∀ l : Fin 2, (Finset.univ.filter fun r : Fin 1 => G (l, r) = true).card ≤ d) ∧
      2 ≤ Fintype.card (Fin 2) ∧
      ¬ IsMatching G M ∧
      ¬ (∑ e ∈ M, w e.1 ≤ 4 * (d : ℝ) * expectedPriceSamplingWeight G w) := by
  let G : Fin 2 × Fin 1 → Bool := fun _ => false
  let w : Fin 2 → ℝ := ![1, 2]
  have hempty : ∀ σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2, priceSamplingMatch G w σ = ∅ := fun σ =>
    Finset.eq_empty_of_forall_notMem fun e he => by
      have hG := (priceSamplingMatch_isMatching G w σ).1 e he
      simp [G] at hG
  have hexp : expectedPriceSamplingWeight G w = 0 := by
    simp only [expectedPriceSamplingWeight, hempty, Finset.sum_empty, mul_zero,
      Finset.sum_const_zero]
  refine ⟨G, w, 1, {(0, 0)},
    fun l => by fin_cases l <;> norm_num [w],
    fun x y hne heq => by fin_cases x <;> fin_cases y <;> simp [w] at hne heq,
    fun l => by simp [G],
    by decide,
    fun hM => by
      have hG := hM.1 (0, 0) (Finset.mem_singleton_self _)
      simp [G] at hG, ?_⟩
  rw [hexp, mul_zero, Finset.sum_singleton]
  norm_num [w]

private def usvNegTrue : USVType (Fin 1) := ⟨0, fun _ => false⟩
private def usvNegMis : USVType (Fin 1) := ⟨0, fun _ => true⟩
private def usvNegProfile : Fin 2 → USVType (Fin 1) := ![⟨-10, fun _ => true⟩, usvNegTrue]
private def reflFin2 : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Equiv.refl (Fin 2)

private theorem usvNeg_misreport_match :
    priceSamplingMatch (profileGraph (Function.update usvNegProfile 1 usvNegMis))
      (profileWeight (Function.update usvNegProfile 1 usvNegMis)) reflFin2 =
      {(1, 0)} ∧
    itemPrice (profileGraph (Function.update usvNegProfile 1 usvNegMis))
      (profileWeight (Function.update usvNegProfile 1 usvNegMis)) {0} 0 = -10 := by
  have hpM : itemPrice (profileGraph (Function.update usvNegProfile 1 usvNegMis))
      (profileWeight (Function.update usvNegProfile 1 usvNegMis)) {0} 0 = -10 := by
    rw [itemPrice, show (({0} : Finset (Fin 2)).filter fun l =>
        profileGraph (Function.update usvNegProfile 1 usvNegMis) (l, 0) = true) = {0} by
      ext x
      rw [Finset.mem_filter]
      fin_cases x <;> simp [profileGraph, usvNegProfile],
      sampleMax_nonempty (Finset.singleton_nonempty 0), Finset.sup'_singleton]
    simp [profileWeight, usvNegProfile]
  refine ⟨priceSamplingMatch_singleton_of_post _ _ reflFin2 {0} 1 0 ?_ (by decide) ?_, hpM⟩
  · ext x
    fin_cases x <;> decide
  · ext r
    rw [Subsingleton.elim r (0 : Fin 1)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Finset.image_empty, Finset.notMem_empty, not_false_eq_true, and_true]
    rw [hpM]
    simp only [profileGraph, profileWeight, Function.update_self, usvNegMis]
    norm_num

/-- Necessity of `hothers : ∀ l' ≠ l, 0 ≤ (profile l').value` in `priceSamplingUSV_truthful`:
when sampled agent `0` reports negative value `-10`, item `0` gets price `-10 < 0`, so agent `1`
with `trueType = ⟨0, fun _ => false⟩` gains utility `10 > 0` by misreporting
`⟨0, fun _ => true⟩`. -/
theorem transversalSecretary_usvTruthful_drop_others_nonneg :
    ∃ (profile : Fin 2 → USVType (Fin 1)) (σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2)
      (l : Fin 2) (trueType misreport : USVType (Fin 1)),
      ¬ (∀ l' ≠ l, 0 ≤ (profile l').value) ∧
      ¬ (priceSamplingUSVUtility trueType
          (priceSamplingUSVAlloc (Function.update profile l misreport) σ l)
          (priceSamplingUSVPayment (Function.update profile l misreport) σ l) ≤
        priceSamplingUSVUtility trueType
          (priceSamplingUSVAlloc (Function.update profile l trueType) σ l)
          (priceSamplingUSVPayment (Function.update profile l trueType) σ l)) := by
  have hS : sampleSet reflFin2 ((Fintype.card (Fin 2) + 1) / 2) = {0} := by
    ext x
    fin_cases x <;> decide
  have hallocT : priceSamplingUSVAlloc (Function.update usvNegProfile 1 usvNegTrue) reflFin2 1 =
      none := by
    unfold priceSamplingUSVAlloc
    have hno : ¬ ∃ r : Fin 1,
        (1, r) ∈ priceSamplingMatch (profileGraph (Function.update usvNegProfile 1 usvNegTrue))
          (profileWeight (Function.update usvNegProfile 1 usvNegTrue)) reflFin2 := fun ⟨r, hr⟩ => by
      have hG := (priceSamplingMatch_isMatching _ _ reflFin2).1 (1, r) hr
      simp [profileGraph, usvNegTrue] at hG
    simp only [hno, ↓reduceDIte]
  obtain ⟨hmatchM, hpM⟩ := usvNeg_misreport_match
  have hallocM : priceSamplingUSVAlloc (Function.update usvNegProfile 1 usvNegMis) reflFin2 1 =
      some 0 := by
    unfold priceSamplingUSVAlloc
    have hex : ∃ r : Fin 1, (1, r) ∈ priceSamplingMatch
        (profileGraph (Function.update usvNegProfile 1 usvNegMis))
        (profileWeight (Function.update usvNegProfile 1 usvNegMis)) reflFin2 :=
      ⟨0, hmatchM ▸ Finset.mem_singleton_self _⟩
    simp only [hex, ↓reduceDIte]
    exact congrArg some (Subsingleton.elim _ _)
  refine ⟨usvNegProfile, reflFin2, 1, usvNegTrue, usvNegMis,
    fun h => by
      have h0 := h 0 (by decide)
      norm_num [usvNegProfile] at h0, ?_⟩
  unfold priceSamplingUSVUtility priceSamplingUSVPayment
  rw [hallocM, hallocT, hS]
  dsimp only
  rw [hpM]
  simp only [usvNegTrue, Bool.false_eq_true, ↓reduceIte]
  norm_num

/-! ### 3. Entropic XOR-3 Uniformity and Conditional Ingleton (`EntropicConeNonClosure`) -/

private theorem entropy_map_uniform_fin {m : ℕ} [NeZero m] {β : Type*} [Fintype β] [DecidableEq β]
    (f : Fin m → β) :
    entropy ((uniformOfFintype (Fin m)).map f) =
      (∑ y : β, Real.negMulLog (((Finset.univ.filter fun k : Fin m => f k = y).card : ℝ) / m)) /
        Real.log 2 := by
  rw [entropy_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniformOfFintype_apply, Fintype.card_fin, eq_comm (a := y)]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Bernoulli(1/4) distribution realized as a map of `uniformOfFintype (Fin 4)`. -/
private noncomputable def bernQuarter : PMF Bool :=
  (uniformOfFintype (Fin 4)).map fun k : Fin 4 => decide (k.val = 0)

private theorem entropy_bernQuarter_eq :
    entropy bernQuarter = (Real.negMulLog (1 / 4) + Real.negMulLog (3 / 4)) / Real.log 2 := by
  rw [bernQuarter, entropy_map_uniform_fin, Fintype.sum_bool]
  have hcT : (Finset.univ.filter fun k : Fin 4 => decide (k.val = 0) = true).card = 1 := by decide
  have hcF : (Finset.univ.filter fun k : Fin 4 => decide (k.val = 0) = false).card = 3 := by decide
  rw [hcT, hcF]
  norm_num

private theorem entropy_bernQuarter_not_logb_nat :
    ¬ ∃ m : ℕ, 1 ≤ m ∧ entropy bernQuarter = Real.logb 2 (m : ℝ) := by
  rintro ⟨m, hm1, hlog⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hmul : 4 * (entropy bernQuarter * Real.log 2) = Real.log (256 / 27) := by
    rw [entropy_bernQuarter_eq, div_mul_cancel₀ _ hlog2.ne']
    simp only [Real.negMulLog]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have h256 : Real.log (256 : ℝ) = 4 * Real.log 4 := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    have h27 : Real.log (27 : ℝ) = 3 * Real.log 3 := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith
  have hm_eq : Real.log ((m : ℝ) ^ (4 : ℕ)) = Real.log (256 / 27) := by
    rw [Real.log_pow, ← hmul, hlog, Real.logb, div_mul_cancel₀ _ hlog2.ne']
    ring
  have hpow : (m : ℝ) ^ (4 : ℕ) = 256 / 27 :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hm_pos 4)) (Set.mem_Ioi.mpr (by norm_num)) hm_eq
  have hnat : 27 * m ^ 4 = 256 := by
    have hr : ((27 * m ^ 4 : ℕ) : ℝ) = ((256 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hr
  omega

/-- Necessity of `hh : h ∈ EntropicRegion n` in `entropic_xor3_eq_logb_nat`:
the half-bit XOR-3 polymatroid satisfies all seven equations at `c = 1 / 2`, yet `√2 ∉ ℕ`. -/
theorem entropicXor3_drop_entropic :
    ∃ (h : Finset (Fin 3) → ℝ) (c : ℝ),
      h ∉ EntropicRegion 3 ∧
      h {0} = c ∧ h {1} = c ∧ h {2} = c ∧
      h ({0} ∪ {1}) = 2 * c ∧ h ({0} ∪ {2}) = 2 * c ∧
      h ({1} ∪ {2}) = 2 * c ∧ h ({0} ∪ {1} ∪ {2}) = 2 * c ∧
      ¬ ∃ m : ℕ, 1 ≤ m ∧ c = Real.logb 2 (m : ℝ) := by
  let h : Finset (Fin 3) → ℝ := fun S => if S = ∅ then 0 else if S.card = 1 then 1 / 2 else 1
  have hfail : ¬ ∃ m : ℕ, 1 ≤ m ∧ (1 / 2 : ℝ) = Real.logb 2 (m : ℝ) := by
    rintro ⟨m, hm1, hlog⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hmlog : Real.log ((m : ℝ) ^ (2 : ℕ)) = Real.log 2 := by
      rw [Real.log_pow]
      rw [Real.logb, eq_div_iff hlog2.ne'] at hlog
      push_cast
      linarith
    have hm2 : m ^ 2 = 2 := by
      have hr := Real.log_injOn_pos (Set.mem_Ioi.mpr (pow_pos hm_pos 2))
        (Set.mem_Ioi.mpr zero_lt_two) hmlog
      exact_mod_cast hr
    rcases m with _ | _ | m
    · norm_num at hm2
    · norm_num at hm2
    · simp only [pow_two, add_mul, mul_add] at hm2
      omega
  have hsingle : ∀ S : Finset (Fin 3), S ≠ ∅ → S.card = 1 → h S = 1 / 2 := fun S hne hc => by
    simp [h, hne, hc]
  have hge2 : ∀ S : Finset (Fin 3), S ≠ ∅ → S.card ≠ 1 → h S = 2 * (1 / 2) := fun S hne hc => by
    simp only [h, hne, hc, ↓reduceIte]
    norm_num
  have h0 : h {0} = 1 / 2 := hsingle {0} (by decide) (by decide)
  have h1 : h {1} = 1 / 2 := hsingle {1} (by decide) (by decide)
  have h2 : h {2} = 1 / 2 := hsingle {2} (by decide) (by decide)
  have h01 : h ({0} ∪ {1}) = 2 * (1 / 2) := hge2 ({0} ∪ {1}) (by decide) (by decide)
  have h02 : h ({0} ∪ {2}) = 2 * (1 / 2) := hge2 ({0} ∪ {2}) (by decide) (by decide)
  have h12 : h ({1} ∪ {2}) = 2 * (1 / 2) := hge2 ({1} ∪ {2}) (by decide) (by decide)
  have h012 : h ({0} ∪ {1} ∪ {2}) = 2 * (1 / 2) := hge2 ({0} ∪ {1} ∪ {2}) (by decide) (by decide)
  exact ⟨h, 1 / 2,
    fun hh => hfail (entropic_xor3_eq_logb_nat hh (1 / 2) h0 h1 h2 h01 h02 h12 h012),
    h0, h1, h2, h01, h02, h12, h012, hfail⟩

private theorem pmf_prod_map_fst {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.bind fun a => q.map (a, ·)).map Prod.fst = p := by
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  simp only [show ∀ a : α, (fun _ : β => a) = Function.const β a from fun _ => rfl,
    PMF.map_const, PMF.bind_pure]

private theorem pmf_prod_map_snd {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.bind fun a => q.map (a, ·)).map Prod.snd = q := by
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  simp only [show (fun x : β => x) = id from rfl, PMF.map_id, PMF.bind_const]

private noncomputable def bernQuarter2 : PMF (Bool × Bool) :=
  bernQuarter.bind fun a => bernQuarter.map (a, ·)

private theorem entropy_bernQuarter2 : entropy bernQuarter2 = 2 * entropy bernQuarter := by
  rw [bernQuarter2, entropy_prod]
  ring

private theorem pmf_prod3_proj {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → γ) :
    (p.bind fun a => q.map (a, ·)).map (fun x => (f x.1, x.2)) =
      (p.map f).bind fun c => q.map (c, ·) := by
  simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]

private theorem entVec_map_singleton {n : ℕ} {α : Type*} {β : Fin n → Type*}
    [∀ i, Finite (β i)] (Q : PMF α) (f : α → ∀ i, β i) (i : Fin n) :
    entVec (Q.map f) {i} = entropy (Q.map fun x => f x i) := by
  classical
  let _ : ∀ j, Fintype (β j) := fun j => Fintype.ofFinite (β j)
  rw [entVec_singleton, PMF.map_comp]
  rfl

private theorem entVec_map_pair {n : ℕ} {α : Type*} {β : Fin n → Type*}
    [∀ i, Finite (β i)] (Q : PMF α) (f : α → ∀ i, β i) (i j : Fin n) :
    entVec (Q.map f) ({i} ∪ {j}) = entropy (Q.map fun x => (f x i, f x j)) := by
  classical
  let _ : ∀ k, Fintype (β k) := fun k => Fintype.ofFinite (β k)
  rw [Finset.singleton_union, entVec_pair, PMF.map_comp]
  rfl

/-- Necessity of `hi : h {i} = c` in `entropic_xor3_eq_logb_nat`:
taking independent `X₁, X₂ ~ bernQuarter` and `X₀ = (X₁, X₂)` yields an entropic vector satisfying
all six remaining equations at `c = entropy bernQuarter` (which is not `log₂ m`), while
`h {0} = 2 * c ≠ c`. -/
theorem entropicXor3_drop_single :
    ∃ (h : Finset (Fin 3) → ℝ) (c : ℝ),
      h ∈ EntropicRegion 3 ∧
      h {0} ≠ c ∧ h {1} = c ∧ h {2} = c ∧
      h ({0} ∪ {1}) = 2 * c ∧ h ({0} ∪ {2}) = 2 * c ∧
      h ({1} ∪ {2}) = 2 * c ∧ h ({0} ∪ {1} ∪ {2}) = 2 * c ∧
      ¬ ∃ m : ℕ, 1 ≤ m ∧ c = Real.logb 2 (m : ℝ) := by
  let mk : Bool × Bool → Fin 3 → Bool × Bool := fun p r =>
    match r.val with | 0 => p | 1 => (p.1, false) | _ => (p.2, false)
  let P : PMF (Fin 3 → Bool × Bool) := bernQuarter2.map mk
  have hpair_emb : ∀ (proj : Bool × Bool → Bool),
      bernQuarter2.map proj = bernQuarter →
      entropy (bernQuarter2.map fun p => (proj p, false)) = entropy bernQuarter := fun proj hp => by
    rw [show (fun p => (proj p, false)) = (fun b : Bool => (b, false)) ∘ proj from rfl,
      ← PMF.map_comp, hp, entropy_map_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  have h1 : entVec P {1} = entropy bernQuarter := by
    rw [entVec_map_singleton]
    exact hpair_emb Prod.fst (pmf_prod_map_fst bernQuarter bernQuarter)
  have h2 : entVec P {2} = entropy bernQuarter := by
    rw [entVec_map_singleton]
    exact hpair_emb Prod.snd (pmf_prod_map_snd bernQuarter bernQuarter)
  have h01 : entVec P ({0} ∪ {1}) = 2 * entropy bernQuarter := by
    rw [entVec_map_pair, entropy_map_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      entropy_bernQuarter2]
  have h02 : entVec P ({0} ∪ {2}) = 2 * entropy bernQuarter := by
    rw [entVec_map_pair, entropy_map_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      entropy_bernQuarter2]
  have h12 : entVec P ({1} ∪ {2}) = 2 * entropy bernQuarter := by
    rw [entVec_map_pair, entropy_map_of_injective _ (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => by
      change ((a₁, false), (b₁, false)) = ((a₂, false), (b₂, false)) at h
      cases h
      rfl), entropy_bernQuarter2]
  have h012 : entVec P ({0} ∪ {1} ∪ {2}) = 2 * entropy bernQuarter := by
    rw [Finset.union_assoc, Finset.singleton_union, Finset.singleton_union, entVec_triple,
      PMF.map_comp, entropy_map_of_injective _ (fun _ _ h => congrArg Prod.fst h),
      entropy_bernQuarter2]
  have hmem : entVec P ∈ EntropicRegion 3 := ⟨fun _ => Bool × Bool, inferInstance, P, rfl⟩
  exact ⟨entVec P, entropy bernQuarter, hmem,
    fun h0 => entropy_bernQuarter_not_logb_nat
      (entropic_xor3_eq_logb_nat hmem _ h0 h1 h2 h01 h02 h12 h012),
    h1, h2, h01, h02, h12, h012, entropy_bernQuarter_not_logb_nat⟩

/-- Necessity of `hij : h ({i} ∪ {j}) = 2 * c` in `entropic_xor3_eq_logb_nat`:
taking independent `X₁, X₂ ~ bernQuarter` and `X₀ = X₁` yields an entropic vector satisfying all
six remaining equations at `c = entropy bernQuarter`, while `h ({0} ∪ {1}) = c ≠ 2 * c`. -/
theorem entropicXor3_drop_pair :
    ∃ (h : Finset (Fin 3) → ℝ) (c : ℝ),
      h ∈ EntropicRegion 3 ∧
      h {0} = c ∧ h {1} = c ∧ h {2} = c ∧
      h ({0} ∪ {1}) ≠ 2 * c ∧ h ({0} ∪ {2}) = 2 * c ∧
      h ({1} ∪ {2}) = 2 * c ∧ h ({0} ∪ {1} ∪ {2}) = 2 * c ∧
      ¬ ∃ m : ℕ, 1 ≤ m ∧ c = Real.logb 2 (m : ℝ) := by
  let P : PMF (Fin 3 → Bool) := bernQuarter2.map fun p r => if r.val = 2 then p.2 else p.1
  have h0 : entVec P {0} = entropy bernQuarter := by
    rw [entVec_map_singleton]
    exact congrArg entropy (pmf_prod_map_fst bernQuarter bernQuarter)
  have h1 : entVec P {1} = entropy bernQuarter := by
    rw [entVec_map_singleton]
    exact congrArg entropy (pmf_prod_map_fst bernQuarter bernQuarter)
  have h2 : entVec P {2} = entropy bernQuarter := by
    rw [entVec_map_singleton]
    exact congrArg entropy (pmf_prod_map_snd bernQuarter bernQuarter)
  have h02 : entVec P ({0} ∪ {2}) = 2 * entropy bernQuarter := by
    rw [entVec_map_pair]
    change entropy (bernQuarter2.map id) = 2 * entropy bernQuarter
    rw [PMF.map_id, entropy_bernQuarter2]
  have h12 : entVec P ({1} ∪ {2}) = 2 * entropy bernQuarter := by
    rw [entVec_map_pair]
    change entropy (bernQuarter2.map id) = 2 * entropy bernQuarter
    rw [PMF.map_id, entropy_bernQuarter2]
  have h012 : entVec P ({0} ∪ {1} ∪ {2}) = 2 * entropy bernQuarter := by
    rw [Finset.union_assoc, Finset.singleton_union, Finset.singleton_union, entVec_triple,
      PMF.map_comp,
      entropy_map_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by
        simp only [Function.comp_def, Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.2), entropy_bernQuarter2]
  have hmem : entVec P ∈ EntropicRegion 3 := ⟨fun _ => Bool, inferInstance, P, rfl⟩
  exact ⟨entVec P, entropy bernQuarter, hmem, h0, h1, h2,
    fun h01 => entropy_bernQuarter_not_logb_nat
      (entropic_xor3_eq_logb_nat hmem _ h0 h1 h2 h01 h02 h12 h012),
    h02, h12, h012, entropy_bernQuarter_not_logb_nat⟩

/-- Necessity of `hijk : h ({i} ∪ {j} ∪ {k}) = 2 * c` in `entropic_xor3_eq_logb_nat`:
taking three i.i.d. `bernQuarter` variables yields an entropic vector satisfying all six singleton
and pairwise equations at `c = entropy bernQuarter`, while `h ({0} ∪ {1} ∪ {2}) = 3 * c ≠ 2 * c`. -/
theorem entropicXor3_drop_triple :
    ∃ (h : Finset (Fin 3) → ℝ) (c : ℝ),
      h ∈ EntropicRegion 3 ∧
      h {0} = c ∧ h {1} = c ∧ h {2} = c ∧
      h ({0} ∪ {1}) = 2 * c ∧ h ({0} ∪ {2}) = 2 * c ∧
      h ({1} ∪ {2}) = 2 * c ∧ h ({0} ∪ {1} ∪ {2}) ≠ 2 * c ∧
      ¬ ∃ m : ℕ, 1 ≤ m ∧ c = Real.logb 2 (m : ℝ) := by
  let Q3 : PMF ((Bool × Bool) × Bool) := bernQuarter2.bind fun ab => bernQuarter.map (ab, ·)
  let P : PMF (Fin 3 → Bool) := Q3.map fun t r =>
    match r.val with | 0 => t.1.1 | 1 => t.1.2 | _ => t.2
  have h01_sing (i : Fin 2) : entVec P {i.castSucc} = entropy bernQuarter := by
    rw [entVec_map_singleton]
    fin_cases i
    · change entropy (Q3.map (Prod.fst ∘ Prod.fst)) = entropy bernQuarter
      rw [← PMF.map_comp, pmf_prod_map_fst, bernQuarter2, pmf_prod_map_fst]
    · change entropy (Q3.map (Prod.snd ∘ Prod.fst)) = entropy bernQuarter
      rw [← PMF.map_comp, pmf_prod_map_fst, bernQuarter2, pmf_prod_map_snd]
  have h2 : entVec P {2} = entropy bernQuarter := by
    rw [entVec_map_singleton]
    exact congrArg entropy (pmf_prod_map_snd bernQuarter2 bernQuarter)
  have h01 : entVec P ({0} ∪ {1}) = 2 * entropy bernQuarter := by
    rw [entVec_map_pair]
    change entropy (Q3.map Prod.fst) = 2 * entropy bernQuarter
    rw [pmf_prod_map_fst, entropy_bernQuarter2]
  have hpair2 (i : Fin 2) : entVec P ({i.castSucc} ∪ {2}) = 2 * entropy bernQuarter := by
    rw [entVec_map_pair]
    fin_cases i
    · change entropy (Q3.map fun t => (t.1.1, t.2)) = 2 * entropy bernQuarter
      rw [pmf_prod3_proj, bernQuarter2, pmf_prod_map_fst, ← bernQuarter2, entropy_bernQuarter2]
    · change entropy (Q3.map fun t => (t.1.2, t.2)) = 2 * entropy bernQuarter
      rw [pmf_prod3_proj, bernQuarter2, pmf_prod_map_snd, ← bernQuarter2, entropy_bernQuarter2]
  have hmem : entVec P ∈ EntropicRegion 3 := ⟨fun _ => Bool, inferInstance, P, rfl⟩
  exact ⟨entVec P, entropy bernQuarter, hmem, h01_sing 0, h01_sing 1, h2, h01, hpair2 0, hpair2 1,
    fun h012 => entropy_bernQuarter_not_logb_nat
      (entropic_xor3_eq_logb_nat hmem _ (h01_sing 0) (h01_sing 1) h2 h01
        (hpair2 0) (hpair2 1) h012),
    entropy_bernQuarter_not_logb_nat⟩

/-- Necessity of `hh : h ∈ AlmostEntropicCone n` in `ingleton_of_condMutualInfo_eq_zero`:
the Vámos matroid rank vector `vamosRankVec` is a Shannon polymatroid satisfying both
`I({2, 3}; {4, 5} | {6, 7}) = 0` and `I({6, 7}; {2, 3} | {4, 5}) = 0`, yet
`ingletonExpr = -1 < 0`. -/
theorem condIngleton_drop_almostEntropic :
    ∃ (h : Finset (Fin 8) → ℝ) (A B C D : Finset (Fin 8)),
      IsPolymatroid h ∧
      h ∉ AlmostEntropicCone 8 ∧
      vecCondMutualInfo h C D A = 0 ∧
      vecCondMutualInfo h A C D = 0 ∧
      ¬ (0 ≤ ingletonExpr h C D A B) := by
  let h := Cslib.Crypto.Protocols.SecretSharing.vamosRankVec
  have h1 : vecCondMutualInfo h {2, 3} {4, 5} {6, 7} = 0 := by
    unfold vecCondMutualInfo h Cslib.Crypto.Protocols.SecretSharing.vamosRankVec
    have hu1 : ({2, 3} : Finset (Fin 8)) ∪ {6, 7} = {2, 3, 6, 7} := by decide
    have hu2 : ({4, 5} : Finset (Fin 8)) ∪ {6, 7} = {4, 5, 6, 7} := by decide
    have hu3 : ({2, 3} : Finset (Fin 8)) ∪ {4, 5} ∪ {6, 7} = {2, 3, 4, 5, 6, 7} := by decide
    rw [hu1, hu2, hu3]
    have r1 : Cslib.Crypto.Protocols.SecretSharing.vamosRank {2, 3, 6, 7} = 3 := by decide
    have r2 : Cslib.Crypto.Protocols.SecretSharing.vamosRank {4, 5, 6, 7} = 3 := by decide
    have r3 : Cslib.Crypto.Protocols.SecretSharing.vamosRank {2, 3, 4, 5, 6, 7} = 4 := by decide
    have r4 : Cslib.Crypto.Protocols.SecretSharing.vamosRank {6, 7} = 2 := by decide
    rw [r1, r2, r3, r4]
    norm_num
  have h2 : vecCondMutualInfo h {6, 7} {2, 3} {4, 5} = 0 := by
    unfold vecCondMutualInfo h Cslib.Crypto.Protocols.SecretSharing.vamosRankVec
    have hu1 : ({6, 7} : Finset (Fin 8)) ∪ {4, 5} = {4, 5, 6, 7} := by decide
    have hu2 : ({2, 3} : Finset (Fin 8)) ∪ {4, 5} = {2, 3, 4, 5} := by decide
    have hu3 : ({6, 7} : Finset (Fin 8)) ∪ {2, 3} ∪ {4, 5} = {2, 3, 4, 5, 6, 7} := by decide
    rw [hu1, hu2, hu3]
    have r1 : Cslib.Crypto.Protocols.SecretSharing.vamosRank {4, 5, 6, 7} = 3 := by decide
    have r2 : Cslib.Crypto.Protocols.SecretSharing.vamosRank {2, 3, 4, 5} = 3 := by decide
    have r3 : Cslib.Crypto.Protocols.SecretSharing.vamosRank {2, 3, 4, 5, 6, 7} = 4 := by decide
    have r4 : Cslib.Crypto.Protocols.SecretSharing.vamosRank {4, 5} = 2 := by decide
    rw [r1, r2, r3, r4]
    norm_num
  have hfail : ¬ (0 ≤ ingletonExpr h {2, 3} {4, 5} {6, 7} {0, 1}) := by
    unfold ingletonExpr vecCondMutualInfo vecMutualInfo h
      Cslib.Crypto.Protocols.SecretSharing.vamosRankVec
    have ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ :
        (({2, 3} : Finset (Fin 8)) ∪ {6, 7} = {2, 3, 6, 7}) ∧
        (({4, 5} : Finset (Fin 8)) ∪ {6, 7} = {4, 5, 6, 7}) ∧
        (({2, 3} : Finset (Fin 8)) ∪ {4, 5} ∪ {6, 7} = {2, 3, 4, 5, 6, 7}) ∧
        (({2, 3} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 2, 3}) ∧
        (({4, 5} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 4, 5}) ∧
        (({2, 3} : Finset (Fin 8)) ∪ {4, 5} ∪ {0, 1} = {0, 1, 2, 3, 4, 5}) ∧
        (({6, 7} : Finset (Fin 8)) ∪ {0, 1} = {0, 1, 6, 7}) ∧
        (({2, 3} : Finset (Fin 8)) ∪ {4, 5} = {2, 3, 4, 5}) := by decide
    rw [u1, u2, u3, u4, u5, u6, u7, u8]
    have ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12⟩ :
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {2, 3, 6, 7} = 3 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {4, 5, 6, 7} = 3 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {2, 3, 4, 5, 6, 7} = 4 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {6, 7} = 2 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {0, 1, 2, 3} = 3 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {0, 1, 4, 5} = 3 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {0, 1, 2, 3, 4, 5} = 4 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {0, 1} = 2 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {0, 1, 6, 7} = 4 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {2, 3} = 2 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {4, 5} = 2 ∧
        Cslib.Crypto.Protocols.SecretSharing.vamosRank {2, 3, 4, 5} = 3 := by decide
    rw [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12]
    norm_num
  exact ⟨h, {6, 7}, {0, 1}, {2, 3}, {4, 5},
    Cslib.Crypto.Protocols.SecretSharing.vamosRankVec_isPolymatroid,
    fun hh => hfail (ingleton_of_condMutualInfo_eq_zero hh {6, 7} {0, 1} {2, 3} {4, 5} h1 h2),
    h1, h2, hfail⟩

/-- Helper evaluating a single-coordinate entropy of a uniform `Fin m` law on `Fin 4 → Bool`. -/
private theorem entVec_uniform_single {m : ℕ} [NeZero m] (t : Fin m → Fin 4 → Bool) (i : Fin 4)
    (cT cF : ℕ)
    (hT : (Finset.univ.filter fun k : Fin m => t k i = true).card = cT := by decide)
    (hF : (Finset.univ.filter fun k : Fin m => t k i = false).card = cF := by decide) :
    entVec ((uniformOfFintype (Fin m)).map t) {i} =
      (Real.negMulLog ((cT : ℝ) / m) + Real.negMulLog ((cF : ℝ) / m)) / Real.log 2 := by
  rw [entVec_singleton, PMF.map_comp, entropy_map_uniform_fin, Fintype.sum_bool]
  simp only [Function.comp_def, hT, hF]

/-- Helper evaluating a two-coordinate entropy of a uniform `Fin m` law on `Fin 4 → Bool`. -/
private theorem entVec_uniform_pair {m : ℕ} [NeZero m] (t : Fin m → Fin 4 → Bool) (i j : Fin 4)
    (cTT cTF cFT cFF : ℕ)
    (hTT : (Finset.univ.filter fun k : Fin m =>
      (t k i, t k j) = (true, true)).card = cTT := by decide)
    (hTF : (Finset.univ.filter fun k : Fin m =>
      (t k i, t k j) = (true, false)).card = cTF := by decide)
    (hFT : (Finset.univ.filter fun k : Fin m =>
      (t k i, t k j) = (false, true)).card = cFT := by decide)
    (hFF : (Finset.univ.filter fun k : Fin m =>
      (t k i, t k j) = (false, false)).card = cFF := by decide) :
    entVec ((uniformOfFintype (Fin m)).map t) ({i} ∪ {j}) =
      (Real.negMulLog ((cTT : ℝ) / m) + Real.negMulLog ((cTF : ℝ) / m) +
        Real.negMulLog ((cFT : ℝ) / m) + Real.negMulLog ((cFF : ℝ) / m)) / Real.log 2 := by
  rw [Finset.singleton_union, entVec_pair, PMF.map_comp, entropy_map_uniform_fin,
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Function.comp_def, hTT, hTF, hFT, hFF]
  ring

/-- Helper evaluating a three-coordinate entropy of a uniform `Fin m` law on `Fin 4 → Bool`. -/
private theorem entVec_uniform_triple {m : ℕ} [NeZero m] (t : Fin m → Fin 4 → Bool)
    (i j k : Fin 4) (cTTT cTTF cTFT cTFF cFTT cFTF cFFT cFFF : ℕ)
    (hTTT : (Finset.univ.filter fun u : Fin m =>
      (t u i, t u j, t u k) = (true, true, true)).card = cTTT := by decide)
    (hTTF : (Finset.univ.filter fun u : Fin m =>
      (t u i, t u j, t u k) = (true, true, false)).card = cTTF := by decide)
    (hTFT : (Finset.univ.filter fun u : Fin m =>
      (t u i, t u j, t u k) = (true, false, true)).card = cTFT := by decide)
    (hTFF : (Finset.univ.filter fun u : Fin m =>
      (t u i, t u j, t u k) = (true, false, false)).card = cTFF := by decide)
    (hFTT : (Finset.univ.filter fun u : Fin m =>
      (t u i, t u j, t u k) = (false, true, true)).card = cFTT := by decide)
    (hFTF : (Finset.univ.filter fun u : Fin m =>
      (t u i, t u j, t u k) = (false, true, false)).card = cFTF := by decide)
    (hFFT : (Finset.univ.filter fun u : Fin m =>
      (t u i, t u j, t u k) = (false, false, true)).card = cFFT := by decide)
    (hFFF : (Finset.univ.filter fun u : Fin m =>
      (t u i, t u j, t u k) = (false, false, false)).card = cFFF := by decide) :
    entVec ((uniformOfFintype (Fin m)).map t) ({i} ∪ {j} ∪ {k}) =
      (Real.negMulLog ((cTTT : ℝ) / m) + Real.negMulLog ((cTTF : ℝ) / m) +
        Real.negMulLog ((cTFT : ℝ) / m) + Real.negMulLog ((cTFF : ℝ) / m) +
        Real.negMulLog ((cFTT : ℝ) / m) + Real.negMulLog ((cFTF : ℝ) / m) +
        Real.negMulLog ((cFFT : ℝ) / m) + Real.negMulLog ((cFFF : ℝ) / m)) / Real.log 2 := by
  rw [Finset.union_assoc, Finset.singleton_union, Finset.singleton_union, entVec_triple,
    PMF.map_comp, entropy_map_uniform_fin, Fintype.sum_prod_type, Fintype.sum_bool,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Function.comp_def, hTTT, hTTF, hTFT, hTFF, hFTT, hFTF, hFFT, hFFF]
  ring

private theorem ingletonExpr_expand (h : Finset (Fin 4) → ℝ) :
    ingletonExpr h {2} {3} {0} {1} =
      h ({2} ∪ {0}) + h ({3} ∪ {0}) + h ({2} ∪ {1}) + h ({3} ∪ {1}) + h ({2} ∪ {3}) -
      h ({0} ∪ {1}) - h {2} - h {3} - h ({2} ∪ {3} ∪ {0}) - h ({2} ∪ {3} ∪ {1}) := by
  unfold ingletonExpr vecCondMutualInfo vecMutualInfo
  ring

private theorem negMulLog_div_two_pow (a : ℝ) (ha : a ≠ 0) (k : ℕ) :
    Real.negMulLog (a / (2 : ℝ) ^ k) = -(a / (2 : ℝ) ^ k) * (Real.log a - k * Real.log 2) := by
  rw [Real.negMulLog, Real.log_div ha (by positivity), Real.log_pow]

/-- Necessity of `h2 : vecCondMutualInfo h A C D = 0` in `ingleton_of_condMutualInfo_eq_zero`:
the uniform 4-atom Kaced–Romashchenko distribution (`ε = 1 / 4`) lies in `AlmostEntropicCone 4`
and satisfies `I({2}; {3} | {0}) = 0`, yet `ingletonExpr = (3 log 3 - 5 log 2) / (2 log 2) < 0`
(since `3 ^ 3 = 27 < 32 = 2 ^ 5`). -/
theorem condIngleton_drop_second_cmi :
    ∃ (h : Finset (Fin 4) → ℝ) (A B C D : Finset (Fin 4)),
      h ∈ AlmostEntropicCone 4 ∧
      vecCondMutualInfo h C D A = 0 ∧
      vecCondMutualInfo h A C D ≠ 0 ∧
      ¬ (0 ≤ ingletonExpr h C D A B) := by
  let t : Fin 4 → Fin 4 → Bool := fun k r =>
    match k.val with
    | 0 => false
    | 1 => decide (r.val = 0 ∨ r.val = 3)
    | 2 => decide (r.val = 1 ∨ r.val = 2)
    | _ => decide (r.val = 0 ∨ r.val = 1)
  let h := entVec ((uniformOfFintype (Fin 4)).map t)
  have hcmi1 : vecCondMutualInfo h {2} {3} {0} = 0 := by
    unfold vecCondMutualInfo h
    rw [entVec_uniform_pair t 2 0 0 1 2 1, entVec_uniform_pair t 3 0 1 0 1 2,
      entVec_uniform_triple t 2 3 0 0 0 0 1 1 0 1 1, entVec_uniform_single t 0 2 2]
    norm_num [Real.negMulLog_zero]
    ring
  have hfail : ¬ (0 ≤ ingletonExpr h {2} {3} {0} {1}) := by
    rw [ingletonExpr_expand]
    dsimp only [h]
    rw [entVec_uniform_pair t 2 0 0 1 2 1, entVec_uniform_pair t 3 0 1 0 1 2,
      entVec_uniform_pair t 2 1 1 0 1 2, entVec_uniform_pair t 3 1 0 1 2 1,
      entVec_uniform_pair t 2 3 0 1 1 2, entVec_uniform_pair t 0 1 1 1 1 1,
      entVec_uniform_single t 2 1 3, entVec_uniform_single t 3 1 3,
      entVec_uniform_triple t 2 3 0 0 0 0 1 1 0 1 1,
      entVec_uniform_triple t 2 3 1 0 0 1 0 0 1 1 1]
    norm_num [Real.negMulLog_zero]
    have hlt : 3 * Real.log 3 < 5 * Real.log 2 := by
      simpa [Real.log_pow] using Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ (3 : ℕ))
        (by norm_num : (3 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (5 : ℕ))
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have h12 := negMulLog_div_two_pow 1 one_ne_zero 1
    have h14 := negMulLog_div_two_pow 1 one_ne_zero 2
    have h34 := negMulLog_div_two_pow 3 (by norm_num) 2
    norm_num [Real.log_one] at h12 h14 h34
    rw [h12, h14, h34, ← sub_neg]
    have hneg : (3 * Real.log 3 - 5 * Real.log 2) / (2 * Real.log 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    convert hneg using 1
    ring
  have halm : h ∈ AlmostEntropicCone 4 :=
    subset_closure ⟨fun _ => Bool, inferInstance, (uniformOfFintype (Fin 4)).map t, rfl⟩
  exact ⟨h, {0}, {1}, {2}, {3}, halm, hcmi1,
    fun hcmi2 => hfail (ingleton_of_condMutualInfo_eq_zero halm {0} {1} {2} {3} hcmi1 hcmi2), hfail⟩

/-- Necessity of `h1 : vecCondMutualInfo h C D A = 0` in `ingleton_of_condMutualInfo_eq_zero`:
a uniform 8-element binary distribution (5 distinct atoms with weights `1/8, 1/8, 1/8, 1/8, 1/2`)
lies in `AlmostEntropicCone 4` and satisfies `I({0}; {2} | {3}) = 0`, yet
`ingletonExpr = (18 log 2 + 3 log 3 - 10 log 5) / (8 log 2) < 0`
(since `2 ^ 18 * 3 ^ 3 = 7077888 < 9765625 = 5 ^ 10`). -/
theorem condIngleton_drop_first_cmi :
    ∃ (h : Finset (Fin 4) → ℝ) (A B C D : Finset (Fin 4)),
      h ∈ AlmostEntropicCone 4 ∧
      vecCondMutualInfo h C D A ≠ 0 ∧
      vecCondMutualInfo h A C D = 0 ∧
      ¬ (0 ≤ ingletonExpr h C D A B) := by
  let t : Fin 8 → Fin 4 → Bool := fun k r =>
    match k.val with
    | 0 => false
    | 1 => decide (r.val = 2)
    | 2 => decide (r.val = 0 ∨ r.val = 1)
    | 3 => decide (r.val = 0 ∨ r.val = 2)
    | _ => decide (r.val = 1 ∨ r.val = 3)
  let h := entVec ((uniformOfFintype (Fin 8)).map t)
  have h12 := negMulLog_div_two_pow 1 one_ne_zero 1
  have h14 := negMulLog_div_two_pow 1 one_ne_zero 2
  have h18 := negMulLog_div_two_pow 1 one_ne_zero 3
  norm_num [Real.log_one] at h12 h14 h18
  have hcmi2 : vecCondMutualInfo h {0} {2} {3} = 0 := by
    unfold vecCondMutualInfo h
    rw [entVec_uniform_pair t 0 3 0 2 4 2, entVec_uniform_pair t 2 3 0 2 4 2,
      entVec_uniform_triple t 0 2 3 0 1 0 1 0 1 4 1, entVec_uniform_single t 3 4 4]
    norm_num [Real.negMulLog_zero]
    rw [h12, h14, h18]
    ring
  have hfail : ¬ (0 ≤ ingletonExpr h {2} {3} {0} {1}) := by
    rw [ingletonExpr_expand]
    dsimp only [h]
    rw [entVec_uniform_pair t 2 0 1 1 1 5, entVec_uniform_pair t 3 0 0 4 2 2,
      entVec_uniform_pair t 2 1 0 2 5 1, entVec_uniform_pair t 3 1 4 0 1 3,
      entVec_uniform_pair t 2 3 0 2 4 2, entVec_uniform_pair t 0 1 1 1 4 2,
      entVec_uniform_single t 2 2 6, entVec_uniform_single t 3 4 4,
      entVec_uniform_triple t 2 3 0 0 0 1 1 0 4 1 1,
      entVec_uniform_triple t 2 3 1 0 0 0 2 4 0 1 1]
    norm_num [Real.negMulLog_zero]
    have hlt : 18 * Real.log 2 + 3 * Real.log 3 < 10 * Real.log 5 := by
      simpa [Real.log_mul, Real.log_pow] using Real.log_lt_log
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ (18 : ℕ) * (3 : ℝ) ^ (3 : ℕ))
        (by norm_num : (2 : ℝ) ^ (18 : ℕ) * (3 : ℝ) ^ (3 : ℕ) < (5 : ℝ) ^ (10 : ℕ))
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have h34 := negMulLog_div_two_pow 3 (by norm_num) 2
    have h38 := negMulLog_div_two_pow 3 (by norm_num) 3
    have h58 := negMulLog_div_two_pow 5 (by norm_num) 3
    norm_num at h34 h38 h58
    rw [h12, h14, h18, h34, h38, h58, ← sub_neg]
    have hneg : (18 * Real.log 2 + 3 * Real.log 3 - 10 * Real.log 5) / (8 * Real.log 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    convert hneg using 1
    ring
  have halm : h ∈ AlmostEntropicCone 4 :=
    subset_closure ⟨fun _ => Bool, inferInstance, (uniformOfFintype (Fin 8)).map t, rfl⟩
  exact ⟨h, {0}, {1}, {2}, {3}, halm,
    fun hcmi1 => hfail (ingleton_of_condMutualInfo_eq_zero halm {0} {1} {2} {3} hcmi1 hcmi2),
    hcmi2, hfail⟩

end CslibFrontierTests.HypothesisTightness
