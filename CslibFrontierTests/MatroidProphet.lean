/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.Matroid.Intersection.Konig
import CslibFrontier.Probability.OptimalStopping.MatroidProphet
import CslibFrontier.Probability.OptimalStopping.ProphetSecretary

/-! Concrete checked witnesses for `MatroidProphet` and `ProphetSecretary`:
1. The 2-uniform matroid `U_{2, 3}` (isomorphic to the graphic matroid of the triangle `K_3`) with
   heterogeneous finite-support weights, computing `expectedOpt = 7/2` explicitly and instantiating
   the `1/2` multiple-choice prophet inequality for every arrival order `σ`.
2. A non-uniform unit-capacity partition matroid on `Fin 3` (`{0, 1}` in block 0, `{2}` in block
   1), verifying independence, dependence of `{0, 1}`, exact `expectedOpt = 9/2`, and the matroid
   prophet inequality for every arrival order `σ`.
3. The rank-1 uniform specialization on the classic 2-item tight family `{1, longShot k}`,
   pairing the `1/2` guarantee with the tight adversarial upper bound
   (`Prophet.exists_tightLaws_lt`).
4. Concrete Prophet Secretary witnesses on `{1, longShot 1}`, verifying `1/2 < 1 - e⁻¹`,
   instantiating the `1 - 1/e` bound, and proving that random arrival order achieves at least
   `5/4` while every adversarial-order stopping rule is capped at `1`. -/

namespace CslibFrontierTests.MatroidProphet

open Cslib.Algorithms.Lean.Matroid
open Cslib.Probability.PMF
open Cslib.Probability.OptimalStopping
open Cslib.Probability.OptimalStopping.Prophet
open Cslib.Probability.OptimalStopping.MatroidProphet
open Cslib.Probability.OptimalStopping.ProphetSecretary
open scoped ENNReal NNReal

private theorem inv_two : (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]

/-! ### Witness 1: `U_{2, 3}` (triangle graphic matroid / 2-uniform matroid on `Fin 3`) -/

/-- Heterogeneous independent weights on `Fin 3`: deterministic `2` and `1`, plus `longShot 1`
(`2` w.p. `1/2`, `0` w.p. `1/2`). -/
noncomputable def triLaws : Fin 3 → PMF ℝ≥0
  | ⟨0, _⟩ => PMF.pure 2
  | ⟨1, _⟩ => PMF.pure 1
  | ⟨2, _⟩ => longShot 1

private theorem optWeight_u23 (a b c : ℝ≥0) :
    optWeight (uniformMatroid (Fin 3) 2) (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))) =
      max (a + b) (max (a + c) (b + c)) := by
  classical
  set w : Fin 3 → ℝ≥0 := Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))
  have hw0 : w 0 = a := rfl
  have hw1 : w 1 = b := rfl
  have hw2 : w 2 = c := rfl
  apply le_antisymm
  · refine Finset.sup_le fun I hI => ?_
    have hcard : I.card ≤ 2 := uniformMatroid_indep_finset_iff.mp (Finset.mem_filter.mp hI).2
    have hsub : I ⊆ ({0, 1} : Finset (Fin 3)) ∨ I ⊆ ({0, 2} : Finset (Fin 3)) ∨
        I ⊆ ({1, 2} : Finset (Fin 3)) := by
      by_cases h0 : (0 : Fin 3) ∈ I
      · by_cases h1 : (1 : Fin 3) ∈ I
        · by_cases h2 : (2 : Fin 3) ∈ I
          · exfalso
            have hall : I = Finset.univ := by
              ext x; fin_cases x <;> simp [h0, h1, h2]
            rw [hall, Finset.card_univ, Fintype.card_fin] at hcard
            omega
          · left; intro x hx; fin_cases x <;> simp_all
        · right; left; intro x hx; fin_cases x <;> simp_all
      · right; right; intro x hx; fin_cases x <;> simp_all
    rcases hsub with h | h | h
    · exact (Finset.sum_le_sum_of_subset h).trans (by
        simp [hw0, hw1])
    · exact (Finset.sum_le_sum_of_subset h).trans (by
        simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hw0, hw2]
        exact le_trans (le_max_left _ _) (le_max_right _ _))
    · exact (Finset.sum_le_sum_of_subset h).trans (by
        simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hw1, hw2]
        exact le_trans (le_max_right _ _) (le_max_right _ _))
  · refine max_le ?_ (max_le ?_ ?_)
    · have h01 : (uniformMatroid (Fin 3) 2).Indep (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) :=
        uniformMatroid_indep_finset_iff.mpr (by decide)
      simpa [hw0, hw1] using sum_le_optWeight (w := w) h01
    · have h02 : (uniformMatroid (Fin 3) 2).Indep (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
        uniformMatroid_indep_finset_iff.mpr (by decide)
      simpa [hw0, hw2] using sum_le_optWeight (w := w) h02
    · have h12 : (uniformMatroid (Fin 3) 2).Indep (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) :=
        uniformMatroid_indep_finset_iff.mpr (by decide)
      simpa [hw1, hw2] using sum_le_optWeight (w := w) h12

/-- Exact offline expected optimum on `U_{2, 3}` with `triLaws`: `(4 + 3) / 2 = 7 / 2`. -/
theorem expectedOpt_u23_triLaws : expectedOpt (uniformMatroid (Fin 3) 2) triLaws = 7 / 2 := by
  rw [expectedOpt, piFintype_eq_map_piFin triLaws (Equiv.refl (Fin 3)), tsum_map_mul]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  have hpi : piFin (fun i : Fin 3 => triLaws i) =
      (PMF.pure (2 : ℝ≥0)).bind fun a =>
        ((PMF.pure (1 : ℝ≥0)).bind fun b =>
          ((longShot 1).bind fun c =>
            (PMF.pure Fin.elim0).map (Fin.cons c)).map (Fin.cons b)).map (Fin.cons a) := rfl
  rw [hpi, tsum_bind_mul, tsum_pure_mul, tsum_map_mul, tsum_bind_mul, tsum_pure_mul,
    tsum_map_mul, tsum_bind_mul, tsum_longShot_mul]
  simp only [tsum_map_mul, tsum_pure_mul, optWeight_u23, Nat.cast_one]
  have h1 : (max (2 + 1) (max (2 + (1 + 1)) (1 + (1 + 1))) : ℝ≥0) = 4 := by norm_num
  have h2 : (max (2 + 1) (max (2 + 0) (1 + 0)) : ℝ≥0) = 3 := by norm_num
  rw [h1, h2]
  norm_num

/-- Non-vacuous instantiation of the multiple-choice (`k = 2`) matroid prophet inequality on
`U_{2, 3}` for every arrival order `σ : Fin 3 ≃ Fin 3`. -/
theorem u23_triLaws_matroid_prophet (σ : Fin 3 ≃ Fin 3) :
    (7 / 2 : ℝ≥0∞) ≤
      2 * expectedOnlineWeight (uniformMatroid (Fin 3) 2)
        (balancedThreshold (uniformMatroid (Fin 3) 2) triLaws) triLaws σ ∧
    ∀ w, (onlineThresholdRun (uniformMatroid (Fin 3) 2)
      (balancedThreshold (uniformMatroid (Fin 3) 2) triLaws) w (arrivalList σ)).card ≤ 2 := by
  have hfin : expectedOpt (uniformMatroid (Fin 3) 2) triLaws ≠ ⊤ := by
    rw [expectedOpt_u23_triLaws]; finiteness
  have ⟨hbound, hcard⟩ := expectedOpt_uniformMatroid_le_two_mul 2 triLaws σ hfin
  have htop :
      (∑' w : Fin 3 → ℝ≥0, piFintype triLaws w *
        (((Finset.univ.filter fun I : Finset (Fin 3) => I.card ≤ 2).sup
          fun I => ∑ e ∈ I, w e : ℝ≥0) : ℝ≥0∞)) = 7 / 2 := by
    simpa [expectedOpt, optWeight, uniformMatroid_indep_finset_iff] using expectedOpt_u23_triLaws
  rw [htop] at hbound
  exact ⟨hbound, hcard⟩

/-! ### Witness 2: Non-uniform unit-capacity partition matroid on `Fin 3` -/

/-- Partition of `Fin 3` into two blocks: `{0, 1}` in block `0` and `{2}` in block `1`. -/
def part3 : Fin 3 → Fin 2
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- `{0, 1}` is dependent in `unitPartitionMatroid part3`, whereas `{0, 2}` is independent,
confirming this is a non-uniform matroid. -/
theorem unitPartitionMatroid_part3_nonuniform :
    ¬ (unitPartitionMatroid part3).Indep (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) ∧
    (unitPartitionMatroid part3).Indep (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
  constructor
  · intro h
    have := unitPartitionMatroid_indep_iff.mp h
      (by simp : (0 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
      (by simp : (1 : Fin 3) ∈ (({0, 1} : Finset (Fin 3)) : Set (Fin 3)))
      (by decide)
    exact (by decide : (0 : Fin 3) ≠ 1) this
  · rw [unitPartitionMatroid_indep_iff]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [part3]

/-- Independent weights on `Fin 3` for the partition matroid: `1` surely on `0`, `longShot 1` on
`1`, and `3` surely on `2`. -/
noncomputable def partLaws : Fin 3 → PMF ℝ≥0
  | ⟨0, _⟩ => PMF.pure 1
  | ⟨1, _⟩ => longShot 1
  | ⟨2, _⟩ => PMF.pure 3

private theorem optWeight_part3 (a b c : ℝ≥0) :
    optWeight (unitPartitionMatroid part3) (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))) =
      max a b + c := by
  classical
  set w : Fin 3 → ℝ≥0 := Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))
  have hw0 : w 0 = a := rfl
  have hw1 : w 1 = b := rfl
  have hw2 : w 2 = c := rfl
  apply le_antisymm
  · refine Finset.sup_le fun I hI => ?_
    have hind := unitPartitionMatroid_indep_iff.mp (Finset.mem_filter.mp hI).2
    have hnot01 : ¬ ((0 : Fin 3) ∈ I ∧ (1 : Fin 3) ∈ I) := by
      rintro ⟨h0, h1⟩
      exact (by decide : (0 : Fin 3) ≠ 1) (hind h0 h1 (by decide))
    by_cases h0 : (0 : Fin 3) ∈ I
    · have h1 : (1 : Fin 3) ∉ I := fun h => hnot01 ⟨h0, h⟩
      have hsub : I ⊆ ({0, 2} : Finset (Fin 3)) := by
        intro x hx; fin_cases x <;> simp_all
      exact (Finset.sum_le_sum_of_subset hsub).trans (by
        simp only [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hw0, hw2]
        gcongr; exact le_max_left a b)
    · have hsub : I ⊆ ({1, 2} : Finset (Fin 3)) := by
        intro x hx; fin_cases x <;> simp_all
      exact (Finset.sum_le_sum_of_subset hsub).trans (by
        simp only [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hw1, hw2]
        gcongr; exact le_max_right a b)
  · rw [← max_add_add_right]
    refine max_le ?_ ?_
    · have h02 := unitPartitionMatroid_part3_nonuniform.2
      simpa [hw0, hw2] using sum_le_optWeight (w := w) h02
    · have h12 : (unitPartitionMatroid part3).Indep (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
        rw [unitPartitionMatroid_indep_iff]
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [part3]
      simpa [hw1, hw2] using sum_le_optWeight (w := w) h12

/-- Exact offline expected optimum on `unitPartitionMatroid part3` with `partLaws`: `9 / 2`. -/
theorem expectedOpt_part3_partLaws : expectedOpt (unitPartitionMatroid part3) partLaws = 9 / 2 := by
  rw [expectedOpt, piFintype_eq_map_piFin partLaws (Equiv.refl (Fin 3)), tsum_map_mul]
  simp only [Equiv.refl_symm, Equiv.refl_apply]
  have hpi : piFin (fun i : Fin 3 => partLaws i) =
      (PMF.pure (1 : ℝ≥0)).bind fun a =>
        ((longShot 1).bind fun b =>
          ((PMF.pure (3 : ℝ≥0)).bind fun c =>
            (PMF.pure Fin.elim0).map (Fin.cons c)).map (Fin.cons b)).map (Fin.cons a) := rfl
  rw [hpi, tsum_bind_mul, tsum_pure_mul, tsum_map_mul, tsum_bind_mul, tsum_longShot_mul]
  simp only [tsum_map_mul, tsum_bind_mul, tsum_pure_mul, optWeight_part3, Nat.cast_one]
  have h1 : (max 1 (1 + 1) + 3 : ℝ≥0) = 5 := by norm_num
  have h2 : (max 1 0 + 3 : ℝ≥0) = 4 := by norm_num
  rw [h1, h2]
  norm_num

/-- Non-vacuous instantiation of the matroid prophet inequality on the non-uniform partition
matroid `unitPartitionMatroid part3` for every arrival order `σ`. -/
theorem part3_matroid_prophet (σ : Fin 3 ≃ Fin 3) :
    (9 / 2 : ℝ≥0∞) ≤
      2 * expectedOnlineWeight (unitPartitionMatroid part3)
        (balancedThreshold (unitPartitionMatroid part3) partLaws) partLaws σ ∧
    ∀ w, (unitPartitionMatroid part3).Indep
      ((onlineThresholdRun (unitPartitionMatroid part3)
        (balancedThreshold (unitPartitionMatroid part3) partLaws) w (arrivalList σ) : Finset _) :
        Set (Fin 3)) := by
  have hfin : expectedOpt (unitPartitionMatroid part3) partLaws ≠ ⊤ := by
    rw [expectedOpt_part3_partLaws]; finiteness
  have hbound := expectedOpt_le_two_mul_expectedOnlineWeight
    (unitPartitionMatroid part3) partLaws σ hfin
  rw [expectedOpt_part3_partLaws] at hbound
  exact ⟨hbound, fun w => onlineThresholdRun_indep _ _ w _⟩

/-! ### Witness 3: Rank-1 tightness on `{1, longShot k}` and Prophet Secretary beating `1/2` -/

/-- The classic 2-item prophet instance as a `Fin 2`-indexed family: `1` surely, then
`longShot k` (`k + 1` w.p. `1/(k + 1)` and `0` otherwise). -/
noncomputable def tightFamily (k : ℕ) : Fin 2 → PMF ℝ≥0
  | ⟨0, _⟩ => PMF.pure 1
  | ⟨1, _⟩ => longShot k

theorem ofFn_tightFamily (k : ℕ) : List.ofFn (tightFamily k) = tightLaws k := by
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, tightLaws_eq]
  rfl

/-- Rank-1 uniform matroid prophet inequality recovers the `1/2` bound on `tightFamily k` via
`expectedOpt_uniformMatroid_one` and `expectedOnlineWeight_uniformMatroid_one`, while no constant
strictly above `1/2` holds across all `k` under adversarial order. -/
theorem rank_one_tightFamily_and_lower_bound :
    (∀ k, expectedMax (List.ofFn (tightFamily k)) ≤
      2 * expectedReward
        (thresholdRule (expectedMax (List.ofFn (tightFamily k)) / 2).toNNReal)
        (List.ofFn (tightFamily k))) ∧
    (∀ {c : ℝ≥0∞}, 1 < 2 * c →
      ∃ k, ∀ stop, expectedReward stop (List.ofFn (tightFamily k)) <
        c * expectedOpt (uniformMatroid (Fin 2) 1) (tightFamily k)) := by
  let σ : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := finCongr (Fintype.card_fin 2)
  have hof (k : ℕ) : List.ofFn (tightFamily k ∘ σ) = List.ofFn (tightFamily k) := by
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp [σ]
  refine ⟨fun k => ?_, fun {c} hc => ?_⟩
  · have hOpt : expectedOpt (uniformMatroid (Fin 2) 1) (tightFamily k) ≠ ⊤ := by
      rw [expectedOpt_uniformMatroid_one (tightFamily k) σ, hof, ofFn_tightFamily,
        expectedMax_tightLaws]
      finiteness
    have h := expectedOpt_le_two_mul_expectedOnlineWeight
      (uniformMatroid (Fin 2) 1) (tightFamily k) σ hOpt
    rw [expectedOpt_uniformMatroid_one (tightFamily k) σ,
      expectedOnlineWeight_uniformMatroid_one (tightFamily k) σ, hof] at h
    exact h
  · obtain ⟨k, hk⟩ := exists_tightLaws_lt hc
    refine ⟨k, fun stop => ?_⟩
    rw [ofFn_tightFamily, expectedOpt_uniformMatroid_one (tightFamily k) σ, hof, ofFn_tightFamily]
    exact hk stop

/-- On `tightFamily 1` (`1` surely, `2` w.p. `1/2` else `0`), Prophet Secretary achieves at least
`(1 - e⁻¹) * (3 / 2)` via both a single randomized threshold and a single `σ`-independent
deterministic stopping rule, and the single `σ`-independent rule `thresholdRule 1` achieves at
least `5 / 4`, strictly beating the adversarial-order ceiling `1`. -/
theorem prophetSecretary_beats_adversarial_on_tightFamily_one :
    (1 / 2 : ℝ) < 1 - Real.exp (-1) ∧
    (∃ (τ : ℝ≥0) (coin : PMF Bool),
      ENNReal.ofReal (1 - Real.exp (-1)) * (3 / 2 : ℝ≥0∞) ≤
        secretaryTieExpectedReward τ coin (tightFamily 1)) ∧
    (∃ stop : List ℝ≥0 → Bool,
      ENNReal.ofReal (1 - Real.exp (-1)) * (3 / 2 : ℝ≥0∞) ≤
        secretaryExpectedReward stop (tightFamily 1)) ∧
    (∀ stop, expectedReward stop (tightLaws 1) ≤ 1) ∧
    (1 : ℝ≥0∞) < 5 / 4 ∧
    (5 / 4 : ℝ≥0∞) ≤ secretaryExpectedReward (thresholdRule 1) (tightFamily 1) := by
  have hmax : expectedMax (List.ofFn (tightFamily 1)) = 3 / 2 := by
    rw [ofFn_tightFamily, expectedMax_tightLaws]
    norm_num
  have hhalf : (1 / 2 : ℝ) < 1 - Real.exp (-1) := by
    have h2 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    have hinv : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      exact inv_strictAnti₀ (by positivity) h2
    linarith
  refine ⟨hhalf, ?_, ?_, expectedReward_tightLaws_le 1, ?_, ?_⟩
  · obtain ⟨τ, coin, h⟩ := exists_prophetSecretary_bound (tightFamily 1)
    rw [hmax] at h
    exact ⟨τ, coin, h⟩
  · obtain ⟨stop, h⟩ := exists_prophetSecretary_deterministic_bound (tightFamily 1)
    rw [hmax] at h
    exact ⟨stop, h⟩
  · rw [← ENNReal.toReal_lt_toReal (by simp) (by finiteness)]
    norm_num [ENNReal.toReal_div]
  · -- Evaluate the two permutations `1` and `swap 0 1` in `Equiv.Perm (Fin 2)`.
    let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by
      intro h
      have := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
      simp [sw] at this
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : σ 0 = 0
      · left
        ext i; fin_cases i
        · simp [h0]
        · have h1 : σ 1 ≠ 0 := fun h =>
            (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h.trans h0.symm))
          have := (σ 1).isLt
          have hne0 : (σ 1).val ≠ 0 := fun hv => h1 (Fin.ext hv)
          change (σ 1).val = 1
          omega
      · right
        have h0' : σ 0 = 1 := by
          have := (σ 0).isLt
          have hne0 : (σ 0).val ≠ 0 := fun hv => h0 (Fin.ext hv)
          exact Fin.ext (by omega)
        have h1' : σ 1 = 0 := by
          have hne1 : σ 1 ≠ 1 := fun h =>
            (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h.trans h0'.symm))
          have := (σ 1).isLt
          have hne1v : (σ 1).val ≠ 1 := fun hv => hne1 (Fin.ext hv)
          exact Fin.ext (by omega)
        ext i; fin_cases i <;> simp [sw, h0', h1']
    have hid_eq :
        expectedReward (thresholdRule 1) (List.ofFn (tightFamily 1 ∘ (1 : Equiv.Perm (Fin 2)))) =
          1 := by
      have hlist :
          List.ofFn (tightFamily 1 ∘ (1 : Equiv.Perm (Fin 2))) = [PMF.pure 1, longShot 1] := by
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl
      rw [expectedReward, hlist, tsum_jointLaw_cons_mul, tsum_pure_mul]
      simp [payoff_cons, thresholdRule, acceptRule, reward]
    have hsw_eq :
        expectedReward (thresholdRule 1) (List.ofFn (tightFamily 1 ∘ sw)) = 3 / 2 := by
      have hlist : List.ofFn (tightFamily 1 ∘ sw) = [longShot 1, PMF.pure 1] := by
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl
      rw [expectedReward, hlist, tsum_jointLaw_cons_mul, tsum_longShot_mul]
      simp only [tsum_jointLaw_cons_mul, tsum_pure_mul, tsum_jointLaw_nil_mul, payoff_cons,
        thresholdRule, acceptRule, reward]
      norm_num
    rw [secretaryExpectedReward, huniv, Finset.sum_pair hne, hid_eq, hsw_eq]
    have hcard : Fintype.card (Equiv.Perm (Fin 2)) = 2 := by
      rw [Fintype.card_perm, Fintype.card_fin]; decide
    simp only [uniformOfFintype_apply, hcard, Nat.cast_ofNat]
    have h4 : (4 : ℝ≥0∞)⁻¹ = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
    simp only [div_eq_mul_inv, inv_two, h4]
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num

end CslibFrontierTests.MatroidProphet
