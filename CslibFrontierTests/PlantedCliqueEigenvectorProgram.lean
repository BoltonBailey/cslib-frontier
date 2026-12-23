/-
Copyright (c) 2026 Sam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.PlantedClique.EigenvectorPolyTime
meta import CslibFrontier.Algorithms.PlantedClique.EigenvectorProgram

/-!
# Integer spectral-filter clients

The two-vertex check identifies the filter of the ordinary adjacency matrix. The three-vertex
star makes the maximizing column differ from the first column and exercises signed entries and
stable selection among tied maximizing columns. Missing edges, ignored diagonal bits and the
empty-dimensional fallback have explicit computational checks.

The symbolic witnesses below check the uniform PPT theorem
`recoverApproximateEigenvectorInput_ppt_failure_le`: one extracted program applies to both
disjoint point-mass priors `prefixPrior` and `suffixPrior`, a graph-ignoring `List.range` PPT
program separates the per-`(k, prior)` existential from the uniform statement, and
`eigenvectorRecoveryFailureBound` equals `1` below `2 ^ 50` (and above `n / 4096`) while taking a
strictly sub-unit value at `n = 2 ^ 52`.
-/

open Cslib.Algorithms.PlantedClique

set_option linter.hashCommand false

#guard (RecoveryInput.mk 2 1 [true, true, false, true]).eigenvectorFilterRows ==
  [[251, 4], [4, 251]]

#guard eigenvectorPowerColumn (RecoveryInput.mk 2 1 [true, true, false, true]) 2 ==
  [63017, 2008]

#guard eigenvectorPowerColumn
  (RecoveryInput.mk 3 1 [true, true, true, false, true, false, false, false, true]) 1 ==
    [4, 395, -4]

#guard eigenvectorPowerColumn (RecoveryInput.mk 3 1 [true]) 1 == [399, 0, 0]

#guard eigenvectorPowerColumn (RecoveryInput.mk 3 1 []) 0 == [1, 0, 0]

#guard eigenvectorPowerColumn (RecoveryInput.mk 0 6 [true, false, true]) 20 == []

set_option linter.privateModule false

namespace CslibFrontierTests.PlantedCliqueEigenvectorProgram

open Cslib Cslib.Algorithms.PlantedClique Cslib.Probability Cslib.Probability.PlantedClique
open Turing.MultiTapeTM
open scoped ENNReal

private def witnessK (n : ℕ) : ℕ :=
  if 2 ^ 52 ≤ n then 8192 * (Nat.sqrt n + 1) else 0

private theorem witnessK_regime (n : ℕ) (hn : 2 ^ 52 ≤ n) :
    1 ≤ n ∧ 6 ≤ witnessK n ∧ 4096 * witnessK n ≤ n ∧
      8192 * Real.sqrt n ≤ (witnessK n : ℝ) := by
  have hk : witnessK n = 8192 * (Nat.sqrt n + 1) := ite_eq_left hn
  have hs : 2 ^ 26 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hsparse : 4096 * (8192 * (Nat.sqrt n + 1)) ≤ n := by nlinarith
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
    have hle : (n : ℝ) ≤ ((Nat.sqrt n + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith : n ≤ (Nat.sqrt n + 1) ^ 2)
    push_cast at hle
    exact hle
  refine ⟨by omega, by omega, by omega, ?_⟩
  rw [hk]
  push_cast
  linarith

private theorem witnessK_le (n : ℕ) : witnessK n ≤ n := by
  by_cases hn : 2 ^ 52 ≤ n
  · have := (witnessK_regime n hn).2.2.1
    omega
  · simp only [witnessK, ite_eq_right hn]
    exact Nat.zero_le n

private def prefixSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => v.val < witnessK n

private def suffixSet (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v => n - witnessK n ≤ v.val

private theorem card_prefixSet (n : ℕ) : (prefixSet n).card = witnessK n := by
  have hle := witnessK_le n
  rw [← Finset.card_range (witnessK n)]
  refine Finset.card_bij (fun v _ => v.val) (fun v hv => ?_) (fun _ _ _ _ h => Fin.ext h)
    (fun i hi => ?_)
  · simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_range.mpr hv
  · have hi' : i < witnessK n := Finset.mem_range.mp hi
    refine ⟨⟨i, by omega⟩, ?_, rfl⟩
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi'

private theorem card_suffixSet (n : ℕ) : (suffixSet n).card = witnessK n := by
  have hle := witnessK_le n
  rw [← Finset.card_range (witnessK n)]
  refine Finset.card_bij (fun v _ => v.val - (n - witnessK n)) (fun v hv => ?_)
    (fun v₁ hv₁ v₂ hv₂ h => ?_) (fun i hi => ?_)
  · simp only [suffixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    exact Finset.mem_range.mpr (by omega)
  · simp only [suffixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
    exact Fin.ext (by omega)
  · have hi' : i < witnessK n := Finset.mem_range.mp hi
    refine ⟨⟨n - witnessK n + i, by omega⟩, ?_, ?_⟩
    · simp only [suffixSet, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · dsimp only
      omega

private noncomputable def prefixPrior (n : ℕ) :
    PMF {S : Finset (Fin n) // S.card = witnessK n} :=
  PMF.pure ⟨prefixSet n, card_prefixSet n⟩

private noncomputable def suffixPrior (n : ℕ) :
    PMF {S : Finset (Fin n) // S.card = witnessK n} :=
  PMF.pure ⟨suffixSet n, card_suffixSet n⟩

private theorem witnessK_bound_lt_one :
    eigenvectorRecoveryFailureBound (2 ^ 52) (witnessK (2 ^ 52)) < 1 := by
  unfold eigenvectorRecoveryFailureBound
  rw [ite_eq_left (witnessK_regime (2 ^ 52) le_rfl), ENNReal.ofReal_lt_one]
  have hs : 2 ^ 26 ≤ Nat.sqrt (2 ^ 52) := Nat.le_sqrt.mpr (by omega)
  have hk_ge : (2 ^ 39 : ℝ) ≤ (witnessK (2 ^ 52) : ℝ) := by
    have hk : witnessK (2 ^ 52) = 8192 * (Nat.sqrt (2 ^ 52) + 1) := ite_eq_left le_rfl
    exact_mod_cast (by omega : 2 ^ 39 ≤ witnessK (2 ^ 52))
  have hexp1 : ((2 ^ 52 : ℕ) : ℝ) + 1 ≤ Real.exp ((2 ^ 52 : ℕ) : ℝ) := by
    linarith [Real.add_one_le_exp (((2 ^ 52 : ℕ) : ℝ))]
  have hterm1 : 2 * Real.exp (-((2 ^ 52 : ℕ) : ℝ)) < 1 / 2 := by
    rw [Real.exp_neg]
    have hinv : (Real.exp ((2 ^ 52 : ℕ) : ℝ))⁻¹ ≤ (((2 ^ 52 : ℕ) : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) hexp1
    have hnum : (2 : ℝ) * (((2 ^ 52 : ℕ) : ℝ) + 1)⁻¹ < 1 / 2 := by norm_num
    linarith
  have hx : (2 ^ 34 : ℝ) ≤ (witnessK (2 ^ 52) : ℝ) / 32 := by
    rw [le_div_iff₀ (by norm_num)]
    have hpow : (2 ^ 34 : ℝ) * 32 = (2 ^ 39 : ℝ) := by norm_num
    linarith
  have hexp2 : (2 ^ 67 : ℝ) ≤ Real.exp ((witnessK (2 ^ 52) : ℝ) / 32) := by
    have hq := Real.quadratic_le_exp_of_nonneg (x := (witnessK (2 ^ 52) : ℝ) / 32) (by positivity)
    nlinarith
  have hterm2 : ((2 ^ 52 : ℕ) : ℝ) * Real.exp (-(witnessK (2 ^ 52) : ℝ) / 32) < 1 / 2 := by
    rw [show -(witnessK (2 ^ 52) : ℝ) / 32 = -((witnessK (2 ^ 52) : ℝ) / 32) by ring, Real.exp_neg]
    have hinv : (Real.exp ((witnessK (2 ^ 52) : ℝ) / 32))⁻¹ ≤ (2 ^ 67 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hexp2
    have hmul : ((2 ^ 52 : ℕ) : ℝ) * (Real.exp ((witnessK (2 ^ 52) : ℝ) / 32))⁻¹ ≤
        ((2 ^ 52 : ℕ) : ℝ) * (2 ^ 67 : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have hnum : ((2 ^ 52 : ℕ) : ℝ) * (2 ^ 67 : ℝ)⁻¹ < 1 / 2 := by norm_num
    linarith
  linarith

-- Outside the active regime (in particular for every `n < 2 ^ 50`), the budget equals `1`.
example (n k : ℕ) (hn : n < 2 ^ 50) : eigenvectorRecoveryFailureBound n k = 1 := by
  unfold eigenvectorRecoveryFailureBound
  refine ite_eq_right fun h => ?_
  have h1 : (4096 * 8192 : ℝ) * Real.sqrt n ≤ (n : ℝ) := by
    have hkR : (4096 * k : ℝ) ≤ n := by exact_mod_cast h.2.2.1
    linarith [h.2.2.2]
  have hsq : ((4096 * 8192 : ℝ) * Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hge : (2 ^ 50 : ℝ) ≤ n := by nlinarith
  have : 2 ^ 50 ≤ n := by exact_mod_cast hge
  omega

-- Above the sparsity ceiling `4096 * k ≤ n`, the budget also falls back to `1`.
example : eigenvectorRecoveryFailureBound (2 ^ 52) (2 ^ 52) = 1 := by
  unfold eigenvectorRecoveryFailureBound
  exact ite_eq_right fun h => by omega

-- Positive witness: one fixed PPT program extracted from the uniform theorem applies to both
-- disjoint priors `prefixPrior` and `suffixPrior`, with a strictly sub-unit budget at `2 ^ 52`.
example :
    ∃ program : RecoveryInput → ProbComp (List ℕ),
      IsPPTOn encRecoveryInput (encList encUnary) program ∧
      (∀ n, (searchProblem (prefixPrior n)).experiment
        (fun G => (ProbComp.eval (program (RecoveryInput.ofGraph G (witnessK n)))).map
          (vertexSet n)) false ≤ eigenvectorRecoveryFailureBound n (witnessK n)) ∧
      (∀ n, (searchProblem (suffixPrior n)).experiment
        (fun G => (ProbComp.eval (program (RecoveryInput.ofGraph G (witnessK n)))).map
          (vertexSet n)) false ≤ eigenvectorRecoveryFailureBound n (witnessK n)) ∧
      eigenvectorRecoveryFailureBound (2 ^ 52) (witnessK (2 ^ 52)) < 1 := by
  obtain ⟨hppt, hbound⟩ := recoverApproximateEigenvectorInput_ppt_failure_le
  refine ⟨fun input => pure (recoverApproximateEigenvectorInput input), hppt, ?_, ?_,
    witnessK_bound_lt_one⟩
  · intro n
    simpa only [ProbComp.eval_pure, PMF.pure_map] using hbound witnessK prefixPrior n
  · intro n
    simpa only [ProbComp.eval_pure, PMF.pure_map] using hbound witnessK suffixPrior n

-- Negative witness: a graph-ignoring PPT program achieves failure `0` on `prefixPrior` for all `n`
-- yet fails with probability `1` (exceeding the active `< 1` budget) on `suffixPrior (2 ^ 52)`.
example :
    let cheat : RecoveryInput → ProbComp (List ℕ) := fun x => pure (List.range x.cliqueSize)
    IsPPTOn encRecoveryInput (encList encUnary) cheat ∧
    (∀ n, (searchProblem (prefixPrior n)).experiment
      (fun G => (ProbComp.eval (cheat (RecoveryInput.ofGraph G (witnessK n)))).map
        (vertexSet n)) false = 0) ∧
    (searchProblem (suffixPrior (2 ^ 52))).experiment
      (fun G => (ProbComp.eval (cheat (RecoveryInput.ofGraph G (witnessK (2 ^ 52))))).map
        (vertexSet (2 ^ 52))) false = 1 ∧
    eigenvectorRecoveryFailureBound (2 ^ 52) (witnessK (2 ^ 52)) < 1 := by
  have hpoly : ComputableInPolyTime (fun x : RecoveryInput => List.range x.cliqueSize)
      encRecoveryInput (encList encUnary) := by
    fun_prop
  have hvs (n : ℕ) : vertexSet n (List.range (witnessK n)) = prefixSet n := by
    ext v
    simp only [vertexSet, prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_range]
  refine ⟨hpoly.isPPTOn, ?_, ?_, witnessK_bound_lt_one⟩
  · intro n
    simp only [ProbComp.eval_pure, PMF.pure_map, RecoveryInput.ofGraph, hvs,
      DistributionalSearchProblem.experiment_pure_false, searchProblem, instanceDistribution,
      prefixPrior, PMF.pure_bind, PMF.toOuterMeasure_map_apply]
    have hempty : ((fun ω : Coins n =>
        (⟨prefixSet n, sample (prefixSet n) ω⟩ : PlantedInstance n)) ⁻¹'
        {state | ¬prefixSet n = state.planted}) = ∅ := by
      ext ω
      simp
    rw [hempty, MeasureTheory.measure_empty]
  · simp only [ProbComp.eval_pure, PMF.pure_map, RecoveryInput.ofGraph, hvs,
      DistributionalSearchProblem.experiment_pure_false, searchProblem, instanceDistribution,
      suffixPrior, PMF.pure_bind, PMF.toOuterMeasure_map_apply]
    have hne : prefixSet (2 ^ 52) ≠ suffixSet (2 ^ 52) := by
      have hreg := witnessK_regime (2 ^ 52) le_rfl
      intro heq
      have h0 : (⟨0, by norm_num⟩ : Fin (2 ^ 52)) ∈ prefixSet (2 ^ 52) := by
        simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [heq] at h0
      simp only [suffixSet, Finset.mem_filter, Finset.mem_univ, true_and] at h0
      omega
    exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun _ _ => hne

end CslibFrontierTests.PlantedCliqueEigenvectorProgram
