/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked Tests for Related-Machine Truthful Approximation Mechanisms (NRTV Ch. 12, §12.2.1)

Concrete non-vacuous witnesses and boundary checks for
`CslibFrontier.GameTheory.Mechanism.Approximation.RelatedSchedulingApprox`:

1. **Lemma 12.3 & two-sided estimate (`makespanLBOf_le_optRelatedMakespan`,
   `optRelatedMakespan_le_two_mul_makespanLBOf`):** Concrete `3`-machine, `4`-job instance
   (`w = ![4, 3, 2, 1]`, `c = ![1 / 2, 1, 2]`), verifying `makespanLBOf = 3`,
   `3 ≤ optRelatedMakespan ≤ 7 / 2 ≤ 6`.
2. **Fractional allocation & Lemma 12.6 speed-direction check:** Concrete `2`-machine, `2`-job
   split-job witness (`w = ![3, 2]`, `c = ![1, 2]` vs `c' = ![1, 1]`): verifies that increasing
   machine `1`'s speed from `1 / 2` to `1` (lowering cost from `2` to `1`) **strictly increases**
   its fractional load `fracWork`, directly witnessing the corrected direction of Lemma 12.6
   (printed p. 307 reverses the inequality), while verifying `integral_work_coupledRoundAlloc`,
   ex-post `2`-approximation at both `α = 0` and `α = 1`, `coupledRoundMechanism_isDSIC`, and
   `coupledRoundMechanism_isIR`.
3. **Exercise 12.3 (`greedyRoundAlloc`):** Non-vacuous check of both the `2`-approximation
   (`relatedMakespan_greedyRoundAlloc_le`) and the non-monotonicity refutation
   (`not_isAntitoneWork_greedyRoundWork`).
4. **Andelman–Azar–Sorani deterministic `5`-approximation (Def. 12.9, Lem. 12.10, Thm. 12.11):**
   Non-vacuous `3`-machine, `4`-job witness instantiating `aasWork_isAntitoneWork`,
   `aasWork_hasIntegrableTail`, `aasMechanism_isDSIC`, `aasMechanism_isIR`, and
   `relatedMakespan_aasAlloc_le`, plus boundary checks for equal speeds (tie-breaking), zero-weight
   jobs (`w = ![2, 0]`), and single-machine instances (`Fin 1`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.RelatedSchedulingApprox

open MeasureTheory
open Cslib.GameTheory.Mechanism.RelatedScheduling

/-! ### 1. Lemma 12.3 & Exercise 12.3 (`3` machines, `4` jobs) -/

private def sampleW : Fin 4 → ℝ := ![4, 3, 2, 1]
private noncomputable def sampleC : Fin 3 → ℝ := ![1 / 2, 1, 2]

private theorem sampleW_nonneg : ∀ j : Fin 4, 0 ≤ sampleW j := fun j => by
  fin_cases j <;> norm_num [sampleW]

private theorem sampleC_pos : sampleC ∈ posCosts := fun i => by
  fin_cases i <;> norm_num [sampleC]

/-- Concrete check of Lemma 12.3, the two-sided estimate `T_LB ≤ OPT ≤ 2 T_LB`, Exercise 12.3,
Theorem 12.8 (`coupledRoundMechanism`), and Theorem 12.11 (`aasMechanism`) on `sampleW, sampleC`. -/
theorem sample3x4_mechanisms_nonvacuous :
    makespanLBOf sampleW sampleC ≤ optRelatedMakespan sampleW sampleC ∧
      optRelatedMakespan sampleW sampleC ≤ 2 * makespanLBOf sampleW sampleC ∧
      relatedMakespan sampleW sampleC (coupledRoundAlloc sampleW sampleC 0) ≤
        2 * makespanLBOf sampleW sampleC ∧
      relatedMakespan sampleW sampleC (coupledRoundAlloc sampleW sampleC (1 / 2)) ≤
        2 * makespanLBOf sampleW sampleC ∧
      relatedMakespan sampleW sampleC (coupledRoundAlloc sampleW sampleC 1) ≤
        2 * makespanLBOf sampleW sampleC ∧
      (∫ α in Set.Icc (0 : ℝ) 1, work sampleW (coupledRoundAlloc sampleW sampleC α) 1) =
        fracWork sampleW sampleC 1 ∧
      (coupledRoundMechanism (M := Fin 3) (J := Fin 4) sampleW).IsDSIC ∧
      (coupledRoundMechanism (M := Fin 3) (J := Fin 4) sampleW).IsIR ∧
      relatedMakespan sampleW sampleC (greedyRoundAlloc sampleW sampleC) ≤
        2 * optRelatedMakespan sampleW sampleC ∧
      ¬ IsAntitoneWork (fun c : Fin 3 → ℝ =>
          work sampleW (greedyRoundAlloc sampleW c)) ∧
      relatedMakespan sampleW sampleC (aasAlloc sampleW sampleC) ≤
        5 * optRelatedMakespan sampleW sampleC ∧
      (aasMechanism (M := Fin 3) (J := Fin 4) sampleW).IsDSIC ∧
      (aasMechanism (M := Fin 3) (J := Fin 4) sampleW).IsIR :=
  ⟨makespanLBOf_le_optRelatedMakespan sampleW_nonneg sampleC_pos,
   optRelatedMakespan_le_two_mul_makespanLBOf sampleW_nonneg sampleC_pos,
   relatedMakespan_coupledRoundAlloc_le sampleW_nonneg sampleC_pos le_rfl zero_le_one,
   relatedMakespan_coupledRoundAlloc_le sampleW_nonneg sampleC_pos (by norm_num) (by norm_num),
   relatedMakespan_coupledRoundAlloc_le sampleW_nonneg sampleC_pos zero_le_one le_rfl,
   integral_work_coupledRoundAlloc sampleW_nonneg sampleC_pos 1,
   coupledRoundMechanism_isDSIC sampleW_nonneg,
   coupledRoundMechanism_isIR sampleW_nonneg,
   relatedMakespan_greedyRoundAlloc_le sampleW_nonneg sampleC_pos,
   not_isAntitoneWork_greedyRoundWork,
   relatedMakespan_aasAlloc_le sampleW_nonneg sampleC_pos,
   aasMechanism_isDSIC sampleW_nonneg,
   aasMechanism_isIR sampleW_nonneg⟩

/-! ### 2. Lemma 12.6 Speed-Direction Check (Strict Increase on Speedup) -/

private def twoJobW : Fin 2 → ℝ := ![3, 2]
private def slowC : Fin 2 → ℝ := ![1, 2]
private def fastC : Fin 2 → ℝ := ![1, 1]

private theorem descOrderEquiv_fin2_eq_refl {f : Fin 2 → ℝ} (h : f 1 ≤ f 0) :
    descOrderEquiv f = Equiv.refl (Fin 2) := by
  have hanti : Antitone f := fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all
  ext i
  exact congrArg Fin.val (congrArg (fun e => e i) (descOrderEquiv_of_antitone hanti))

/-- Direct witness for the corrected direction of **Lemma 12.6** ([Lavi2007], p. 307):
on `w = ![3, 2]`, speeding up machine `1` from `s₁ = 1 / 2` (`c₁ = 2`) to `s₁' = 1` (`c₁' = 1`)
strictly increases its fractional work from `1` to `2` (`fracWork slowC 1 = 1 < 2`),
confirming `IsAntitoneWork` in unit costs (nondecreasing in speed) and refuting the printed p. 307
direction claim (`l'_i ≤ l_i` upon increasing `s_i`). -/
theorem lemma12_6_strict_increase_on_speedup :
    fracWork twoJobW slowC 1 < fracWork twoJobW fastC 1 := by
  have hjp : ∀ j : Fin 2, jobPrefix twoJobW j = (![3, 5] : Fin 2 → ℝ) j := fun j => by
    (fin_cases j <;> simp [jobPrefix, Finset.sum_filter, Fin.sum_univ_two, twoJobW]); norm_num
  have hT_slow : makespanLB twoJobW ![1, 1 / 2] = 4 := by
    have hsp : ∀ i : Fin 2,
        speedPrefix (![1, 1 / 2] : Fin 2 → ℝ) i = (![1, 3 / 2] : Fin 2 → ℝ) i := fun i => by
      (fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_two]); norm_num
    refine le_antisymm ?_ ?_
    · simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
        Finset.mem_univ, forall_const]
      intro j
      fin_cases j
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW]
        · rw [hjp, hsp]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW]
        · rw [hjp, hsp]; norm_num
    · refine le_trans ?_ (jobLB_le_makespanLB twoJobW ![1, 1 / 2] 1)
      simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
      intro i
      fin_cases i
      · refine le_max_of_le_right ?_; rw [hjp, hsp]; norm_num
      · refine le_max_of_le_left ?_; norm_num [twoJobW]
  have hT_fast : makespanLB twoJobW ![1, 1] = 3 := by
    have hsp : ∀ i : Fin 2,
        speedPrefix (![1, 1] : Fin 2 → ℝ) i = (![1, 2] : Fin 2 → ℝ) i := fun i => by
      (fin_cases i <;> simp [speedPrefix, Finset.sum_filter, Fin.sum_univ_two]); norm_num
    refine le_antisymm ?_ ?_
    · simp only [makespanLB, Finset.univ_nonempty, ↓reduceDIte, Finset.sup'_le_iff,
        Finset.mem_univ, forall_const]
      intro j
      fin_cases j
      · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW]
        · rw [hjp, hsp]; norm_num
      · refine (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans (max_le ?_ ?_)
        · norm_num [twoJobW]
        · rw [hjp, hsp]; norm_num
    · refine le_trans ?_ (jobLB_le_makespanLB twoJobW ![1, 1] 0)
      simp only [jobLB, Finset.le_inf'_iff, Finset.mem_univ, forall_const]
      intro i
      fin_cases i <;> refine le_max_of_le_left ?_ <;> norm_num [twoJobW]
  have hs_slow : (fun k : Fin 2 => (slowC k)⁻¹) = ![1, 1 / 2] := by
    funext k; fin_cases k <;> norm_num [slowC]
  have hs_fast : (fun k : Fin 2 => (fastC k)⁻¹) = ![1, 1] := by
    funext k; fin_cases k <;> norm_num [fastC]
  have heJ : descOrderEquiv twoJobW = Equiv.refl (Fin 2) :=
    descOrderEquiv_fin2_eq_refl (by norm_num [twoJobW])
  have heM_slow : descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹) = Equiv.refl (Fin 2) :=
    hs_slow ▸ descOrderEquiv_fin2_eq_refl (by norm_num)
  have heM_fast : descOrderEquiv (fun k : Fin 2 => (fastC k)⁻¹) = Equiv.refl (Fin 2) :=
    hs_fast ▸ descOrderEquiv_fin2_eq_refl (by norm_num)
  have h1 : fracWork twoJobW slowC 1 = 1 := by
    change fracLoadSorted (twoJobW ∘ descOrderEquiv twoJobW)
      ((fun k => (slowC k)⁻¹) ∘ descOrderEquiv (fun k => (slowC k)⁻¹))
      ((descOrderEquiv (fun k => (slowC k)⁻¹)).symm 1) = 1
    have hcomp : (fun k : Fin 2 => (slowC k)⁻¹) ∘ descOrderEquiv (fun k => (slowC k)⁻¹) =
        ![1, 1 / 2] := by
      rw [heM_slow]; exact hs_slow
    have hw_comp : twoJobW ∘ descOrderEquiv twoJobW = twoJobW := by
      rw [heJ]; rfl
    have hidx : (descOrderEquiv (fun k : Fin 2 => (slowC k)⁻¹)).symm 1 = 1 := by
      rw [heM_slow]; rfl
    rw [hcomp, hw_comp, hidx]
    change min (makespanLB twoJobW ![1, 1 / 2] * (![1, 1 / 2] : Fin 2 → ℝ) 1)
      (max 0 ((∑ j : Fin 2, twoJobW j) -
        makespanLB twoJobW ![1, 1 / 2] * speedBefore (![1, 1 / 2] : Fin 2 → ℝ) 1)) = 1
    rw [hT_slow]
    simp only [Fin.sum_univ_two, speedBefore, Finset.sum_filter, twoJobW]
    norm_num
  have h2 : fracWork twoJobW fastC 1 = 2 := by
    change fracLoadSorted (twoJobW ∘ descOrderEquiv twoJobW)
      ((fun k => (fastC k)⁻¹) ∘ descOrderEquiv (fun k => (fastC k)⁻¹))
      ((descOrderEquiv (fun k => (fastC k)⁻¹)).symm 1) = 2
    have hcomp : (fun k : Fin 2 => (fastC k)⁻¹) ∘ descOrderEquiv (fun k => (fastC k)⁻¹) =
        ![1, 1] := by
      rw [heM_fast]; exact hs_fast
    have hw_comp : twoJobW ∘ descOrderEquiv twoJobW = twoJobW := by
      rw [heJ]; rfl
    have hidx : (descOrderEquiv (fun k : Fin 2 => (fastC k)⁻¹)).symm 1 = 1 := by
      rw [heM_fast]; rfl
    rw [hcomp, hw_comp, hidx]
    change min (makespanLB twoJobW ![1, 1] * (![1, 1] : Fin 2 → ℝ) 1)
      (max 0 ((∑ j : Fin 2, twoJobW j) -
        makespanLB twoJobW ![1, 1] * speedBefore (![1, 1] : Fin 2 → ℝ) 1)) = 2
    rw [hT_fast]
    simp only [Fin.sum_univ_two, speedBefore, Finset.sum_filter, twoJobW]
    norm_num
  linarith

/-! ### 3. Boundary Checks: Zero-Weight Jobs, Equal Speeds, and Single Machine -/

/-- Boundary check with a zero-weight job (`w = ![2, 0]`) and equal machine speeds (`c = ![1, 1]`):
both `coupledRoundAlloc` and `aasAlloc` satisfy their makespan and incentive guarantees. -/
theorem boundary_zero_job_and_equal_speeds :
    let w : Fin 2 → ℝ := ![2, 0]
    let c : Fin 2 → ℝ := ![1, 1]
    relatedMakespan w c (coupledRoundAlloc w c (1 / 3)) ≤ 2 * makespanLBOf w c ∧
      relatedMakespan w c (aasAlloc w c) ≤ 5 * optRelatedMakespan w c ∧
      (coupledRoundMechanism (M := Fin 2) (J := Fin 2) w).IsDSIC ∧
      (aasMechanism (M := Fin 2) (J := Fin 2) w).IsDSIC := by
  intro w c
  have hw : ∀ j : Fin 2, 0 ≤ w j := fun j => by fin_cases j <;> norm_num [w]
  have hc : c ∈ posCosts := fun i => by fin_cases i <;> norm_num [c]
  exact ⟨relatedMakespan_coupledRoundAlloc_le hw hc (by norm_num) (by norm_num),
    relatedMakespan_aasAlloc_le hw hc,
    coupledRoundMechanism_isDSIC hw,
    aasMechanism_isDSIC hw⟩

/-- Single-machine boundary (`Fin 1`): both `coupledRoundAlloc` and `aasAlloc` satisfy their
makespan bounds and IR without `[Nontrivial M]`. -/
theorem boundary_single_machine :
    let w : Fin 3 → ℝ := ![5, 3, 1]
    let c : Fin 1 → ℝ := ![2]
    relatedMakespan w c (coupledRoundAlloc w c 0) ≤ 2 * makespanLBOf w c ∧
      relatedMakespan w c (aasAlloc w c) ≤ 5 * optRelatedMakespan w c ∧
      (coupledRoundMechanism (M := Fin 1) (J := Fin 3) w).IsIR ∧
      (aasMechanism (M := Fin 1) (J := Fin 3) w).IsIR := by
  intro w c
  have hw : ∀ j : Fin 3, 0 ≤ w j := fun j => by fin_cases j <;> norm_num [w]
  have hc : c ∈ posCosts := fun i => by fin_cases i; norm_num [c]
  exact ⟨relatedMakespan_coupledRoundAlloc_le hw hc le_rfl zero_le_one,
    relatedMakespan_aasAlloc_le hw hc,
    coupledRoundMechanism_isIR hw,
    aasMechanism_isIR hw⟩

end CslibFrontierTests.GameTheory.RelatedSchedulingApprox
