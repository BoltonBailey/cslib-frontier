/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.TC0
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.Defs
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Padding
import CslibFrontier.Computability.Circuit.Boolean.TCSubsetNC
import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.SparseBootstrapping
import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.WinWinDerand
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEXPEqEXP
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicExponentialTime
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Tactic.NormNum

/-!
# Conditional `NEXP`, `NTIME(2^{n^{1/t}})`, `NE`, and `E^NP ⊄ TC⁰` Closure

Combines `winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP` with
`NEXP_eq_MA_of_NEXP_subset_PPoly` ([ImpagliazzoKabanetsWigderson2002], Theorem 1.1), the
nondeterministic exponential time hierarchy, and
`NEXP_subset_constDepth_of_NTIME_two_pow_nthRoot_subset` to obtain conditional lower bounds
separating `NEXP`, `NTIME(2^{n^{1/t}})`, `NE`, and `ENP` from unweighted `TC0` under both
`HasForallSubexpTC0GapCAPP` and `HasSubexpErrorSparseTC0CAPP`
([Williams2014], Section 5; [ChenTell2019], Section 1).

## Main results

* `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP`
* `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasSubexpErrorSparseTC0CAPP`

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, JACM 2014, Section 5][Williams2014]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness*, JCSS 2002,
  Theorem 1.1][ImpagliazzoKabanetsWigderson2002]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*, STOC 2019 / ECCC TR18-199, Sections 1 and 5][ChenTell2019]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold

open Turing.MultiTapeTM Cslib.Complexity Cslib.Circuits.Boolean

private theorem exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_winWin_MA_NTIME_two_pow
    (hwin : (¬ ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0) ∨
      MA encBits ⊆ NTIME encBits (fun n => 2 ^ (1 * n))) :
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits ∧ A ∉ TC0) ∧
    (∀ t : ℕ, 1 ≤ t →
      ∃ A : Language Bool,
        (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NE encBits ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ ENP encBits ∧ A ∉ TC0) := by
  have hNEXP : ∃ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits ∧ A ∉ TC0 := by
    by_contra hAll
    push Not at hAll
    have hP : ∀ A : Language Bool, (A : Set (List Bool)) ∈ P encBits → A ∈ TC0 := fun A hA =>
      hAll A (EXP_subset_NEXP (E_subset_EXP (P_subset_E hA)))
    have hNEXP_PPoly : ∀ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits → A ∈ PPoly :=
      fun A hA => NC_subset_PPoly 1 (TC0_subset_NC_one (hAll A hA))
    have hNEXP_eq_MA : NEXP encBits = MA encBits :=
      NEXP_eq_MA_of_NEXP_subset_PPoly hNEXP_PPoly encBits
    rcases hwin with hnoP | hMA_nt
    · exact hnoP hP
    · obtain ⟨H, hH_NE, hH_not⟩ := exists_mem_NE_notMem_NTIME_two_pow 1
      exact hH_not (hMA_nt (hNEXP_eq_MA ▸ NE_subset_NEXP hH_NE))
  have hNTIME : ∀ t : ℕ, 1 ≤ t →
      ∃ A : Language Bool,
        (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ A ∉ TC0 := by
    intro t ht
    by_contra hAll
    push Not at hAll
    obtain ⟨A, hA_NEXP, hA_not⟩ := hNEXP
    exact hA_not (NEXP_subset_constDepth_of_NTIME_two_pow_nthRoot_subset
      Unbounded.toExt ht hAll A hA_NEXP)
  have hNE : ∃ A : Language Bool, (A : Set (List Bool)) ∈ NE encBits ∧ A ∉ TC0 := by
    obtain ⟨A, hA, hnot⟩ := hNTIME 1 le_rfl
    have hA1 : (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ (1 * n)) := by
      simpa only [one_mul, Nat.nthRoot_one_left, id_eq] using hA
    exact ⟨A, Set.mem_iUnion.2 ⟨1, hA1⟩, hnot⟩
  obtain ⟨A_NE, hA_NE, hA_not⟩ := hNE
  exact ⟨hNEXP, hNTIME, ⟨A_NE, hA_NE, hA_not⟩, ⟨A_NE, NE_subset_ENP encBits hA_NE, hA_not⟩⟩

/-- **Closure of `HasForallSubexpTC0GapCAPP` to `NEXP`, `NTIME(2^{n^{1/t}})`, `NE`, and
`E^NP ⊄ TC⁰`** ([Williams2014], Section 5; [ImpagliazzoKabanetsWigderson2002], Theorem 1.1;
[ChenTell2019], Section 1): assuming `HasForallSubexpTC0GapCAPP`, without any PCP theorem or
binary-search overhead:
1. `NEXP encBits ⊄ TC0`,
2. `∀ t ≥ 1, NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ⊄ TC0`,
3. `NE encBits ⊄ TC0`, and
4. `ENP encBits ⊄ TC0`. -/
theorem exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP
    (hGap : HasForallSubexpTC0GapCAPP) :
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits ∧ A ∉ TC0) ∧
    (∀ t : ℕ, 1 ≤ t →
      ∃ A : Language Bool,
        (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NE encBits ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ ENP encBits ∧ A ∉ TC0) := by
  refine exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_winWin_MA_NTIME_two_pow ?_
  refine (winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP
    hGap).imp_right fun hder H hH_MA => ?_
  have hH_half := mem_NSUBEXP_iff.1 ((hder encBits).2.2 hH_MA) (1 / 2 : ℝ) (by norm_num)
  have hle : ∀ n : ℕ, 2 ^ ⌈(n : ℝ) ^ (1 / 2 : ℝ)⌉₊ ≤ 2 ^ (1 * n) := by
    intro n
    refine Nat.pow_le_pow_right two_pos ?_
    rw [one_mul]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · refine Nat.ceil_le.2 ?_
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
      exact (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)
  exact NTIME_mono hle hH_half

/-- **Closure of `HasSubexpErrorSparseTC0CAPP` to `NEXP`, `NTIME(2^{n^{1/t}})`, `NE`, and
`E^NP ⊄ TC⁰`** (elementary subexponential-error-rate sparse-`TC⁰` CAPP regime, not [ChenTell2019]
Theorem 4 / Corollary 5): composes `hasForallSubexpDepthGapCAPP_of_hasSubexpErrorSparseDepthCAPP`
at every depth with `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP`. -/
theorem exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasSubexpErrorSparseTC0CAPP
    (hS : HasSubexpErrorSparseTC0CAPP) :
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NEXP encBits ∧ A ∉ TC0) ∧
    (∀ t : ℕ, 1 ≤ t →
      ∃ A : Language Bool,
        (A : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ Nat.nthRoot t n) ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ NE encBits ∧ A ∉ TC0) ∧
    (∃ A : Language Bool, (A : Set (List Bool)) ∈ ENP encBits ∧ A ∉ TC0) :=
  exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP
    fun d => hasForallSubexpDepthGapCAPP_of_hasSubexpErrorSparseDepthCAPP (hS (d + 1))

end Cslib.Circuits.Boolean.Threshold
