/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.PinelisMartingale.Smoothness

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Process.HittingTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal martingale tail inequalities in `(2, D)`-smooth Banach spaces

Proves finite-horizon (`sup_{k ≤ n}`, matching `f^* := sup_{j ≥ 0} ‖f_j‖` up to horizon
truncation) versions of Theorems 3.1 (the `Ψ = ‖·‖` specialization of Theorem 3.2 `(3.1)–(3.2)`),
3.3 (exact variational Bernstein denominator `B² + Γ r + B √(B² + 2 Γ r)`, [Pinelis1999]),
3.4 `(3.4)–(3.5)` (Bennett), and 3.5 (Hoeffding) from [Pinelis1994] (*Ann. Probab.* 22(4),
Section 3, pp. 1684–1687; `arXiv:1208.2200v2`, pp. 8–12).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped ENNReal Topology

namespace Cslib.ForMathlib.Probability

open PinelisInternal

/-! ### Maximal exponential, Bernstein, Bennett, and Hoeffding bounds -/

private lemma inv_cosh_le_two_mul_exp (t : ℝ) : (cosh t)⁻¹ ≤ 2 * exp (-t) := by
  have hhalf : exp t / 2 ≤ cosh t := by
    rw [Real.cosh_eq]
    have := (Real.exp_pos (-t)).le
    linarith
  rw [Real.exp_neg]
  exact (inv_anti₀ (div_pos (exp_pos _) zero_lt_two) hhalf).trans_eq (by ring)

private noncomputable def normHittingTime {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (r : ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  Function.hittingBtwn (fun i => ‖M i ω‖) (Set.Ici r) 0 n

private lemma isStoppingTime_normHittingTime {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : StronglyAdapted ℱ M) (r : ℝ) (n : ℕ) :
    IsStoppingTime ℱ (fun ω => (normHittingTime M r n ω : WithTop ℕ)) :=
  Adapted.isStoppingTime_hittingBtwn (u := fun k ω => ‖M k ω‖)
    (fun k => (continuous_norm.comp_stronglyMeasurable (hM k)).measurable) measurableSet_Ici

@[simp]
private lemma untopA_coe_nat (a : ℕ) : (a : WithTop ℕ).untopA = a := by
  rw [Nat.cast_withTop, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

@[simp]
private lemma min_coe_untopA (a b : ℕ) :
    (min (a : WithTop ℕ) (b : WithTop ℕ)).untopA = min a b := by
  rcases le_total a b with h | h
  · have h' : (a : WithTop ℕ) ≤ b := Nat.cast_le.mpr h
    rw [min_eq_left h', untopA_coe_nat, min_eq_left h]
  · have h' : (b : WithTop ℕ) ≤ a := Nat.cast_le.mpr h
    rw [min_eq_right h', untopA_coe_nat, min_eq_right h]

private lemma stopped_diff_eq_indicator {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (τ : Ω → ℕ) (k : ℕ) :
    (fun ω => stoppedProcess M (fun ω' => (τ ω' : WithTop ℕ)) (k + 1) ω -
        stoppedProcess M (fun ω' => (τ ω' : WithTop ℕ)) k ω) =
      Set.indicator {ω | (k : WithTop ℕ) < (τ ω : WithTop ℕ)}
        (fun ω => M (k + 1) ω - M k ω) := by
  ext ω
  simp only [stoppedProcess, Set.indicator_apply, Set.mem_ofPred_eq, Nat.cast_lt]
  split_ifs with h
  · have hk1 : ((k + 1 : ℕ) : WithTop ℕ) ≤ (τ ω : WithTop ℕ) := by exact_mod_cast h
    have hk0 : (k : WithTop ℕ) ≤ (τ ω : WithTop ℕ) := by exact_mod_cast h.le
    simp only [Nat.cast_withTop] at hk1 hk0 ⊢
    simp only [min_eq_left hk1, min_eq_left hk0,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
  · have hle : τ ω ≤ k := not_lt.mp h
    have hk1 : (τ ω : WithTop ℕ) ≤ ((k + 1 : ℕ) : WithTop ℕ) := by
      exact_mod_cast hle.trans (Nat.le_succ k)
    have hk0 : (τ ω : WithTop ℕ) ≤ (k : WithTop ℕ) := by exact_mod_cast hle
    simp only [Nat.cast_withTop] at hk1 hk0 ⊢
    simp only [min_eq_right hk1, min_eq_right hk0,
      WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe, sub_self]

private lemma cosh_stopped_le_of_lt {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (n k : ℕ) {ω : Ω}
    (hlt : k < normHittingTime M r n ω) :
    let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
    cosh (lam * ‖M' k ω‖) ≤ cosh (lam * r) := by
  intro M'
  have hnot : ‖M k ω‖ < r :=
    not_le.mp (Function.notMem_of_lt_hittingBtwn (Nat.zero_le k) hlt)
  have hM' : M' k ω = M k ω := by simp [M', stoppedProcess, hlt.le]
  rw [hM', Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam (norm_nonneg _)),
    abs_of_nonneg (mul_nonneg hlam hr)]
  exact mul_le_mul_of_nonneg_left hnot.le hlam

private lemma cosh_stopped_norm_le_sum {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (n : ℕ)
    {ω : Ω} (h0 : M 0 ω = 0) :
    let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
    ∀ k ≤ n, cosh (lam * ‖M' k ω‖) ≤
      cosh (lam * r) * (1 + ∑ j ∈ Finset.range k, exp (lam * ‖M (j + 1) ω - M j ω‖)) := by
  intro M' k _
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, exp (lam * ‖M (j + 1) ω - M j ω‖) :=
    Finset.sum_nonneg fun _ _ => (exp_pos _).le
  by_cases hlt : k < normHittingTime M r n ω
  · exact (cosh_stopped_le_of_lt M hlam hr n k hlt).trans
      (le_mul_of_one_le_right (Real.cosh_pos _).le (by linarith))
  have hle : normHittingTime M r n ω ≤ k := not_lt.mp hlt
  have hM' : M' k ω = M (normHittingTime M r n ω) ω := by simp [M', stoppedProcess, hle]
  cases ht : normHittingTime M r n ω with
  | zero =>
    rw [hM', ht, h0, norm_zero, mul_zero, Real.cosh_zero]
    nlinarith [Real.one_le_cosh (lam * r)]
  | succ j =>
    have hjlt : j < normHittingTime M r n ω := by rw [ht]; exact j.lt_succ_self
    have hnot : ‖M j ω‖ < r := not_le.mp (Function.notMem_of_lt_hittingBtwn (Nat.zero_le j) hjlt)
    have hadd : ‖M (j + 1) ω‖ ≤ ‖M j ω‖ + ‖M (j + 1) ω - M j ω‖ := by
      simpa using norm_add_le (M j ω) (M (j + 1) ω - M j ω)
    have hc : cosh (lam * ‖M' k ω‖) ≤
        cosh (lam * r) * exp (lam * ‖M (j + 1) ω - M j ω‖) := by
      rw [hM', ht]
      refine (Real.cosh_le_cosh.mpr ?_).trans (cosh_add_le_cosh_mul_exp (by positivity))
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) hlam
    have hmem := Finset.single_le_sum (f := fun i => exp (lam * ‖M (i + 1) ω - M i ω‖))
      (fun _ _ => (exp_pos _).le) (Finset.mem_range.mpr (ht ▸ hle))
    exact hc.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.cosh_pos _).le)

private lemma cosh_stopped_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (n : ℕ)
    (hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P) :
    let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
    (∀ k ≤ n, Integrable (fun ω => cosh (lam * ‖M' k ω‖)) P) ∧
      (∀ k < n, Integrable (fun ω =>
        cosh (lam * ‖M' k ω‖) * exp (lam * ‖M' (k + 1) ω - M' k ω‖)) P) := by
  intro M'
  have hM'_sm : ∀ k, StronglyMeasurable[ℱ k] (M' k) := fun k =>
    hM.stronglyAdapted.stoppedProcess_of_discrete
      (isStoppingTime_normHittingTime hM.stronglyAdapted r n) k
  have hcosh_sm : ∀ k, StronglyMeasurable (fun ω => cosh (lam * ‖M' k ω‖)) := fun k =>
    (Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
      ((hM'_sm k).mono (ℱ.le k))
  have hint_sum : ∀ k ≤ n, Integrable (fun ω =>
      cosh (lam * r) * (1 + ∑ j ∈ Finset.range k, exp (lam * ‖M (j + 1) ω - M j ω‖))) P :=
    fun k hk => ((integrable_const 1).add (integrable_finsetSum (Finset.range k) fun j hj =>
      hexp j ((Finset.mem_range.mp hj).trans_le hk))).const_mul _
  refine ⟨fun k hk => (hint_sum k hk).mono' (hcosh_sm k).aestronglyMeasurable ?_,
    fun k hk => (hint_sum (k + 1) hk).mono' ((hcosh_sm k).aestronglyMeasurable.mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
        (((hM'_sm (k + 1)).mono (ℱ.le (k + 1))).sub
          ((hM'_sm k).mono (ℱ.le k)))).aestronglyMeasurable) ?_⟩
  · filter_upwards [hM0] with ω h0
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    exact cosh_stopped_norm_le_sum M hlam hr n h0 k hk
  · filter_upwards [hM0] with ω h0
    have hd := congrFun (stopped_diff_eq_indicator M (normHittingTime M r n) k) ω
    rw [Real.norm_of_nonneg (by positivity), hd]
    by_cases hlt : k < normHittingTime M r n ω
    · rw [Set.indicator_of_mem (by simpa [Nat.cast_lt] using hlt)]
      have hmem := Finset.single_le_sum (f := fun j => exp (lam * ‖M (j + 1) ω - M j ω‖))
        (fun _ _ => (exp_pos _).le) (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact mul_le_mul (cosh_stopped_le_of_lt M hlam hr n k hlt) (by linarith)
        (exp_pos _).le (Real.cosh_pos _).le
    · rw [Set.indicator_of_notMem (by simpa [Nat.cast_lt] using hlt), norm_zero, mul_zero,
        exp_zero, mul_one]
      exact (cosh_stopped_norm_le_sum M hlam hr n h0 k hk.le).trans (mul_le_mul_of_nonneg_left
        (by rw [Finset.sum_range_succ]; linarith [(exp_pos (lam * ‖M (k + 1) ω - M k ω‖)).le])
        (Real.cosh_pos _).le)

private lemma stopped_inv_prod_integrable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    {lam r : ℝ} (n : ℕ) {e : ℕ → Ω → ℝ}
    (he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j)) {k : ℕ} (hk : k ≤ n)
    (hcosh : Integrable (fun ω =>
      cosh (lam * ‖stoppedProcess M
        (fun ω' => (normHittingTime M r n ω' : WithTop ℕ)) k ω‖)) P) :
    Integrable (fun ω => (∏ j ∈ Finset.range k, (1 + max (e j ω) 0))⁻¹ *
      cosh (lam * ‖stoppedProcess M
        (fun ω' => (normHittingTime M r n ω' : WithTop ℕ)) k ω‖)) P := by
  have hτ := isStoppingTime_normHittingTime hM.stronglyAdapted r n
  have hP_ge1 : ∀ ω, 1 ≤ ∏ j ∈ Finset.range k, (1 + max (e j ω) 0) := fun ω =>
    Finset.one_le_prod₀ fun j _ => by linarith [le_max_right (e j ω) 0]
  have hP_sm : StronglyMeasurable (fun ω => ∏ j ∈ Finset.range k, (1 + max (e j ω) 0)) :=
    Finset.stronglyMeasurable_fun_prod _ fun j hj => stronglyMeasurable_const.add
      (((continuous_id.max continuous_const).comp_stronglyMeasurable
        (he_sm j ((Finset.mem_range.mp hj).trans_le hk))).mono (ℱ.le j))
  refine hcosh.mono' ((hP_sm.measurable.inv.stronglyMeasurable).mul
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_norm)).comp_stronglyMeasurable
    ((hM.stronglyAdapted.stoppedProcess_of_discrete hτ k).mono
      (ℱ.le k)))).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith [hP_ge1 ω]))
    (Real.cosh_pos _).le)]
  exact mul_le_of_le_one_left (Real.cosh_pos _).le (inv_le_one_of_one_le₀ (hP_ge1 ω))

private lemma stopped_cosh_inv_prod_step {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    {lam r : ℝ} (n : ℕ) {e : ℕ → Ω → ℝ}
    (he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j))
    (he_nn : ∀ j < n, ∀ᵐ ω ∂P, 0 ≤ e j ω)
    (hstep : ∀ j < n, ∀ (x : Ω → E) (s : Set Ω),
      StronglyMeasurable[ℱ j] x → MeasurableSet[ℱ j] s →
      Integrable (fun ω => cosh (lam * ‖x ω‖)) P →
      Integrable (fun ω =>
        cosh (lam * ‖x ω‖) * exp (lam * ‖s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖)) P →
      P[fun ω => cosh (lam * ‖x ω + s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖) | ℱ j] ≤ᵐ[P]
        fun ω => (1 + e j ω) * cosh (lam * ‖x ω‖)) :
    let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
    let Pprod : ℕ → Ω → ℝ := fun k ω => ∏ j ∈ Finset.range k, (1 + max (e j ω) 0)
    (∀ k ≤ n, Integrable (fun ω => cosh (lam * ‖M' k ω‖)) P) →
    (∀ k < n, Integrable (fun ω =>
      cosh (lam * ‖M' k ω‖) * exp (lam * ‖M' (k + 1) ω - M' k ω‖)) P) →
    ∀ k < n,
      ∫ ω, (Pprod (k + 1) ω)⁻¹ * cosh (lam * ‖M' (k + 1) ω‖) ∂P ≤
        ∫ ω, (Pprod k ω)⁻¹ * cosh (lam * ‖M' k ω‖) ∂P := by
  intro M' Pprod hcosh_int hprod_int k hk
  have hτ := isStoppingTime_normHittingTime hM.stronglyAdapted r n
  have hP_sm : StronglyMeasurable[ℱ k] (fun ω => (Pprod (k + 1) ω)⁻¹) :=
    (Finset.stronglyMeasurable_fun_prod _ fun j hj => stronglyMeasurable_const.add
      (((continuous_id.max continuous_const).comp_stronglyMeasurable
        (he_sm j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans_lt hk))).mono
        (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))).measurable.inv.stronglyMeasurable
  let s : Set Ω := {ω | (k : WithTop ℕ) < (normHittingTime M r n ω : WithTop ℕ)}
  have hind : ∀ ω, M' (k + 1) ω - M' k ω = s.indicator (fun ω' => M (k + 1) ω' - M k ω') ω :=
    fun ω => congrFun (stopped_diff_eq_indicator M (normHittingTime M r n) k) ω
  have hstep_k := hstep k hk (M' k) s (hM.stronglyAdapted.stoppedProcess_of_discrete hτ k)
    (by simpa [s, Set.compl_ofPred] using (hτ k).compl) (hcosh_int k hk.le)
    ((hprod_int k hk).congr (.of_forall fun ω => by simp only [hind ω]))
  simp only [← hind, add_sub_cancel] at hstep_k
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ k) (mΩ := mΩ) (μ := P)
    hP_sm (stopped_inv_prod_integrable hM n he_sm (k := k + 1) hk (hcosh_int (k + 1) hk))
    (hcosh_int (k + 1) hk)
  refine (integral_condExp (ℱ.le k)).symm.trans_le (integral_mono_ae integrable_condExp
    (stopped_inv_prod_integrable hM n he_sm (k := k) hk.le (hcosh_int k hk.le)) ?_)
  filter_upwards [hpull, hstep_k, he_nn k hk] with ω hp1 hp2 hnn
  have hP1 : 1 ≤ Pprod (k + 1) ω :=
    Finset.one_le_prod₀ fun j _ => by linarith [le_max_right (e j ω) 0]
  have hPr : Pprod (k + 1) ω = Pprod k ω * (1 + e k ω) := by
    simp [Pprod, Finset.prod_range_succ, hnn]
  refine (hp1.trans_le (mul_le_mul_of_nonneg_left hp2 (inv_nonneg.mpr (by linarith)))).trans_eq ?_
  dsimp only
  rw [hPr, mul_inv, mul_assoc, inv_mul_cancel_left₀ (by linarith)]

private lemma markov_cosh_stopped_tail_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] (M : ℕ → Ω → E)
    (n : ℕ) {lam r K : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hK0 : 0 ≤ K)
    (hcosh : Integrable (fun ω =>
      cosh (lam * ‖stoppedProcess M
        (fun ω' => (normHittingTime M r n ω' : WithTop ℕ)) n ω‖)) P)
    (hInt : ∫ ω, cosh (lam * ‖stoppedProcess M
      (fun ω' => (normHittingTime M r n ω' : WithTop ℕ)) n ω‖) ∂P ≤ K) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * exp (-lam * r) * K := by
  let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
  have hsub : {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ⊆ {ω | cosh (lam * r) ≤ cosh (lam * ‖M' n ω‖)} := by
    rintro ω ⟨k, hkn, hkr⟩
    simpa [M', stoppedProcess, normHittingTime, min_eq_right (Function.hittingBtwn_le _ _ 0 n),
      Real.cosh_le_cosh, abs_of_nonneg (mul_nonneg hlam hr),
      abs_of_nonneg (mul_nonneg hlam (norm_nonneg _))] using mul_le_mul_of_nonneg_left
      (Set.mem_Ici.mp (Function.hittingBtwn_mem (f := fun i => ‖M i ω‖) (A := Set.Ici r)
        ⟨k, ⟨Nat.zero_le k, hkn⟩, hkr⟩)) hlam
  refine (((le_mul_inv_iff₀ (Real.cosh_pos _)).mpr (mul_comm (cosh (lam * r)) _ ▸
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.cosh_pos _).le).trans
      ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => (Real.cosh_pos _).le) hcosh _).trans
        hInt))).trans (mul_le_mul_of_nonneg_left (inv_cosh_le_two_mul_exp (lam * r)) hK0)).trans_eq
    (by rw [neg_mul, mul_comm K, mul_assoc])

private lemma stopped_cosh_maximal_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {lam r : ℝ} (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    {e : ℕ → Ω → ℝ} {K : ℝ} (he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j))
    (he_nn : ∀ j < n, ∀ᵐ ω ∂P, 0 ≤ e j ω)
    (hK : ∀ᵐ ω ∂P, ∏ j ∈ Finset.range n, (1 + e j ω) ≤ K)
    (hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P)
    (hstep : ∀ j < n, ∀ (x : Ω → E) (s : Set Ω),
      StronglyMeasurable[ℱ j] x → MeasurableSet[ℱ j] s →
      Integrable (fun ω => cosh (lam * ‖x ω‖)) P →
      Integrable (fun ω =>
        cosh (lam * ‖x ω‖) * exp (lam * ‖s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖)) P →
      P[fun ω => cosh (lam * ‖x ω + s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖) | ℱ j] ≤ᵐ[P]
        fun ω => (1 + e j ω) * cosh (lam * ‖x ω‖)) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * exp (-lam * r) * K := by
  let M' := stoppedProcess M (fun ω' => (normHittingTime M r n ω' : WithTop ℕ))
  let Pprod : ℕ → Ω → ℝ := fun k ω => ∏ j ∈ Finset.range k, (1 + max (e j ω) 0)
  obtain ⟨hcosh_int, hprod_int⟩ := cosh_stopped_integrable hM hM0 hlam hr n hexp
  have hind : ∀ k ≤ n, ∫ ω, (Pprod k ω)⁻¹ * cosh (lam * ‖M' k ω‖) ∂P ≤ 1 := fun k hk => by
    induction k with
    | zero => rw [integral_congr_ae (hM0.mono fun ω h0 => show (Pprod 0 ω)⁻¹ * cosh (lam * ‖M' 0 ω‖)
        = (1 : ℝ) by simp [Pprod, M', stoppedProcess, h0]), integral_const, smul_eq_mul,
      probReal_univ, mul_one]
    | succ k ih =>
      exact (stopped_cosh_inv_prod_step hM n he_sm he_nn hstep hcosh_int hprod_int k hk).trans
        (ih (Nat.le_of_succ_le hk))
  have hae_e : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, max (e j ω) 0 = e j ω ∧ 0 ≤ e j ω :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun j hj =>
      (he_nn j (Finset.mem_range.mp hj)).mono fun _ hω => ⟨max_eq_left hω, hω⟩
  have hK0 : 0 ≤ K := by
    obtain ⟨ω, hω1, hω2⟩ := (hae_e.and hK).exists
    exact (Finset.prod_nonneg fun j hj => by linarith [(hω1 j hj).2]).trans hω2
  have hGn_int := integral_mono_ae (hcosh_int n le_rfl)
    ((stopped_inv_prod_integrable hM n he_sm le_rfl (hcosh_int n le_rfl)).const_mul K) (by
    filter_upwards [hae_e, hK] with ω hωe hωK
    have hP_pos : 0 < Pprod n ω :=
      (Finset.one_le_prod₀ fun j _ => by linarith [le_max_right (e j ω) 0]).trans_lt' zero_lt_one
    have hP_eq : Pprod n ω = ∏ j ∈ Finset.range n, (1 + e j ω) :=
      Finset.prod_congr rfl fun j hj => by simp [(hωe j hj).1]
    exact (mul_le_mul_of_nonneg_right (hP_eq ▸ hωK) (by positivity)).trans_eq'
      (by dsimp only [Pprod]; field_simp [hP_pos.ne']))
  rw [integral_const_mul] at hGn_int
  exact markov_cosh_stopped_tail_le M n hlam hr hK0 (hcosh_int n le_rfl)
    (hGn_int.trans ((mul_le_mul_of_nonneg_left (hind n le_rfl) hK0).trans_eq (mul_one K)))

private lemma condExp_indicator_martingale_diff_eq_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E} (hM : Martingale M ℱ P)
    (j : ℕ) {s : Set Ω} (hs : MeasurableSet[ℱ j] s) :
    P[s.indicator (fun ω => M (j + 1) ω - M j ω) | ℱ j] =ᵐ[P] 0 := by
  classical
  have hd_int : Integrable (fun ω => M (j + 1) ω - M j ω) P :=
    (hM.integrable (j + 1)).sub (hM.integrable j)
  filter_upwards [condExp_indicator hd_int hs, condExp_martingale_diff_eq_zero hM j] with ω h1 h2
  rw [h1, Set.indicator_apply]
  split_ifs <;> [exact h2; rfl]

/-- **Pinelis (1994), Theorem 3.1** (p. 1684; `Ψ = ‖·‖` specialization of Theorem 3.2 `(3.1)`,
pp. 1684–1685; `arXiv:1208.2200v2`, pp. 8–9): for a martingale `M` with `M 0 = 0`
a.s. in a `(2, D)`-smooth Banach space, if `e_j := D² 𝔼[exp(λ ‖d_{j+1}‖) - 1 - λ ‖d_{j+1}‖ | ℱ_j]`
satisfies `∏_{j < n} (1 + e_j) ≤ K` a.s., then
`P(sup_{k ≤ n} ‖M k‖ ≥ r) ≤ 2 exp (-λ r) K`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_exp_prod {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {lam r K : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P)
    (hK : ∀ᵐ ω ∂P, ∏ j ∈ Finset.range n, (1 + D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω) ≤ K) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * exp (-lam * r) * K := by
  classical
  let e : ℕ → Ω → ℝ := fun j ω => D ^ 2 * P[fun ω' =>
    exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω
  have he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j) := fun j _ =>
    stronglyMeasurable_const.mul stronglyMeasurable_condExp
  have he_nn : ∀ j < n, ∀ᵐ ω ∂P, 0 ≤ e j ω := fun j _ => by
    have hnn := condExp_nonneg (m := ℱ j) (μ := P) (Filter.Eventually.of_forall fun ω => by
      change 0 ≤ exp (lam * ‖M (j + 1) ω - M j ω‖) - 1 - lam * ‖M (j + 1) ω - M j ω‖
      linarith [Real.add_one_le_exp (lam * ‖M (j + 1) ω - M j ω‖)])
    filter_upwards [hnn] with ω hω
    exact mul_nonneg (sq_nonneg D) hω
  refine stopped_cosh_maximal_le hM hM0 n hlam hr he_sm he_nn hK hexp
    fun j hj x s hx hs _ hint_prod => ?_
  let d : Ω → E := fun ω => M (j + 1) ω - M j ω
  have hd_int : Integrable d P := (hM.integrable (j + 1)).sub (hM.integrable j)
  have hind_cond := condExp_indicator_martingale_diff_eq_zero hM j hs
  have h1 := hD.condExp_cosh_norm_add_le hlam hx (hd_int.indicator (ℱ.le j s hs)) hind_cond
    hint_prod
  have hmono : P[fun ω => exp (lam * ‖s.indicator d ω‖) - 1 - lam * ‖s.indicator d ω‖ | ℱ j] ≤ᵐ[P]
      P[fun ω => exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ | ℱ j] := by
    have hint_phi_d : Integrable (fun ω => exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) P :=
      ((hexp j hj).sub (integrable_const 1)).sub (hd_int.norm.const_mul lam)
    have hint_phi_ind : Integrable
        (fun ω => exp (lam * ‖s.indicator d ω‖) - 1 - lam * ‖s.indicator d ω‖) P :=
      hint_phi_d.mono' ((((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).sub
        continuous_const).sub (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
        (hd_int.indicator (ℱ.le j s hs)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => by
        have hnn : 0 ≤ exp (lam * ‖s.indicator d ω‖) - 1 - lam * ‖s.indicator d ω‖ := by
          linarith [Real.add_one_le_exp (lam * ‖s.indicator d ω‖)]
        have hnn2 : 0 ≤ exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ := by
          linarith [Real.add_one_le_exp (lam * ‖d ω‖)]
        rw [Real.norm_of_nonneg hnn]
        by_cases hω : ω ∈ s <;> simp [hω, hnn2])
    refine condExp_mono (m := ℱ j) hint_phi_ind hint_phi_d (Filter.Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ s
    · simp [hω]
    · simp [hω]; linarith [Real.add_one_le_exp (lam * ‖d ω‖)]
  filter_upwards [h1, hmono] with ω ha hb
  exact ha.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb (sq_nonneg D))) (Real.cosh_pos _).le)

/-- **Pinelis (1994), Theorem 3.1** (p. 1684; `Ψ = ‖·‖` specialization of Theorem 3.2 `(3.2)`,
p. 1685; `arXiv:1208.2200v2`, pp. 8–9): for a martingale `M` with `M 0 = 0` a.s.
in a `(2, D)`-smooth Banach space, if `∑_{j < n} D² 𝔼[exp(λ ‖d_{j+1}‖) - 1 - λ ‖d_{j+1}‖ | ℱ_j] ≤ C`
a.s., then `P(sup_{k ≤ n} ‖M k‖ ≥ r) ≤ 2 exp (-λ r + C)`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_exp {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {lam r C : ℝ}
    (hlam : 0 ≤ lam) (hr : 0 ≤ r)
    (hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P)
    (hC : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω ≤ C) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * exp (-lam * r + C) := by
  have hae_nn : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, 0 ≤ P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun j _ =>
      condExp_nonneg (m := ℱ j) (μ := P) (Filter.Eventually.of_forall fun ω => by
        change 0 ≤ exp (lam * ‖M (j + 1) ω - M j ω‖) - 1 - lam * ‖M (j + 1) ω - M j ω‖
        linarith [Real.add_one_le_exp (lam * ‖M (j + 1) ω - M j ω‖)])
  have hK : ∀ᵐ ω ∂P, ∏ j ∈ Finset.range n, (1 + D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω) ≤
      exp C := by
    filter_upwards [hC, hae_nn] with ω hω hnn
    calc ∏ j ∈ Finset.range n, (1 + D ^ 2 * P[fun ω' =>
          exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω)
        ≤ ∏ j ∈ Finset.range n, exp (D ^ 2 * P[fun ω' =>
            exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω) :=
          Finset.prod_le_prod₀ (fun j hj => by
            nlinarith [sq_nonneg D, hnn j hj]) fun j _ => by
            linarith [Real.add_one_le_exp (D ^ 2 * P[fun ω' =>
              exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 -
                lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω)]
      _ = exp (∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
            exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω) :=
          (Real.exp_sum _ _).symm
      _ ≤ exp C := Real.exp_le_exp.mpr hω
  have h := hD.measureReal_sup_norm_ge_le_exp_prod hM hM0 n hlam hr hexp hK
  rwa [mul_assoc, ← Real.exp_add] at h

/-! ### Shared MGF series and optimization helpers for Theorems 3.3–3.5 and Section 8 -/

namespace PinelisInternal

/-- Power series for `exp x - 1 - x` starting at degree `2`. -/
lemma exp_sub_one_sub_hasSum (x : ℝ) :
    HasSum (fun m : ℕ => x ^ (m + 2) / (Nat.factorial (m + 2) : ℝ)) (exp x - 1 - x) := by
  have hsum : HasSum (fun n : ℕ => x ^ n / (Nat.factorial n : ℝ)) (exp x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable x).hasSum
  have h2 := (hasSum_nat_add_iff' 2).2 hsum
  simpa [Finset.sum_range_succ, Nat.factorial, sub_sub] using h2

/-- Quadratic comparison for `exp (lam * u) - 1 - lam * u` on `0 ≤ u ≤ a`. -/
lemma exp_sub_one_sub_le_sq {a u lam : ℝ} (ha : 0 < a) (hu0 : 0 ≤ u) (hua : u ≤ a)
    (hlam : 0 ≤ lam) :
    exp (lam * u) - 1 - lam * u ≤ ((exp (lam * a) - 1 - lam * a) / a ^ 2) * u ^ 2 := by
  have hsum_eq : ∀ y : ℝ,
      HasSum (fun m : ℕ => y ^ 2 * (lam ^ 2 * (lam * y) ^ m / (Nat.factorial (m + 2) : ℝ)))
        (exp (lam * y) - 1 - lam * y) := fun y => by
    convert exp_sub_one_sub_hasSum (lam * y) using 2 with m
    simp only [mul_pow, pow_add]; ring
  have hsum_rhs : HasSum
      (fun m : ℕ => (u ^ 2 / a ^ 2) * (a ^ 2 * (lam ^ 2 * (lam * a) ^ m /
        (Nat.factorial (m + 2) : ℝ))))
      ((u ^ 2 / a ^ 2) * (exp (lam * a) - 1 - lam * a)) :=
    (hsum_eq a).mul_left (u ^ 2 / a ^ 2)
  have hle : ∑' m : ℕ, u ^ 2 * (lam ^ 2 * (lam * u) ^ m / (Nat.factorial (m + 2) : ℝ)) ≤
      ∑' m : ℕ, (u ^ 2 / a ^ 2) *
        (a ^ 2 * (lam ^ 2 * (lam * a) ^ m / (Nat.factorial (m + 2) : ℝ))) := by
    refine (hsum_eq u).summable.tsum_le_tsum (fun m => ?_) hsum_rhs.summable
    have h1 : lam ^ 2 * (lam * u) ^ m / (Nat.factorial (m + 2) : ℝ) ≤
        lam ^ 2 * (lam * a) ^ m / (Nat.factorial (m + 2) : ℝ) := by gcongr
    have h2 : u ^ 2 * (lam ^ 2 * (lam * u) ^ m / (Nat.factorial (m + 2) : ℝ)) ≤
        u ^ 2 * (lam ^ 2 * (lam * a) ^ m / (Nat.factorial (m + 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg u)
    refine h2.trans_eq ?_
    field_simp [ha.ne']
  rw [← (hsum_eq u).tsum_eq]
  exact hle.trans_eq (hsum_rhs.tsum_eq.trans (by ring))

/-- Variational Bernstein exponent identity for `λ ∈ [0, 1 / Γ)`. -/
lemma pinelis_bernstein_min_eq {B Γ r : ℝ} (hB : 0 < B) (hΓ : 0 < Γ) (hr : 0 ≤ r) :
    let u := √(B ^ 2 + 2 * Γ * r)
    let lam := (u - B) / (Γ * u)
    0 ≤ lam ∧ lam * Γ < 1 ∧
      -lam * r + B ^ 2 * lam ^ 2 / (2 * (1 - lam * Γ)) =
        -(r ^ 2 / (B ^ 2 + Γ * r + B * u)) := by
  intro u lam
  have hu2 : u ^ 2 = B ^ 2 + 2 * Γ * r := Real.sq_sqrt (by positivity)
  have hu_ge : B ≤ u := by nlinarith [Real.sqrt_nonneg (B ^ 2 + 2 * Γ * r), mul_nonneg hΓ.le hr]
  have hu_pos : 0 < u := hB.trans_le hu_ge
  have hlam_nn : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hu_ge) (mul_pos hΓ hu_pos).le
  have h1_sub : 1 - lam * Γ = B / u := by dsimp [lam]; field_simp [hΓ.ne', hu_pos.ne']; ring
  have hlam_lt : lam * Γ < 1 := by
    have : 0 < B / u := div_pos hB hu_pos
    linarith
  refine ⟨hlam_nn, hlam_lt, ?_⟩
  have hr_val : r = (u ^ 2 - B ^ 2) / (2 * Γ) := by
    have : 2 * Γ * r = u ^ 2 - B ^ 2 := by linarith
    field_simp [hΓ.ne']; linarith
  have hden : B ^ 2 + Γ * r + B * u = (u + B) ^ 2 / 2 := by linarith
  rw [h1_sub, hden, hr_val]
  have huB : u + B ≠ 0 := by linarith
  dsimp [lam]
  field_simp [hΓ.ne', hB.ne', hu_pos.ne', huB]
  ring

/-- Variational Bennett exponent identity at `λ = (1 / a) log (1 + r a / b²)`. -/
lemma pinelis_bennett_min_eq {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r) :
    let lam := (1 / a) * Real.log (1 + r * a / b ^ 2)
    0 ≤ lam ∧ -lam * r + (exp (lam * a) - 1 - lam * a) * (b ^ 2 / a ^ 2) =
      r / a - (r / a + b ^ 2 / a ^ 2) * Real.log (1 + r * a / b ^ 2) := by
  intro lam
  have h1 : 1 ≤ 1 + r * a / b ^ 2 := by simp only [le_add_iff_nonneg_right]; positivity
  have hpos : 0 < 1 + r * a / b ^ 2 := by positivity
  refine ⟨mul_nonneg (one_div_nonneg.mpr ha.le) (Real.log_nonneg h1), ?_⟩
  have hla : lam * a = Real.log (1 + r * a / b ^ 2) := by dsimp [lam]; field_simp [ha.ne']
  rw [hla, Real.exp_log hpos]
  have hring : -(1 / a * Real.log (1 + r * a / b ^ 2)) * r +
      (1 + r * a / b ^ 2 - 1 - Real.log (1 + r * a / b ^ 2)) * (b ^ 2 / a ^ 2) =
      r / a - (r / a + b ^ 2 / a ^ 2) * Real.log (1 + r * a / b ^ 2) := by
    field_simp [ha.ne', hb.ne']; ring
  simpa [lam] using hring

/-- Power-form upper bound on the Bennett exponent for `r > 0`. -/
lemma pinelis_bennett_le_pow {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    exp (r / a - (r / a + b ^ 2 / a ^ 2) * Real.log (1 + r * a / b ^ 2)) ≤
      (exp 1 * b ^ 2 / (r * a)) ^ (r / a) := by
  have hbase : 0 < exp 1 * b ^ 2 / (r * a) := by positivity
  rw [Real.rpow_def_of_pos hbase, Real.exp_le_exp]
  have hlog1 : Real.log (exp 1 * b ^ 2 / (r * a)) = 1 - Real.log (r * a / b ^ 2) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (exp_pos 1).ne' (pow_ne_zero 2 hb.ne'),
      Real.log_exp, Real.log_div (by positivity) (pow_ne_zero 2 hb.ne')]
    ring
  rw [hlog1]
  have hlog_mono : Real.log (r * a / b ^ 2) ≤ Real.log (1 + r * a / b ^ 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have h1_le : 1 ≤ 1 + r * a / b ^ 2 := by simp only [le_add_iff_nonneg_right]; positivity
  have hlog_nn : 0 ≤ Real.log (1 + r * a / b ^ 2) := Real.log_nonneg h1_le
  have h1 : (r / a) * Real.log (r * a / b ^ 2) ≤ (r / a) * Real.log (1 + r * a / b ^ 2) :=
    mul_le_mul_of_nonneg_left hlog_mono (by positivity)
  have h2 : 0 ≤ (b ^ 2 / a ^ 2) * Real.log (1 + r * a / b ^ 2) :=
    mul_nonneg (by positivity) hlog_nn
  linarith [show r / a * (1 - Real.log (r * a / b ^ 2)) =
    r / a - (r / a) * Real.log (r * a / b ^ 2) by ring]

/-- Integrability of a nonnegative function from integrability of its square. -/
lemma integrable_of_sq_integrable_of_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    (hint2 : Integrable (fun ω => Y ω ^ 2) P) :
    Integrable Y P := by
  have hsm : AEStronglyMeasurable Y P := by
    have hsq : (fun ω => √(Y ω ^ 2)) = Y := funext fun ω => Real.sqrt_sq (hY ω)
    rw [← hsq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable hint2.aestronglyMeasurable
  refine ((integrable_const (1 : ℝ)).add hint2).mono' hsm (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (hY ω)]
  change Y ω ≤ 1 + Y ω ^ 2
  nlinarith [sq_nonneg (Y ω - 1)]

/-- Exponential integrability from an a.s. norm bound `‖d‖ ≤ a`. -/
lemma integrable_exp_mul_norm_of_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] {d : Ω → E}
    (hd : AEStronglyMeasurable d P) {lam a : ℝ} (hlam : 0 ≤ lam)
    (hda : ∀ᵐ ω ∂P, ‖d ω‖ ≤ a) :
    Integrable (fun ω => exp (lam * ‖d ω‖)) P := by
  refine (integrable_const (exp (lam * a))).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_norm)).comp_aestronglyMeasurable
      hd) ?_
  filter_upwards [hda] with ω hω
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)

end PinelisInternal

open PinelisInternal

private lemma condExp_exp_sub_one_sub_eq_tsum {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (m : MeasurableSpace Ω) {Y : Ω → ℝ} (hY : ∀ ω, 0 ≤ Y ω)
    {Γ M lam : ℝ} (hΓ : 0 < Γ) (hlam : 0 ≤ lam) (hlamΓ : lam * Γ < 1)
    (hint_m : ∀ k : ℕ, 2 ≤ k → Integrable (fun ω => Y ω ^ k) P)
    (hInt_bd : ∀ k : ℕ, 2 ≤ k → ∫ ω, Y ω ^ k ∂P ≤ (Nat.factorial k : ℝ) * Γ ^ (k - 2) * M / 2) :
    Integrable (fun ω => exp (lam * Y ω)) P ∧
      P[fun ω => exp (lam * Y ω) - 1 - lam * Y ω | m] =ᵐ[P]
        fun ω => ∑' k : ℕ, P[fun ω' =>
          (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * Y ω' ^ (k + 2) | m] ω := by
  let f : ℕ → Ω → ℝ := fun k ω => (lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)) * Y ω ^ (k + 2)
  have hY_int := integrable_of_sq_integrable_of_nonneg hY (hint_m 2 le_rfl)
  have hf_nn : ∀ k ω, 0 ≤ f k ω := fun k ω =>
    mul_nonneg (div_nonneg (pow_nonneg hlam _) (Nat.cast_nonneg _)) (pow_nonneg (hY ω) _)
  have hf_int : ∀ k, Integrable (f k) P := fun k => (hint_m (k + 2) (by omega)).const_mul _
  have hInt_le : ∀ k, ∫ ω, f k ω ∂P ≤ (lam ^ 2 * M / 2) * (lam * Γ) ^ k := fun k => by
    rw [integral_const_mul]
    have hfac : (Nat.factorial (k + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    refine (mul_le_mul_of_nonneg_left (hInt_bd (k + 2) (by omega)) (by positivity)).trans_eq ?_
    rw [Nat.add_sub_cancel]; field_simp; rw [mul_pow, pow_add]; ring
  let r : ℕ → NNReal := fun k => (∫ ω, f k ω ∂P).toNNReal
  have hr_sum : Summable r := NNReal.summable_coe.mp <| by
    rw [show (fun k => (r k : ℝ)) = fun k => ∫ ω, f k ω ∂P from
      funext fun k => Real.coe_toNNReal _ (integral_nonneg (hf_nn k))]
    exact Summable.of_nonneg_of_le (fun k => integral_nonneg (hf_nn k)) hInt_le
      ((summable_geometric_of_lt_one (mul_nonneg hlam hΓ.le) hlamΓ).mul_left _)
  have hf_lint : ∑' k : ℕ, ∫⁻ ω, ‖f k ω‖ₑ ∂P ≠ ∞ := by
    rw [show (fun k => ∫⁻ ω, ‖f k ω‖ₑ ∂P) = fun k => (r k : ℝ≥0∞) from funext fun k => by
      simp_rw [Real.eNorm_of_nonneg (hf_nn k _)]
      exact (ofReal_integral_eq_lintegral_ofReal (hf_int k)
        (Filter.Eventually.of_forall (hf_nn k))).symm]
    exact ENNReal.tsum_coe_ne_top_iff_summable.mpr hr_sum
  have htsum_eq : (fun ω => ∑' k, f k ω) = fun ω => exp (lam * Y ω) - 1 - lam * Y ω :=
    funext fun ω => by
      have h1 : (fun k => f k ω) = fun k => (lam * Y ω) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) :=
        funext fun k => by dsimp only [f]; rw [mul_pow]; ring
      rw [h1, (exp_sub_one_sub_hasSum (lam * Y ω)).tsum_eq]
  have hg_int : Integrable (fun ω => exp (lam * Y ω) - 1 - lam * Y ω) P := by
    have hg_fin : ∫⁻ ω, ‖exp (lam * Y ω) - 1 - lam * Y ω‖ₑ ∂P < ⊤ := by
      have hle : ∫⁻ ω, ‖exp (lam * Y ω) - 1 - lam * Y ω‖ₑ ∂P ≤ ∫⁻ ω, ∑' k, ‖f k ω‖ₑ ∂P :=
        lintegral_mono fun ω => by rw [← congrFun htsum_eq ω]; exact eNorm_tsum_le_tsum_eNorm
      rw [lintegral_tsum fun k => (hf_int k).aestronglyMeasurable.eNorm] at hle
      exact hle.trans_lt (Ne.lt_top hf_lint)
    exact ⟨(((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      continuous_const).sub (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hY_int.aestronglyMeasurable, hg_fin⟩
  have hcond := condExp_tsum (m := m) (fun k => (hf_int k).aestronglyMeasurable) hf_lint
  rw [htsum_eq] at hcond
  exact ⟨((hg_int.add (integrable_const 1)).add (hY_int.const_mul lam)).congr
    (Filter.Eventually.of_forall fun ω => by simp only [Pi.add_apply]; ring), hcond⟩

namespace PinelisInternal

/-- Summed conditional Bernstein moment bound on `∑ j ∈ s, 𝔼[exp (λ Y j) - 1 - λ Y j | m j]`. -/
lemma sum_condExp_exp_sub_one_sub_le_of_moments {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (s : Finset ι) (m : ι → MeasurableSpace Ω)
    (hm : ∀ j ∈ s, m j ≤ mΩ) {Y : ι → Ω → ℝ} (hY : ∀ j ∈ s, ∀ ω, 0 ≤ Y j ω)
    {Γ M lam : ℝ} (hΓ : 0 < Γ) (hlam : 0 ≤ lam) (hlamΓ : lam * Γ < 1)
    (hint_m : ∀ k : ℕ, 2 ≤ k → ∀ j ∈ s, Integrable (fun ω => Y j ω ^ k) P)
    (hmom : ∀ k : ℕ, 2 ≤ k → ∀ᵐ ω ∂P,
      ∑ j ∈ s, P[fun ω' => Y j ω' ^ k | m j] ω ≤ (Nat.factorial k : ℝ) * Γ ^ (k - 2) * M / 2) :
    (∀ j ∈ s, Integrable (fun ω => exp (lam * Y j ω)) P) ∧
      ∀ᵐ ω ∂P, ∑ j ∈ s, P[fun ω' => exp (lam * Y j ω') - 1 - lam * Y j ω' | m j] ω ≤
        (M / 2) * (lam ^ 2 / (1 - lam * Γ)) := by
  let c : ℕ → ℝ := fun k => lam ^ (k + 2) / (Nat.factorial (k + 2) : ℝ)
  let term : ℕ → ι → Ω → ℝ := fun k j ω => c k * Y j ω ^ (k + 2)
  have hInt_bd : ∀ j ∈ s, ∀ k : ℕ, 2 ≤ k →
      ∫ ω, Y j ω ^ k ∂P ≤ (Nat.factorial k : ℝ) * Γ ^ (k - 2) * M / 2 := fun j hj k hk => by
    have hae_nn : ∀ᵐ ω ∂P, ∀ i ∈ s, 0 ≤ P[fun ω' => Y i ω' ^ k | m i] ω :=
      (ae_ball_iff s.finite_toSet.countable).mpr fun i hi =>
        condExp_nonneg (Filter.Eventually.of_forall fun ω => pow_nonneg (hY i hi ω) k)
    have hle_j : P[fun ω => Y j ω ^ k | m j] ≤ᵐ[P]
        fun _ => (Nat.factorial k : ℝ) * Γ ^ (k - 2) * M / 2 := by
      filter_upwards [hae_nn, hmom k hk] with ω hnn hsum
      exact (Finset.single_le_sum hnn hj).trans hsum
    exact (integral_condExp (hm j hj)).symm.trans_le
      ((integral_mono_ae integrable_condExp (integrable_const _) hle_j).trans_eq (by simp))
  have hsingle := fun j hj => condExp_exp_sub_one_sub_eq_tsum (m j) (hY j hj) hΓ hlam hlamΓ
    (fun k hk => hint_m k hk j hj) (hInt_bd j hj)
  refine ⟨fun j hj => (hsingle j hj).1, ?_⟩
  have hae_k : ∀ᵐ ω ∂P, ∀ k : ℕ,
      (∀ j ∈ s, 0 ≤ P[term k j | m j] ω ∧
        P[term k j | m j] ω = c k * P[fun ω' => Y j ω' ^ (k + 2) | m j] ω) ∧
      ∑ j ∈ s, P[fun ω' => Y j ω' ^ (k + 2) | m j] ω ≤
        (Nat.factorial (k + 2) : ℝ) * Γ ^ k * M / 2 := ae_all_iff.mpr fun k => by
    refine ((ae_ball_iff s.finite_toSet.countable).mpr fun j hj => ?_).and
      ((hmom (k + 2) (by omega)).mono fun ω h => by simpa [Nat.add_sub_cancel] using h)
    exact (condExp_nonneg (m := m j) (μ := P) (Filter.Eventually.of_forall fun ω =>
      mul_nonneg (div_nonneg (pow_nonneg hlam _) (Nat.cast_nonneg _))
        (pow_nonneg (hY j hj ω) (k + 2)))).and
      (condExp_smul (m₀ := mΩ) (μ := P) (c k) (fun ω => Y j ω ^ (k + 2)) (m j))
  filter_upwards [(ae_ball_iff s.finite_toSet.countable).mpr fun j hj => (hsingle j hj).2, hae_k]
    with ω hts hk
  have hsum_k : ∀ k : ℕ, ∑ j ∈ s, P[term k j | m j] ω ≤ (M / 2 * lam ^ 2) * (lam * Γ) ^ k := by
    intro k
    have hfac : (Nat.factorial (k + 2) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    calc ∑ j ∈ s, P[term k j | m j] ω
        = ∑ j ∈ s, c k * P[fun ω' => Y j ω' ^ (k + 2) | m j] ω :=
          Finset.sum_congr rfl fun j hj => ((hk k).1 j hj).2
      _ = c k * ∑ j ∈ s, P[fun ω' => Y j ω' ^ (k + 2) | m j] ω := (Finset.mul_sum _ _ _).symm
      _ ≤ c k * ((Nat.factorial (k + 2) : ℝ) * Γ ^ k * M / 2) :=
          mul_le_mul_of_nonneg_left (hk k).2 (div_nonneg (pow_nonneg hlam _) (Nat.cast_nonneg _))
      _ = (M / 2 * lam ^ 2) * (lam * Γ) ^ k := by
          dsimp only [c]
          field_simp
          rw [mul_pow, pow_add]
          ring
  have hgeo := (hasSum_geometric_of_lt_one (mul_nonneg hlam hΓ.le) hlamΓ).mul_left
    (M / 2 * lam ^ 2)
  have hsumm_j : ∀ j ∈ s, Summable fun k : ℕ => P[term k j | m j] ω := fun j hj =>
    Summable.of_nonneg_of_le (fun k => ((hk k).1 j hj).1)
      (fun k => (Finset.single_le_sum (fun i hi => ((hk k).1 i hi).1) hj).trans (hsum_k k))
      hgeo.summable
  calc ∑ j ∈ s, P[fun ω' => exp (lam * Y j ω') - 1 - lam * Y j ω' | m j] ω
      = ∑ j ∈ s, ∑' k : ℕ, P[term k j | m j] ω := Finset.sum_congr rfl fun j hj => hts j hj
    _ = ∑' k : ℕ, ∑ j ∈ s, P[term k j | m j] ω := (Summable.tsum_finsetSum hsumm_j).symm
    _ ≤ ∑' k : ℕ, (M / 2 * lam ^ 2) * (lam * Γ) ^ k :=
        (Summable.of_nonneg_of_le (fun k => Finset.sum_nonneg fun j hj => ((hk k).1 j hj).1)
          hsum_k hgeo.summable).tsum_le_tsum hsum_k hgeo.summable
    _ = (M / 2) * (lam ^ 2 / (1 - lam * Γ)) := by
        rw [hgeo.tsum_eq]
        ring

end PinelisInternal

/-- **Pinelis (1994), Theorem 3.3** (p. 1686, with corrected Bernstein denominator
`B² + Γ r + B √(B² + 2 Γ r)`, [Pinelis1999], p. 2119): for a martingale `M` with `M 0 = 0` a.s.
in a `(2, D)`-smooth Banach space, if for every `m ≥ 2` the conditional moments satisfy
`∑_{j < n} 𝔼[‖d_{j+1}‖^m | ℱ_j] ≤ (m!/2) Γ^{m-2} b^2` a.s. (`Γ > 0`, `b > 0`, `B := D * b`), then
`P(sup_{k ≤ n} ‖M_k‖ ≥ r) ≤ 2 exp (-r^2 / (B^2 + Γ r + B √(B^2 + 2 Γ r)))`.

The 1994 print text omits the `+ Γ r` term, writing `B² + B √(B² + 2 Γ r)` instead of
`B² + Γ r + B √(B² + 2 Γ r)`, which arises from minimizing `(3.2)` over `λ ∈ [0, 1 / Γ)`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_bernstein {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ)
    {Γ b r : ℝ} (hΓ : 0 < Γ) (hb : 0 < b) (hr : 0 ≤ r)
    (hint_m : ∀ m : ℕ, 2 ≤ m → ∀ j < n, Integrable (fun ω => ‖M (j + 1) ω - M j ω‖ ^ m) P)
    (hmom : ∀ m : ℕ, 2 ≤ m → ∀ᵐ ω ∂P,
      ∑ j ∈ Finset.range n, P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ m | ℱ j] ω ≤
        (Nat.factorial m : ℝ) * Γ ^ (m - 2) * b ^ 2 / 2) :
    let B := D * b
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤
      2 * exp (-(r ^ 2 / (B ^ 2 + Γ * r + B * √(B ^ 2 + 2 * Γ * r)))) := by
  intro B
  have hB_pos : 0 < B := mul_pos hD.1 hb
  obtain ⟨hlam_nn, hlamΓ, hopt⟩ := pinelis_bernstein_min_eq hB_pos hΓ hr
  set lam := (√(B ^ 2 + 2 * Γ * r) - B) / (Γ * √(B ^ 2 + 2 * Γ * r))
  obtain ⟨hexp', hsum_cond⟩ := sum_condExp_exp_sub_one_sub_le_of_moments (Finset.range n)
    (fun j => ℱ j) (fun j _ => ℱ.le j) (fun _ _ _ => norm_nonneg _) hΓ hlam_nn hlamΓ
    (fun m hm j hj => hint_m m hm j (Finset.mem_range.mp hj)) hmom
  have hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P :=
    fun j hj => hexp' j (Finset.mem_range.mpr hj)
  have hC : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω ≤
      B ^ 2 * lam ^ 2 / (2 * (1 - lam * Γ)) :=
    hsum_cond.mono fun ω hω => by
      rw [← Finset.mul_sum]
      calc D ^ 2 * ∑ j ∈ Finset.range n, P[fun ω' => exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 -
            lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω
          ≤ D ^ 2 * (b ^ 2 / 2 * (lam ^ 2 / (1 - lam * Γ))) :=
            mul_le_mul_of_nonneg_left hω (sq_nonneg D)
        _ = B ^ 2 * lam ^ 2 / (2 * (1 - lam * Γ)) := by dsimp only [B]; field_simp
  have htail := hD.measureReal_sup_norm_ge_le_exp hM hM0 n hlam_nn hr hexp hC
  rw [hopt] at htail
  exact htail

/-- **Pinelis (1994), Theorem 3.4 `(3.4)`** (p. 1686, Bennett inequality):
for a martingale `M` with `M 0 = 0` a.s. in a `(2, D)`-smooth Banach space, if `‖d_{j+1}‖ ≤ a` a.s.
for `j < n` and `∑_{j < n} 𝔼[‖d_{j+1}‖² | ℱ_j] ≤ b²` a.s. (`a > 0`, `b > 0`, `B := D * b`), then
`P(sup_{k ≤ n} ‖M_k‖ ≥ r) ≤ 2 exp (r / a - (r / a + B² / a²) log (1 + r a / B²))`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_bennett {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 ≤ r)
    (hda : ∀ j < n, ∀ᵐ ω ∂P, ‖M (j + 1) ω - M j ω‖ ≤ a)
    (hsum : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n,
      P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω ≤ b ^ 2) :
    let B := D * b
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤
      2 * exp (r / a - (r / a + B ^ 2 / a ^ 2) * Real.log (1 + r * a / B ^ 2)) := by
  intro B
  have hD_pos : 0 < D := hD.1
  have hB_pos : 0 < B := mul_pos hD_pos hb
  obtain ⟨hlam_nn, hopt⟩ := pinelis_bennett_min_eq ha hB_pos hr
  set lam := (1 / a) * Real.log (1 + r * a / B ^ 2)
  set c := (exp (lam * a) - 1 - lam * a) / a ^ 2
  have hc0 : 0 ≤ c := div_nonneg (by linarith [Real.add_one_le_exp (lam * a)]) (sq_nonneg a)
  have hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P :=
    fun j hj => integrable_exp_mul_norm_of_le
      ((hM.integrable (j + 1)).sub (hM.integrable j)).aestronglyMeasurable hlam_nn (hda j hj)
  have hcond_j : ∀ j < n, P[fun ω' => exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 -
      lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ≤ᵐ[P]
        fun ω => c * P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω := fun j hj => by
    let d := fun ω => M (j + 1) ω - M j ω
    have hd_int : Integrable d P := (hM.integrable (j + 1)).sub (hM.integrable j)
    have hsq_int : Integrable (fun ω => ‖d ω‖ ^ 2) P := by
      refine (integrable_const (a ^ 2)).mono'
        ((continuous_norm.pow 2).comp_aestronglyMeasurable hd_int.aestronglyMeasurable) ?_
      filter_upwards [hda j hj] with ω hω
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hphi_int : Integrable (fun ω => exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖) P :=
      ((hexp j hj).sub (integrable_const 1)).sub (hd_int.norm.const_mul lam)
    have hpt : ∀ᵐ ω ∂P, exp (lam * ‖d ω‖) - 1 - lam * ‖d ω‖ ≤ c * ‖d ω‖ ^ 2 := by
      filter_upwards [hda j hj] with ω hω
      exact exp_sub_one_sub_le_sq ha (norm_nonneg _) hω hlam_nn
    have hmono := condExp_mono (m := ℱ j) hphi_int (hsq_int.const_mul c) hpt
    have hsm := condExp_smul (m₀ := mΩ) (μ := P) c (fun ω => ‖d ω‖ ^ 2) (ℱ j)
    filter_upwards [hmono, hsm] with ω h1 h2
    exact h1.trans_eq h2
  have hae_cond : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n,
      P[fun ω' => exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 -
          lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω ≤
        c * P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω :=
    (ae_ball_iff (Finset.finite_toSet _).countable).mpr fun j hj =>
      hcond_j j (Finset.mem_range.mp hj)
  have hC : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
      exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω ≤
      (exp (lam * a) - 1 - lam * a) * (B ^ 2 / a ^ 2) := by
    filter_upwards [hae_cond, hsum] with ω hc hs
    calc ∑ j ∈ Finset.range n, D ^ 2 * P[fun ω' =>
          exp (lam * ‖M (j + 1) ω' - M j ω'‖) - 1 - lam * ‖M (j + 1) ω' - M j ω'‖ | ℱ j] ω
        ≤ ∑ j ∈ Finset.range n, (D ^ 2 * c) * P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω :=
          Finset.sum_le_sum fun j hj => by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hc j hj) (sq_nonneg D)
      _ = (D ^ 2 * c) * ∑ j ∈ Finset.range n,
            P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω := (Finset.mul_sum _ _ _).symm
      _ ≤ (D ^ 2 * c) * b ^ 2 := mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg D) hc0)
      _ = (exp (lam * a) - 1 - lam * a) * (B ^ 2 / a ^ 2) := by dsimp only [c, B]; ring
  have htail := hD.measureReal_sup_norm_ge_le_exp hM hM0 n hlam_nn hr hexp hC
  rw [hopt] at htail
  exact htail

/-- **Pinelis (1994), Theorem 3.4 `(3.5)`** (pp. 1686–1687, power-form Bennett inequality for
`r > 0`). -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_bennett_pow {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {a b r : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (hda : ∀ j < n, ∀ᵐ ω ∂P, ‖M (j + 1) ω - M j ω‖ ≤ a)
    (hsum : ∀ᵐ ω ∂P, ∑ j ∈ Finset.range n,
      P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ 2 | ℱ j] ω ≤ b ^ 2) :
    let B := D * b
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤ 2 * (exp 1 * B ^ 2 / (r * a)) ^ (r / a) := by
  intro B
  have hD_pos : 0 < D := hD.1
  have hB_pos : 0 < B := mul_pos hD_pos hb
  exact (hD.measureReal_sup_norm_ge_le_bennett hM hM0 n ha hb hr.le hda hsum).trans
    (mul_le_mul_of_nonneg_left (pinelis_bennett_le_pow ha hB_pos hr) zero_le_two)

/-- **Pinelis (1994), Theorem 3.5** (p. 1687, martingale Hoeffding / Azuma inequality):
for a martingale `M` with `M 0 = 0` a.s. in a `(2, D)`-smooth Banach space, if `‖d_{j+1}‖ ≤ c_j`
a.s. for each `j < n` and `0 ≤ r`, then
`P(sup_{k ≤ n} ‖M_k‖ ≥ r) ≤ 2 exp (-r² / (2 D² ∑_{j < n} c_j²))`. -/
theorem IsTwoSmooth.measureReal_sup_norm_ge_le_hoeffding {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D : ℝ} (hD : IsTwoSmooth E D) {ℱ : Filtration ℕ mΩ} {M : ℕ → Ω → E}
    (hM : Martingale M ℱ P) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (n : ℕ) {c : ℕ → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (hdc : ∀ j < n, ∀ᵐ ω ∂P, ‖M (j + 1) ω - M j ω‖ ≤ c j) :
    P.real {ω | ∃ k ≤ n, r ≤ ‖M k ω‖} ≤
      2 * exp (-(r ^ 2 / (2 * D ^ 2 * ∑ j ∈ Finset.range n, c j ^ 2))) := by
  set S := ∑ j ∈ Finset.range n, c j ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hS0 with hS_eq | hS_pos
  · simpa [← hS_eq] using measureReal_le_one.trans (by norm_num : (1 : ℝ) ≤ 2 * exp 0)
  have hD_pos : 0 < D := hD.1
  set lam := r / (D ^ 2 * S)
  have hlam : 0 ≤ lam := div_nonneg hr (mul_nonneg (sq_nonneg D) hS0)
  let e : ℕ → Ω → ℝ := fun j _ => cosh (lam * D * c j) - 1
  have he_sm : ∀ j < n, StronglyMeasurable[ℱ j] (e j) := fun _ _ => stronglyMeasurable_const
  have he_nn : ∀ j < n, ∀ᵐ ω ∂P, 0 ≤ e j ω := fun j _ =>
    Filter.Eventually.of_forall fun _ => by linarith [Real.one_le_cosh (lam * D * c j)]
  have hexp : ∀ j < n, Integrable (fun ω => exp (lam * ‖M (j + 1) ω - M j ω‖)) P :=
    fun j hj => integrable_exp_mul_norm_of_le
      ((hM.integrable (j + 1)).sub (hM.integrable j)).aestronglyMeasurable hlam (hdc j hj)
  have hK : ∀ᵐ ω ∂P, ∏ j ∈ Finset.range n, (1 + e j ω) ≤ exp (lam ^ 2 * D ^ 2 * S / 2) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    calc ∏ j ∈ Finset.range n, (1 + e j ω)
        = ∏ j ∈ Finset.range n, cosh (lam * D * c j) :=
          Finset.prod_congr rfl fun j _ => by dsimp only [e]; ring
      _ ≤ ∏ j ∈ Finset.range n, exp ((lam * D * c j) ^ 2 / 2) :=
          Finset.prod_le_prod₀ (fun j _ => (Real.cosh_pos _).le)
            fun j _ => Real.cosh_le_exp_half_sq _
      _ = exp (∑ j ∈ Finset.range n, (lam * D * c j) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = exp (lam ^ 2 * D ^ 2 * S / 2) := by
          congr 1
          dsimp only [S]
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
  have hstep : ∀ j < n, ∀ (x : Ω → E) (s : Set Ω),
      StronglyMeasurable[ℱ j] x → MeasurableSet[ℱ j] s →
      Integrable (fun ω => cosh (lam * ‖x ω‖)) P →
      Integrable (fun ω =>
        cosh (lam * ‖x ω‖) * exp (lam * ‖s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖)) P →
      P[fun ω => cosh (lam * ‖x ω + s.indicator (fun ω' => M (j + 1) ω' - M j ω') ω‖) | ℱ j] ≤ᵐ[P]
        fun ω => (1 + e j ω) * cosh (lam * ‖x ω‖) := by
    intro j hj x s hx hs hcx _
    let d := fun ω => M (j + 1) ω - M j ω
    have hind_int : Integrable (s.indicator d) P :=
      ((hM.integrable (j + 1)).sub (hM.integrable j)).indicator (ℱ.le j s hs)
    have hind_cond := condExp_indicator_martingale_diff_eq_zero hM j hs
    have hind_c : ∀ᵐ ω ∂P, ‖s.indicator d ω‖ ≤ c j := by
      filter_upwards [hdc j hj] with ω hω
      exact (norm_indicator_le_norm_self d ω).trans hω
    have hch := hD.condExp_cosh_norm_add_le_cosh hlam hx hind_int hind_cond hind_c hcx
    simpa [e] using hch
  have htail := stopped_cosh_maximal_le hM hM0 n hlam hr he_sm he_nn hK hexp hstep
  have hexp_eq : -lam * r + lam ^ 2 * D ^ 2 * S / 2 = -(r ^ 2 / (2 * D ^ 2 * S)) := by
    dsimp only [lam]
    field_simp [hD_pos.ne', hS_pos.ne']
    ring
  rwa [mul_assoc, ← Real.exp_add, hexp_eq] at htail

/-! ### Counterexample to the omitted `+ Γ r` term in printed Theorem 3.3 -/

private noncomputable def discrete3Measure (w : Fin 3 → ℝ) : Measure (Fin 3) :=
  Measure.sum fun i : Fin 3 => ENNReal.ofReal (w i) • Measure.dirac i

private lemma discrete3Measure_isProbability (w : Fin 3 → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin 3, w i = 1) :
    IsProbabilityMeasure (discrete3Measure w) := by
  refine ⟨?_⟩
  simp only [discrete3Measure, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i), hw1, ENNReal.ofReal_one]

private lemma discrete3Measure_real_singleton (w : Fin 3 → ℝ) (hw0 : ∀ i, 0 ≤ w i) (i : Fin 3) :
    (discrete3Measure w).real {i} = w i := by
  rw [measureReal_def, discrete3Measure, Measure.sum_apply _ (measurableSet_singleton i),
    tsum_fintype]
  have hsum : ∑ j : Fin 3, (ENNReal.ofReal (w j) • Measure.dirac j) {i} = ENNReal.ofReal (w i) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, ENNReal.toReal_ofReal (hw0 i)]

private def discrete3Filtration : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3)) where
  seq k := if k = 0 then ⊥ else ⊤
  mono' i j hij := by
    dsimp only
    split_ifs <;> [exact le_rfl; exact bot_le; omega; exact le_rfl]
  le' _ := by split_ifs <;> [exact bot_le; exact le_top]

private lemma discrete3Measure_martingale (w X : Fin 3 → ℝ) (hw0 : ∀ i, 0 ≤ w i)
    (hw1 : ∑ i : Fin 3, w i = 1) (hEX : ∑ i : Fin 3, w i * X i = 0) :
    Martingale (fun k ω => if k = 0 then (0 : ℝ) else X ω)
      discrete3Filtration (discrete3Measure w) := by
  let P := discrete3Measure w
  have : IsProbabilityMeasure P := discrete3Measure_isProbability w hw0 hw1
  let M : ℕ → Fin 3 → ℝ := fun k ω => if k = 0 then 0 else X ω
  have hadapt : StronglyAdapted discrete3Filtration M := fun k => by
    rcases k with _ | k
    · simpa [M] using stronglyMeasurable_const
    · change StronglyMeasurable[if k + 1 = 0 then ⊥ else ⊤]
        (fun ω => if k + 1 = 0 then 0 else X ω)
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      exact Measurable.stronglyMeasurable (fun _ _ => trivial)
  refine ⟨hadapt, fun {i j} hij => ?_⟩
  rcases eq_or_ne i 0 with rfl | hi
  · rcases eq_or_ne j 0 with rfl | hj
    · exact Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (discrete3Filtration.le 0) (hadapt 0)
          (Integrable.of_finite (μ := P)))
    · have hMj : (fun ω => if j = 0 then (0 : ℝ) else X ω) = X := funext fun ω => by simp [hj]
      have hM0 : (fun ω => if (0 : ℕ) = 0 then (0 : ℝ) else X ω) = 0 := funext fun _ => by simp
      have hint : ∫ ω, X ω ∂P = 0 := by
        rw [integral_fintype (Integrable.of_finite (μ := P))]
        simp only [smul_eq_mul, P, discrete3Measure_real_singleton w hw0, hEX]
      change P[fun ω => if j = 0 then (0 : ℝ) else X ω | discrete3Filtration 0] =ᵐ[P]
        fun ω => if (0 : ℕ) = 0 then (0 : ℝ) else X ω
      rw [hMj, hM0]
      simp only [discrete3Filtration, ↓reduceIte, condExp_bot, hint]
      exact Filter.Eventually.of_forall fun _ => rfl
  · have hj : j ≠ 0 := by omega
    have heq : (fun ω => if j = 0 then (0 : ℝ) else X ω) = M i :=
      funext fun ω => by simp [M, hi, hj]
    rw [heq]
    exact Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (discrete3Filtration.le i) (hadapt i)
        (Integrable.of_finite (μ := P)))

private lemma counterexample_pow_le_fact (m : ℕ) (hm : 2 ≤ m) :
    (10 : ℝ) ^ m ≤ 3000 * (Nat.factorial m : ℝ) := by
  rcases lt_or_ge m 10 with hm10 | hm10
  · interval_cases m <;> norm_num [Nat.factorial]
  · induction m, hm10 using Nat.le_induction with
    | base => norm_num [Nat.factorial]
    | succ k hk ih =>
      have hk' : (10 : ℝ) ≤ k := by simpa using (Nat.cast_le (α := ℝ)).mpr hk
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      nlinarith [ih (by omega), show (0 : ℝ) ≤ (Nat.factorial k : ℝ) by positivity]

private lemma discrete3_bernstein_counterexample_prob_lt :
    2 * exp (-((10 : ℝ) ^ 2 / (2 + √2 * √(2 + 2 * 1 * 10)))) < (1 / 3000 : ℝ) := by
  have h22 : (2 + 2 * 1 * 10 : ℝ) = 22 := by norm_num
  have hsq : √2 * √(2 + 2 * 1 * 10) < 7 := by
    rw [h22]
    have hs1 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : √22 ^ 2 = 22 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2, Real.sqrt_nonneg 22,
      show (√2 * √22) ^ 2 = 44 by linear_combination 22 * hs1 + √2 ^ 2 * hs2]
  have hden_pos : 0 < 2 + √2 * √(2 + 2 * 1 * 10) := by positivity
  have hexp11 : 11 < (10 : ℝ) ^ 2 / (2 + √2 * √(2 + 2 * 1 * 10)) := by
    rw [lt_div_iff₀ hden_pos]; linarith
  have he52 : (5 / 2 : ℝ) ≤ exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs; exact hs
  have he11 : (6000 : ℝ) < exp 11 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) he52 11
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_one] at hp
    linarith [show (6000 : ℝ) < (5 / 2 : ℝ) ^ 11 by norm_num]
  have hlt_exp : (6000 : ℝ) < exp ((10 : ℝ) ^ 2 / (2 + √2 * √(2 + 2 * 1 * 10))) :=
    he11.trans (Real.exp_lt_exp.mpr hexp11)
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (exp_pos _) (by norm_num)]
  linarith

private example :
    ∃ (P : Measure (Fin 3)) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 3)))
      (M : ℕ → Fin 3 → ℝ),
      Martingale M ℱ P ∧ (∀ᵐ ω ∂P, M 0 ω = 0) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ᵐ ω ∂P,
        ∑ j ∈ Finset.range 1, P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ m | ℱ j] ω ≤
          (Nat.factorial m : ℝ) * (1 : ℝ) ^ (m - 2) * (√2) ^ 2 / 2) ∧
      P.real {ω | ∃ k ≤ 1, (10 : ℝ) ≤ ‖M k ω‖} = 1 / 3000 ∧
      2 * exp (-((10 : ℝ) ^ 2 / (2 + √2 * √(2 + 2 * 1 * 10)))) <
        P.real {ω | ∃ k ≤ 1, (10 : ℝ) ≤ ‖M k ω‖} := by
  let w : Fin 3 → ℝ := ![1 / 6000, 1 - 1 / 3000, 1 / 6000]
  let X : Fin 3 → ℝ := ![(-10 : ℝ), 0, 10]
  have hw0 : ∀ i, 0 ≤ w i := fun i => by fin_cases i <;> norm_num [w]
  have hw1 : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]; norm_num
  have hEX : ∑ i : Fin 3, w i * X i = 0 := by simp [w, X, Fin.sum_univ_three]
  let P := discrete3Measure w
  have : IsProbabilityMeasure P := discrete3Measure_isProbability w hw0 hw1
  let M : ℕ → Fin 3 → ℝ := fun k ω => if k = 0 then 0 else X ω
  have hM : Martingale M discrete3Filtration P := discrete3Measure_martingale w X hw0 hw1 hEX
  have hmom : ∀ m : ℕ, 2 ≤ m → ∀ᵐ ω ∂P,
      ∑ j ∈ Finset.range 1, P[fun ω' => ‖M (j + 1) ω' - M j ω'‖ ^ m | discrete3Filtration j] ω ≤
        (Nat.factorial m : ℝ) * (1 : ℝ) ^ (m - 2) * (√2) ^ 2 / 2 := fun m hm => by
    have hpow := counterexample_pow_le_fact m hm
    have hint : ∫ ω, ‖M 1 ω - M 0 ω‖ ^ m ∂P = (10 : ℝ) ^ m / 3000 := by
      rw [integral_fintype Integrable.of_finite, Fin.sum_univ_three]
      have hp0 : P.real {0} = 1 / 6000 := discrete3Measure_real_singleton w hw0 0
      have hp1 : P.real {1} = 1 - 1 / 3000 := discrete3Measure_real_singleton w hw0 1
      have hp2 : P.real {2} = 1 / 6000 := discrete3Measure_real_singleton w hw0 2
      have hv0 : X 0 = -10 := rfl
      have hv1 : X 1 = 0 := rfl
      have hv2 : X 2 = 10 := rfl
      dsimp only [M]
      simp only [smul_eq_mul, Nat.one_ne_zero, ↓reduceIte, sub_zero, Real.norm_eq_abs, hp0, hp1,
        hp2, hv0, hv1, hv2, abs_neg, abs_zero]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 10), zero_pow (by omega)]
      ring
    simp only [Finset.range_one, Finset.sum_singleton, discrete3Filtration, ↓reduceIte, condExp_bot,
      hint, one_pow, mul_one, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact Filter.Eventually.of_forall fun _ => by linarith
  have hprob : P.real {ω | ∃ k ≤ 1, (10 : ℝ) ≤ ‖M k ω‖} = 1 / 3000 := by
    have hset : {ω | ∃ k ≤ 1, (10 : ℝ) ≤ ‖M k ω‖} = ({0} : Set (Fin 3)) ∪ {2} := by
      ext ω; fin_cases ω <;> simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
      · refine iff_of_true ⟨1, le_rfl, by simp [M, X]⟩ (Or.inl rfl)
      · refine iff_of_false ?_ (by simp)
        rintro ⟨k, hk, h⟩; interval_cases k <;> simp [M, X] at h <;> norm_num at h
      · refine iff_of_true ⟨1, le_rfl, by simp [M, X]⟩ (Or.inr rfl)
    rw [hset, measureReal_union (by simp) (measurableSet_singleton 2),
      discrete3Measure_real_singleton w hw0 0, discrete3Measure_real_singleton w hw0 2]
    norm_num [w]
  refine ⟨P, inferInstance, discrete3Filtration, M, hM,
    Filter.Eventually.of_forall fun _ => rfl, hmom, hprob, ?_⟩
  rw [hprob]
  exact discrete3_bernstein_counterexample_prob_lt

end Cslib.ForMathlib.Probability
