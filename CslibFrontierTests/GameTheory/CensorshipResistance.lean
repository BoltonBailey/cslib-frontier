/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

public import CslibFrontier.GameTheory.Security.CensorshipResistance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checked instances and boundary witnesses for Red–Blue censorship resistance

Concrete non-vacuous checks for `CslibFrontier.GameTheory.Security.CensorshipResistance`:

1. **Heterogeneous 2-node Red–Blue network (§25.4.1, p. 640):** nodes with preferences
   `r = ![1/5, 4/5]`, capacity `T = 100`, systemwide ratio `r_s = 1/2`, and censor `r_c = 19/20`.
   * Node `0` strictly prefers discretionary storage (`U_0(20, 80) = 100 > 91 = U_0(50, 50)`) and
     faces an active censor (`U_0(19/20, 1/20) = 7/16 < 1/2`), strictly increasing defense effort
     under discretionary storage and giving strict aggregate advantage in Eq. (25.11).
2. **Pro-censor blue-loving node (§25.4.2, p. 642):** with `r_s = 1/2`, `r_c = 0`, a blue-loving
   node `r_i = 1/5` strictly gains from censorship (`U_i(0, 1) = 24/25 > 91/100 = U_i(1/2, 1/2)`),
   so the raw unconstrained fraction of Eq. (25.9) is positive (`> T`), yet `t = 0` uniquely
   maximizes utility on `[0, T]` (`randomDefenseBudget = 0`).
3. **Boundary counterexamples to the p. 643 homogeneity-only equality remark:**
   * **Both clamped at zero:** `r_i = 1/2`, `r_s = 1/4`, `r_c = 3/4` (`r_i ≠ r_s`, yet
     `U_i(r_c, b_c) = 15/16 ≥ 1/2`, so `t_d = t_s = 0`).
   * **Maximally opposed censor (`u_c = 0`) with interior `r_s`:** `r_i = 0`, `r_s = 1/2`,
     `r_c = 1` (`r_i ≠ r_s`, yet `t_d = t_s = T / 2 > 0`).
   * **Maximally opposed censor (`u_c = 0`) with `r_s = r_c`:** `r_i = 0`, `r_s = 1`, `r_c = 1`
     gives `t_s = 0 < T / 2 = t_d`.
4. **Nonlinear concave survival probability witness:** `P(t) = 2(t/T) - (t/T)^2` on `[0, 1]`
   (`P(0) = 0`, concave, strictly increasing on `[0, 1]`), verifying
   `defense_le_of_isMaxOn_censorshipUtility` directly beyond linear survival.
-/

public section

namespace CslibFrontierTests.GameTheory.CensorshipResistance

open Cslib.GameTheory Finset

/-! ### 1. Red–Blue network and strict aggregate censorship-cost advantage -/

/-- Two-node heterogeneous network (`r = ![1/5, 4/5]`, `r_s = 1/2`, `r_c = 19/20`, `T = 100`):
discretionary storage gives node `0` strictly higher standalone utility (Eq. (25.3)) and strictly
larger optimal defense budget than random storage, yielding strict aggregate inequality in
Eq. (25.11). -/
theorem twoNode_discretionary_strict_advantage :
    let T : Fin 2 → ℝ := fun _ => 100
    let r : Fin 2 → ℝ := ![1 / 5, 4 / 5]
    let r_s : ℝ := 1 / 2
    let r_c : ℝ := 19 / 20
    redBlueUtility (r 0) (r_s * T 0) ((1 - r_s) * T 0) = 91 ∧
    redBlueUtility (r 0) (r 0 * T 0) ((1 - r 0) * T 0) = 100 ∧
    discretionaryDefenseBudget (T 0) (r 0) r_c = 100 / 9 ∧
    randomDefenseBudget (T 0) (r 0) r_s r_c = 100 / 27 ∧
    IsMaxOn (censorshipUtility (linearSurvival (T 0)) (T 0) (r 0) (r 0) r_c)
      (Set.Icc 0 (T 0)) (100 / 9) ∧
    randomDefenseBudget (T 0) (r 0) r_s r_c < discretionaryDefenseBudget (T 0) (r 0) r_c ∧
    ∑ i ∈ (univ : Finset (Fin 2)), randomDefenseBudget (T i) (r i) r_s r_c <
      ∑ i ∈ (univ : Finset (Fin 2)), discretionaryDefenseBudget (T i) (r i) r_c := by
  intro T r r_s r_c
  have hU0_rand : redBlueUtility (r 0) (r_s * T 0) ((1 - r_s) * T 0) = 91 := by
    rw [redBlueUtility_scale _ _ _ _ (by ring)]
    norm_num [T, r, r_s]
  have hU0_disc : redBlueUtility (r 0) (r 0 * T 0) ((1 - r 0) * T 0) = 100 := by
    rw [redBlueUtility_scale _ _ _ _ (by ring)]
    norm_num [T, r]
  have huC0 : redBlueUtility (r 0) r_c (1 - r_c) = 7 / 16 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]
    norm_num [r, r_c]
  have huS0 : redBlueUtility (r 0) r_s (1 - r_s) = 91 / 100 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]
    norm_num [r, r_s]
  have htd0 : discretionaryDefenseBudget (T 0) (r 0) r_c = 100 / 9 := by
    simp only [discretionaryDefenseBudget, linearDefenseBudget, redBlueUtility_self, huC0]
    norm_num [T]
  have hts0 : randomDefenseBudget (T 0) (r 0) r_s r_c = 100 / 27 := by
    simp only [randomDefenseBudget, linearDefenseBudget, huS0, huC0]
    norm_num [T]
  have hmax0 : IsMaxOn (censorshipUtility (linearSurvival (T 0)) (T 0) (r 0) (r 0) r_c)
      (Set.Icc 0 (T 0)) (100 / 9) := by
    rw [← htd0]
    exact isMaxOn_censorshipUtility_linear (by norm_num [T]) (by rw [huC0]; norm_num)
  have hlt0 : randomDefenseBudget (T 0) (r 0) r_s r_c <
      discretionaryDefenseBudget (T 0) (r 0) r_c := by
    rw [randomDefenseBudget_lt_discretionaryDefenseBudget_iff (by norm_num [T])
      (by norm_num [r]) (by norm_num [r]) (by norm_num [r_s]) (by norm_num [r_s])
      (by norm_num [r_c]) (by norm_num [r_c]), huC0]
    refine ⟨by norm_num, by norm_num [r, r_s], Or.inl (by norm_num)⟩
  have hsum : ∑ i ∈ (univ : Finset (Fin 2)), randomDefenseBudget (T i) (r i) r_s r_c <
      ∑ i ∈ (univ : Finset (Fin 2)), discretionaryDefenseBudget (T i) (r i) r_c :=
    sum_randomDefenseBudget_lt_sum_discretionaryDefenseBudget univ T r r_s r_c
      (fun i _ => by fin_cases i <;> norm_num [T])
      (fun i _ => by fin_cases i <;> norm_num [r])
      (fun i _ => by fin_cases i <;> norm_num [r])
      (by norm_num [r_s]) (by norm_num [r_s]) (by norm_num [r_c]) (by norm_num [r_c])
      (i₀ := 0) (mem_univ 0) (by norm_num [T]) (by norm_num [r, r_s])
      (by rw [huC0]; norm_num) (Or.inl (by rw [huC0]; norm_num))
  exact ⟨hU0_rand, hU0_disc, htd0, hts0, hmax0, hlt0, hsum⟩

/-! ### 2. Pro-censor blue-loving node (Eq. (25.9) sign subtlety, p. 642) -/

/-- A blue-loving node (`r_i = 1/5`) in a `50/50` network (`r_s = 1/2`) attacked by an all-blue
censor (`r_c = 0`) gains utility from censorship (`24/25 > 91/100`). Although the unconstrained
fraction in Eq. (25.9) is positive (`> T`), `t = 0` is the unique maximizer on `[0, T]`. -/
theorem proCensor_node_chooses_zero_despite_pos_raw_ratio :
    let T : ℝ := 10
    let r_i : ℝ := 1 / 5
    let r_s : ℝ := 1 / 2
    let r_c : ℝ := 0
    let uS := redBlueUtility r_i r_s (1 - r_s)
    let uC := redBlueUtility r_i r_c (1 - r_c)
    uS < uC ∧
    T < (T / 2) * ((2 * uC - uS) / (uC - uS)) ∧
    randomDefenseBudget T r_i r_s r_c = 0 ∧
    (∀ t ∈ Set.Icc 0 T,
      IsMaxOn (censorshipUtility (linearSurvival T) T r_i r_s r_c) (Set.Icc 0 T) t → t = 0) := by
  intro T r_i r_s r_c uS uC
  have huS : uS = 91 / 100 := by
    simp only [uS]; rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num [r_i, r_s]
  have huC : uC = 24 / 25 := by
    simp only [uC]; rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num [r_i, r_c]
  have hbudget : randomDefenseBudget T r_i r_s r_c = 0 := by
    simp only [randomDefenseBudget, linearDefenseBudget]
    change (if 2 * uC < uS then _ else 0) = 0
    rw [huS, huC]
    norm_num
  refine ⟨by rw [huS, huC]; norm_num, by rw [huS, huC]; norm_num [T], hbudget,
    fun t ht hmax => ?_⟩
  rw [eq_linearDefenseBudget_of_isMaxOn (by norm_num [T])
    (by change 0 ≤ uC; rw [huC]; norm_num)
    (Or.inr (by change 0 < uC; rw [huC]; norm_num)) ht hmax]
  exact hbudget

/-! ### 3. Boundary counterexamples to the p. 643 homogeneity-only equality claim -/

/-- **Boundary witness A (both clamped at `0`)**: `r_i = 1/2 ≠ 1/4 = r_s`, with mild censor
`r_c = 3/4` (`U_i(r_c, b_c) = 15/16 ≥ 1/2`), so `t_d = t_s = 0` despite heterogeneous
preferences. -/
theorem boundary_equal_zero_despite_heterogeneous :
    (1 / 2 : ℝ) ≠ 1 / 4 ∧
    randomDefenseBudget 10 (1 / 2) (1 / 4) (3 / 4) = 0 ∧
    discretionaryDefenseBudget 10 (1 / 2) (3 / 4) = 0 := by
  have huC : redBlueUtility (1 / 2) (3 / 4) (1 - 3 / 4) = 15 / 16 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num
  have huS : redBlueUtility (1 / 2) (1 / 4) (1 - 1 / 4) = 15 / 16 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num
  refine ⟨by norm_num, ?_, ?_⟩
  · simp only [randomDefenseBudget, linearDefenseBudget, huC, huS]
    norm_num
  · simp only [discretionaryDefenseBudget, linearDefenseBudget, redBlueUtility_self, huC]
    norm_num

/-- **Boundary witness B (maximally opposed censor `u_c = 0`)**: `r_i = 0 ≠ 1/2 = r_s`, `r_c = 1`
gives `t_d = t_s = T / 2 > 0` even though `r_i ≠ r_s` and both budgets are strictly positive;
whereas `r_s = 1 = r_c` (`u_s = 0`) gives `t_s = 0 < T / 2 = t_d`. -/
theorem boundary_maximally_opposed_censor :
    (0 : ℝ) ≠ 1 / 2 ∧
    randomDefenseBudget 10 0 (1 / 2) 1 = 5 ∧
    discretionaryDefenseBudget 10 0 1 = 5 ∧
    randomDefenseBudget 10 0 1 1 = 0 ∧
    randomDefenseBudget 10 0 1 1 < discretionaryDefenseBudget 10 0 1 := by
  have huC : redBlueUtility 0 1 (1 - 1) = 0 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num
  have huS_half : redBlueUtility 0 (1 / 2) (1 - 1 / 2) = 3 / 4 := by
    rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · simp only [randomDefenseBudget, linearDefenseBudget, huC, huS_half]; norm_num
  · simp only [discretionaryDefenseBudget, linearDefenseBudget, redBlueUtility_self, huC]; norm_num
  · simp only [randomDefenseBudget, linearDefenseBudget, huC]; norm_num
  · rw [randomDefenseBudget_lt_discretionaryDefenseBudget_iff (by norm_num) le_rfl (by norm_num)
      zero_le_one le_rfl zero_le_one le_rfl, huC]
    exact ⟨by norm_num, by norm_num, Or.inr rfl⟩

/-! ### 4. Nonlinear concave survival curve instantiation -/

/-- Concave strictly increasing nonlinear survival curve `P(t) = 2 t - t²` on `[0, 1]` with
`P(0) = 0` and `P(1) = 1`. -/
def quadSurvival (t : ℝ) : ℝ := 2 * t - t ^ 2

theorem concaveOn_quadSurvival : ConcaveOn ℝ (Set.Icc 0 1) quadSurvival := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [quadSurvival, smul_eq_mul]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

theorem strictMonoOn_quadSurvival : StrictMonoOn quadSurvival (Set.Icc 0 1) := by
  intro x hx y hy hlt
  simp only [quadSurvival]
  have hfactor : (2 * y - y ^ 2) - (2 * x - x ^ 2) = (y - x) * (2 - (x + y)) := by ring
  have hpos : 0 < (y - x) * (2 - (x + y)) :=
    mul_pos (sub_pos.mpr hlt) (by linarith [hx.2, hy.2])
  linarith

/-- Non-vacuous check of `defense_le_of_isMaxOn_censorshipUtility` for nonlinear `quadSurvival`:
any maximizer `t_s` under random storage is at most any maximizer `t_d` under discretionary
storage. -/
theorem quadSurvival_defense_mono {t_s t_d : ℝ}
    (hts_mem : t_s ∈ Set.Icc 0 1) (htd_mem : t_d ∈ Set.Icc 0 1)
    (hts_max : IsMaxOn (censorshipUtility quadSurvival 1 (1 / 5) (1 / 2) (19 / 20))
      (Set.Icc 0 1) t_s)
    (htd_max : IsMaxOn (censorshipUtility quadSurvival 1 (1 / 5) (1 / 5) (19 / 20))
      (Set.Icc 0 1) t_d) :
    t_s ≤ t_d :=
  defense_le_of_isMaxOn_censorshipUtility concaveOn_quadSurvival strictMonoOn_quadSurvival
    (by simp [quadSurvival])
    (redBlueUtility_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (Or.inl (by rw [redBlueUtility_unit _ _ _ (by ring)]; norm_num))
    hts_mem htd_mem hts_max htd_max

end CslibFrontierTests.GameTheory.CensorshipResistance
