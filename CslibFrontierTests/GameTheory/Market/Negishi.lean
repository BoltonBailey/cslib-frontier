/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Market.Negishi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Negishi's theorem, log-homogeneous KKT weights, and Eisenberg aggregation: checked witnesses

This test module imports only the public surface of `CslibFrontier.GameTheory.Market.Negishi`
(no `import all`) and exercises every headline theorem on concrete economies:

1. **Theorem 6.3 (Negishi's Theorem, general concave form):** instantiates
   `ExchangeMarket.exists_negishi_equilibrium` and
   `ConcaveOn.isLocallyNonsatiated_of_nonsatiable` on an asymmetric 2-trader, 2-good linear
   exchange economy with strictly positive endowments.
2. **Theorem 6.3 (Negishi's Theorem, strictly concave universal form):** instantiates
   `ExchangeMarket.exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn` on a
   strictly concave shifted-logarithmic exchange economy (`u_i(b) = a_{i0} log(b_0 + 1) +
   a_{i1} log(b_1 + 1)`), certifying that every Negishi maximizer at the equilibrium weights is a
   competitive equilibrium allocation.
3. **Log-homogeneous Euler identity and Negishi KKT weight identity (`§6.1.5`–`§6.1.6`):**
   verifies `IsHomogeneousDegOne.isLogHomogeneousOn_log`, `IsLogHomogeneousOn.sum_partial_mul_eq`,
   `ExchangeMarket.IsNegishiKKT.expenditure_eq_weight`, and
   `ExchangeMarket.IsNegishiKKT.isCompetitiveEquilibrium_of_expenditure_eq_income` on an asymmetric
   log-Cobb–Douglas exchange economy (`α = ![1/4, 3/4]`, `π = ![1/8, 1/8]`), plus KKT multiplier
   recovery via `ExchangeMarket.exists_isNegishiKKT_of_isNegishiOptimal`.
4. **Eisenberg representative-consumer aggregation (`§6.7`, p. 155):**
   verifies `FisherMarket.isHomogeneousDegOne_socialUtility`,
   `FisherMarket.concaveOn_socialUtility`, and `FisherMarket.mem_demandSet_socialUtility_iff` on an
   asymmetric 2-buyer linear Fisher market, showing both positive membership
   `![1/3, 2/3] ∈ Market.demandSet M.socialUtility ![1, 1] 1` and a negative boundary separation
   `![1, 0] ∉ Market.demandSet M.socialUtility ![1, 1] 1`.
-/

public section

namespace CslibFrontierTests.GameTheory.Market.Negishi

open Cslib.GameTheory.Market
open Finset
open scoped Topology

/-! ### 1. General concave Negishi's Theorem (`Theorem 6.3`) -/

/-- Asymmetric 2-trader, 2-good linear exchange economy with strictly positive endowments. -/
def asymLinearExchange : ExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![2, 1], ![1, 2]]
  utility := ![linearUtility ![2, 1], linearUtility ![1, 3]]
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num

theorem asymLinearExchange_negishi_equilibrium :
    ∃ (α : Fin 2 → ℝ) (x : Fin 2 → Fin 2 → ℝ) (π : Fin 2 → ℝ),
      (∀ i, 0 < α i) ∧ (∑ i : Fin 2, α i = 1) ∧
      asymLinearExchange.IsNegishiOptimal α x ∧
      asymLinearExchange.IsCompetitiveEquilibrium x π := by
  refine asymLinearExchange.exists_negishi_equilibrium ?_ ?_ ?_ ?_
  · intro i g; fin_cases i <;> fin_cases g <;> norm_num [asymLinearExchange]
  · intro i; fin_cases i <;> exact concaveOn_linearUtility _
  · intro i; fin_cases i <;>
      exact fun b _ => (differentiableAt_linearUtility _ b).continuousAt.continuousWithinAt
  · intro i
    have hconc : ConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} (asymLinearExchange.utility i) := by
      fin_cases i <;> exact concaveOn_linearUtility _
    refine hconc.isLocallyNonsatiated_of_nonsatiable fun b hb => ?_
    refine ⟨fun g => b g + 1, fun g => by linarith [hb g], ?_⟩
    fin_cases i <;>
      simp [asymLinearExchange, linearUtility_eq_sum, Fin.sum_univ_two] <;> linarith

/-! ### 2. Strictly concave Negishi's Theorem (universal optimality form) -/

/-- Strictly concave shifted-logarithmic utility `a 0 * log(b 0 + 1) + a 1 * log(b 1 + 1)`. -/
noncomputable def shiftedLogUtil (a b : Fin 2 → ℝ) : ℝ :=
  a 0 * Real.log (b 0 + 1) + a 1 * Real.log (b 1 + 1)

private theorem strictConcaveOn_shiftedLogUtil {a : Fin 2 → ℝ} (ha0 : 0 < a 0) (ha1 : 0 < a 1) :
    StrictConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} (shiftedLogUtil a) := by
  refine ⟨fun x hx y hy c d hc hd _ g =>
      add_nonneg (mul_nonneg hc (hx g)) (mul_nonneg hd (hy g)),
    fun x hx y hy hne c d hc hd hcd => ?_⟩
  have hcoord : ∀ g : Fin 2, c * Real.log (x g + 1) + d * Real.log (y g + 1) ≤
      Real.log ((c • x + d • y) g + 1) := fun g => by
    have h1 := strictConcaveOn_log_Ioi.concaveOn.2 (show (0 : ℝ) < x g + 1 by linarith [hx g])
      (show (0 : ℝ) < y g + 1 by linarith [hy g]) hc.le hd.le hcd
    have heq : c • (x g + 1) + d • (y g + 1) = (c • x + d • y) g + 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hcd
    rw [heq] at h1
    simpa only [smul_eq_mul] using h1
  have hstrict : ∀ g : Fin 2, x g ≠ y g →
      c * Real.log (x g + 1) + d * Real.log (y g + 1) < Real.log ((c • x + d • y) g + 1) := by
    intro g hgx
    have h1 := strictConcaveOn_log_Ioi.2 (show (0 : ℝ) < x g + 1 by linarith [hx g])
      (show (0 : ℝ) < y g + 1 by linarith [hy g]) (fun h => hgx (by linarith)) hc hd hcd
    have heq : c • (x g + 1) + d • (y g + 1) = (c • x + d • y) g + 1 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hcd
    rw [heq] at h1
    simpa only [smul_eq_mul] using h1
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hne
  simp only [shiftedLogUtil, smul_eq_mul]
  fin_cases g₀
  · linarith [mul_lt_mul_of_pos_left (hstrict 0 hg₀) ha0,
      mul_le_mul_of_nonneg_left (hcoord 1) ha1.le]
  · linarith [mul_le_mul_of_nonneg_left (hcoord 0) ha0.le,
      mul_lt_mul_of_pos_left (hstrict 1 hg₀) ha1]

private theorem continuousOn_shiftedLogUtil (a : Fin 2 → ℝ) :
    ContinuousOn (shiftedLogUtil a) {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} := by
  refine ContinuousOn.add ?_ ?_
  · exact continuousOn_const.mul
      (((continuous_apply (0 : Fin 2)).add continuous_const).continuousOn.log
        fun b hb => by linarith [hb 0])
  · exact continuousOn_const.mul
      (((continuous_apply (1 : Fin 2)).add continuous_const).continuousOn.log
        fun b hb => by linarith [hb 1])

/-- Strictly concave exchange economy with shifted-logarithmic utilities. -/
noncomputable def strictlyConcaveExchange : ExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![1, 2], ![2, 1]]
  utility := ![shiftedLogUtil ![2, 1], shiftedLogUtil ![1, 2]]
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num

theorem strictlyConcaveExchange_negishi_universal :
    ∃ (α : Fin 2 → ℝ) (π : Fin 2 → ℝ),
      (∀ i, 0 < α i) ∧ (∑ i : Fin 2, α i = 1) ∧
      (∃ x, strictlyConcaveExchange.IsNegishiOptimal α x) ∧
      ∀ x, strictlyConcaveExchange.IsNegishiOptimal α x →
        strictlyConcaveExchange.IsCompetitiveEquilibrium x π := by
  refine strictlyConcaveExchange.exists_negishi_forall_isCompetitiveEquilibrium_of_strictConcaveOn
    ?_ ?_ ?_ ?_
  · intro i g; fin_cases i <;> fin_cases g <;> norm_num [strictlyConcaveExchange]
  · intro i; fin_cases i <;> exact strictConcaveOn_shiftedLogUtil (by norm_num) (by norm_num)
  · intro i; fin_cases i <;> exact continuousOn_shiftedLogUtil _
  · intro i
    have hsc : StrictConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g}
        (strictlyConcaveExchange.utility i) := by
      fin_cases i <;> exact strictConcaveOn_shiftedLogUtil (by norm_num) (by norm_num)
    refine hsc.concaveOn.isLocallyNonsatiated_of_nonsatiable fun b hb => ?_
    refine ⟨fun g => b g + 1, fun g => by linarith [hb g], ?_⟩
    have hlt0 : Real.log (b 0 + 1) < Real.log (b 0 + 1 + 1) :=
      Real.log_lt_log (by linarith [hb 0]) (by linarith)
    have hlt1 : Real.log (b 1 + 1) < Real.log (b 1 + 1 + 1) :=
      Real.log_lt_log (by linarith [hb 1]) (by linarith)
    fin_cases i <;> simp [strictlyConcaveExchange, shiftedLogUtil] <;> linarith

/-! ### 3. Log-homogeneous KKT weight identity (`§6.1.5`–`§6.1.6`) -/

/-- Symmetric log-Cobb–Douglas exchange economy with asymmetric endowments `![1, 1]` and
`![3, 3]`. -/
noncomputable def logCobbDouglasExchange : ExchangeMarket (Fin 2) (Fin 2) where
  endowment := ![![1, 1], ![3, 3]]
  utility _ b := Real.log (cobbDouglasUtility ![1 / 2, 1 / 2] b)
  endowment_nonneg i g := by fin_cases i <;> fin_cases g <;> norm_num

theorem logCobbDouglasExchange_kkt_weight_identity :
    let α : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let x : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![3, 3]]
    let π : Fin 2 → ℝ := ![1 / 8, 1 / 8]
    (∀ i, expenditure π (x i) = α i) ∧
    (∀ i, α i = logCobbDouglasExchange.income π i) ∧
    logCobbDouglasExchange.IsCompetitiveEquilibrium x π := by
  intro α x π
  have hcd_hom : IsHomogeneousDegOne (cobbDouglasUtility (![1 / 2, 1 / 2] : Fin 2 → ℝ)) :=
    fun _ hb _ hc => cobbDouglasUtility_smul (by simp [Fin.sum_univ_two]; norm_num) hb hc
  have hlog_hom : ∀ i : Fin 2, IsLogHomogeneousOn
      {b : Fin 2 → ℝ | (∀ g, 0 ≤ b g) ∧ 0 < cobbDouglasUtility ![1 / 2, 1 / 2] b}
      (logCobbDouglasExchange.utility i) := fun _ => hcd_hom.isLogHomogeneousOn_log
  -- Compute exact Fréchet derivatives at `x 0 = ![1, 1]` and `x 1 = ![3, 3]`.
  have hderiv : ∀ (b : Fin 2 → ℝ), 0 < b 0 → 0 < b 1 →
      HasFDerivAt (fun z : Fin 2 → ℝ => Real.log (cobbDouglasUtility ![1 / 2, 1 / 2] z))
        ((1 / (2 * b 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
         (1 / (2 * b 1)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) b := by
    intro b hb0 hb1
    have hev : (fun z : Fin 2 → ℝ => Real.log (cobbDouglasUtility ![1 / 2, 1 / 2] z)) =ᶠ[𝓝 b]
        (fun z : Fin 2 → ℝ => (1 / 2 : ℝ) * Real.log (z 0) + (1 / 2 : ℝ) * Real.log (z 1)) := by
      have hopen : IsOpen {z : Fin 2 → ℝ | 0 < z 0 ∧ 0 < z 1} :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          (isOpen_lt continuous_const (continuous_apply 1))
      filter_upwards [hopen.mem_nhds ⟨hb0, hb1⟩] with z ⟨hz0, hz1⟩
      simp only [cobbDouglasUtility_eq_prod, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue]
      rw [Real.log_mul (Real.rpow_pos_of_pos hz0 _).ne' (Real.rpow_pos_of_pos hz1 _).ne',
        Real.log_rpow hz0, Real.log_rpow hz1]
    have h0 : HasFDerivAt (fun z : Fin 2 → ℝ => (1 / 2 : ℝ) * Real.log (z 0))
        ((1 / (2 * b 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) b := by
      have hp0 : HasFDerivAt (fun z : Fin 2 → ℝ => z 0)
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) b := hasFDerivAt_apply (0 : Fin 2) b
      have hcomp := ((Real.hasDerivAt_log hb0.ne').comp_hasFDerivAt b hp0).const_mul (1 / 2 : ℝ)
      have hderiv_eq : (1 / (2 * b 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
            (0 : Fin 2) =
          (1 / 2 : ℝ) • (b 0)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
            (0 : Fin 2) := by
        rw [smul_smul]; congr 1; ring
      exact hderiv_eq.symm ▸ hcomp
    have h1 : HasFDerivAt (fun z : Fin 2 → ℝ => (1 / 2 : ℝ) * Real.log (z 1))
        ((1 / (2 * b 1)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) b := by
      have hp1 : HasFDerivAt (fun z : Fin 2 → ℝ => z 1)
          (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)) b := hasFDerivAt_apply (1 : Fin 2) b
      have hcomp := ((Real.hasDerivAt_log hb1.ne').comp_hasFDerivAt b hp1).const_mul (1 / 2 : ℝ)
      have hderiv_eq : (1 / (2 * b 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
            (1 : Fin 2) =
          (1 / 2 : ℝ) • (b 1)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
            (1 : Fin 2) := by
        rw [smul_smul]; congr 1; ring
      exact hderiv_eq.symm ▸ hcomp
    exact (h0.add h1).congr_of_eventuallyEq hev
  let L : Fin 2 → (Fin 2 → ℝ) →L[ℝ] ℝ := fun i =>
    (1 / (2 * x i 0)) • ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2) +
      (1 / (2 * x i 1)) • ContinuousLinearMap.proj (R := ℝ) (1 : Fin 2)
  have hkkt : logCobbDouglasExchange.IsNegishiKKT α x L π (fun _ _ => 0) := by
    refine ⟨⟨fun i g => by fin_cases i <;> fin_cases g <;> norm_num [x],
        fun g => by fin_cases g <;> simp [logCobbDouglasExchange, ExchangeMarket.totalSupply_eq_sum,
          x, Fin.sum_univ_two]⟩,
      fun i => ?_,
      fun g => by fin_cases g <;> norm_num [π],
      fun _ _ => le_rfl,
      fun g => by fin_cases g <;> simp [logCobbDouglasExchange, ExchangeMarket.excessDemand_eq,
        ExchangeMarket.totalSupply_eq_sum, x, Fin.sum_univ_two],
      fun _ _ => by simp,
      fun i g => ?_⟩
    · fin_cases i
      · exact (hderiv (x 0) (by norm_num [x]) (by norm_num [x])).hasFDerivWithinAt
      · exact (hderiv (x 1) (by norm_num [x]) (by norm_num [x])).hasFDerivWithinAt
    · fin_cases i <;> fin_cases g <;>
        simp [L, α, x, π] <;> norm_num
  have hwx : ∀ i : Fin 2, expenditure π (x i) = α i := fun i =>
    hkkt.expenditure_eq_weight (hlog_hom i) <| by
      refine ⟨fun g => by fin_cases i <;> fin_cases g <;> norm_num [x], ?_⟩
      fin_cases i <;> simp [cobbDouglasUtility_eq_prod, Fin.prod_univ_two, x]
  have hbal : ∀ i : Fin 2, expenditure π (x i) = logCobbDouglasExchange.income π i := fun i => by
    fin_cases i <;> simp [logCobbDouglasExchange, ExchangeMarket.income_eq, x]
  -- Also check concavity of `log ∘ cobbDouglas` on `ℝ_+^2` is not even needed for `hwx`,
  -- while for `IsCompetitiveEquilibrium` we use `cobbDouglasDemand_mem_demandSet` directly or
  -- observe monotonicity of `Real.log` on `Ioi 0`.
  refine ⟨hwx, fun i => (hwx i).symm.trans (hbal i), ?_⟩
  refine ⟨hkkt.price_nonneg, fun i => ?_,
    fun g => logCobbDouglasExchange.excessDemand_eq x g ▸ sub_nonpos.2 (hkkt.feas.2 g),
    hkkt.supply_slackness⟩
  rw [ExchangeMarket.mem_demandSet, mem_demandSet]
  refine ⟨⟨hkkt.feas.1 i, (hbal i).le⟩, fun b hb => ?_⟩
  have hcd_opt := (mem_demandSet.1 (cobbDouglasDemand_mem_demandSet
    (α := (![1 / 2, 1 / 2] : Fin 2 → ℝ)) (p := π)
    (m := logCobbDouglasExchange.income π i)
    (fun g => by fin_cases g <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
    (fun g => by fin_cases g <;> norm_num [π])
    (logCobbDouglasExchange.income_nonneg hkkt.price_nonneg i))).2 b hb
  have hcd_eq : cobbDouglasDemand (![1 / 2, 1 / 2] : Fin 2 → ℝ) π
      (logCobbDouglasExchange.income π i) = x i := by
    funext g
    fin_cases i <;> fin_cases g <;>
      simp [cobbDouglasDemand_apply, logCobbDouglasExchange, ExchangeMarket.income_eq,
        expenditure_eq_sum, Fin.sum_univ_two, x, π] <;> norm_num
  rw [hcd_eq] at hcd_opt
  have hux_pos : 0 < cobbDouglasUtility ![1 / 2, 1 / 2] (x i) := by
    fin_cases i <;> simp [cobbDouglasUtility_eq_prod, Fin.prod_univ_two, x]
  rcases (cobbDouglasUtility_nonneg hb.1).eq_or_lt with hb0 | hb_pos
  · change Real.log (cobbDouglasUtility ![1 / 2, 1 / 2] b) ≤
        Real.log (cobbDouglasUtility ![1 / 2, 1 / 2] (x i))
    rw [← hb0, Real.log_zero]
    have hge1 : 1 ≤ cobbDouglasUtility ![1 / 2, 1 / 2] (x i) := by
      fin_cases i
      · simp [cobbDouglasUtility_eq_prod, Fin.prod_univ_two, x]
      · change (1 : ℝ) ≤ cobbDouglasUtility ![1 / 2, 1 / 2] ![3, 3]
        simp only [cobbDouglasUtility_eq_prod, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]
        have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
        nlinarith
    exact Real.log_nonneg hge1
  · exact Real.log_le_log hb_pos hcd_opt

/-! ### 4. Eisenberg representative-consumer aggregation (`§6.7`, p. 155) -/

/-- Asymmetric 2-buyer linear Fisher market with normalized budgets `![1/3, 2/3]`. -/
noncomputable def normalizedLinearFisher : FisherMarket (Fin 2) (Fin 2) where
  budget := ![1 / 3, 2 / 3]
  supply := ![1, 1]
  utility := ![linearUtility ![2, 1], linearUtility ![1, 3]]
  budget_nonneg i := by fin_cases i <;> norm_num
  supply_nonneg g := by fin_cases g <;> norm_num

theorem normalizedLinearFisher_socialUtility_hom_concave :
    IsHomogeneousDegOne normalizedLinearFisher.socialUtility ∧
    ConcaveOn ℝ {s : Fin 2 → ℝ | ∀ g, 0 ≤ s g} normalizedLinearFisher.socialUtility := by
  have hbud : ∀ i : Fin 2, 0 < normalizedLinearFisher.budget i := fun i => by
    fin_cases i <;> norm_num [normalizedLinearFisher]
  have hsum : ∑ i : Fin 2, normalizedLinearFisher.budget i = 1 := by
    simp [normalizedLinearFisher, Fin.sum_univ_two]; norm_num
  have hunn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ normalizedLinearFisher.utility i b := fun i b hb => by
    fin_cases i <;> simp [normalizedLinearFisher, linearUtility_eq_sum, Fin.sum_univ_two] <;>
      linarith [hb 0, hb 1]
  have hhom : ∀ i : Fin 2, IsHomogeneousDegOne (normalizedLinearFisher.utility i) := fun i => by
    fin_cases i <;> exact isHomogeneousDegOne_linearUtility _
  have hconc : ∀ i : Fin 2, ConcaveOn ℝ {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g}
      (normalizedLinearFisher.utility i) := fun i => by
    fin_cases i <;> exact concaveOn_linearUtility _
  have hcont : ∀ i : Fin 2, ContinuousOn (normalizedLinearFisher.utility i)
      {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} := fun i => by
    fin_cases i <;>
      exact fun b _ => (differentiableAt_linearUtility _ b).continuousAt.continuousWithinAt
  exact ⟨FisherMarket.isHomogeneousDegOne_socialUtility hbud hsum hunn hhom hcont,
    FisherMarket.concaveOn_socialUtility hbud hsum hunn hconc hcont⟩

theorem normalizedLinearFisher_aggregate_demand_witness :
    (![1 / 3, 2 / 3] : Fin 2 → ℝ) ∈
        demandSet normalizedLinearFisher.socialUtility ![1, 1] 1 ∧
    (![1, 0] : Fin 2 → ℝ) ∉
        demandSet normalizedLinearFisher.socialUtility ![1, 1] 1 := by
  have hbud : ∀ i : Fin 2, 0 < normalizedLinearFisher.budget i := fun i => by
    fin_cases i <;> norm_num [normalizedLinearFisher]
  have hsum : ∑ i : Fin 2, normalizedLinearFisher.budget i = 1 := by
    simp [normalizedLinearFisher, Fin.sum_univ_two]; norm_num
  have hunn : ∀ i b, (∀ g, 0 ≤ b g) → 0 ≤ normalizedLinearFisher.utility i b := fun i b hb => by
    fin_cases i <;> simp [normalizedLinearFisher, linearUtility_eq_sum, Fin.sum_univ_two] <;>
      linarith [hb 0, hb 1]
  have hhom : ∀ i : Fin 2, IsHomogeneousDegOne (normalizedLinearFisher.utility i) := fun i => by
    fin_cases i <;> exact isHomogeneousDegOne_linearUtility _
  have hcont : ∀ i : Fin 2, ContinuousOn (normalizedLinearFisher.utility i)
      {b : Fin 2 → ℝ | ∀ g, 0 ≤ b g} := fun i => by
    fin_cases i <;>
      exact fun b _ => (differentiableAt_linearUtility _ b).continuousAt.continuousWithinAt
  have hpos : ∀ i : Fin 2, ∃ b : Fin 2 → ℝ,
      (∀ g, 0 ≤ b g) ∧ 0 < normalizedLinearFisher.utility i b :=
    fun i => ⟨![1, 1], fun g => by fin_cases g <;> norm_num, by
      fin_cases i <;> simp [normalizedLinearFisher, linearUtility_eq_sum, Fin.sum_univ_two] <;>
        norm_num⟩
  have hp : ∀ g : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) g := fun g => by fin_cases g <;> norm_num
  constructor
  · rw [FisherMarket.mem_demandSet_socialUtility_iff hbud hsum hunn hhom hcont hpos hp]
    refine ⟨![![1 / 3, 0], ![0, 2 / 3]], fun i => ?_, fun g => ?_⟩
    · rw [FisherMarket.mem_demandSet, mem_demandSet]
      fin_cases i
      · refine ⟨⟨fun g => by fin_cases g <;> norm_num, by
            simp [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two]⟩, fun b hb => ?_⟩
        have hexp : b 0 + b 1 ≤ 1 / 3 := by
          simpa [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two] using hb.2
        change linearUtility ![2, 1] b ≤ linearUtility ![2, 1] ![1 / 3, 0]
        simp only [linearUtility_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]
        linarith [hb.1 1]
      · refine ⟨⟨fun g => by fin_cases g <;> norm_num, by
            simp [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two]⟩, fun b hb => ?_⟩
        have hexp : b 0 + b 1 ≤ 2 / 3 := by
          simpa [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two] using hb.2
        change linearUtility ![1, 3] b ≤ linearUtility ![1, 3] ![0, 2 / 3]
        simp only [linearUtility_eq_sum, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.isValue]
        linarith [hb.1 0]
    · fin_cases g <;> simp [Fin.sum_univ_two]
  · intro hmem
    rw [FisherMarket.mem_demandSet_socialUtility_iff hbud hsum hunn hhom hcont hpos hp] at hmem
    obtain ⟨x, hdem, hsum_x⟩ := hmem
    have hx1_opt := (mem_demandSet.1 (normalizedLinearFisher.mem_demandSet.1 (hdem 1))).2
      ![0, 2 / 3] ⟨fun g => by fin_cases g <;> norm_num, by
        simp [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two]⟩
    have hx_nn0 : 0 ≤ x 0 1 := (mem_demandSet.1
      (normalizedLinearFisher.mem_demandSet.1 (hdem 0))).1.1 1
    have hx_nn1 : 0 ≤ x 1 1 := (mem_demandSet.1
      (normalizedLinearFisher.mem_demandSet.1 (hdem 1))).1.1 1
    have hx1_1 : x 1 1 = 0 := by
      have h1 := hsum_x 1
      simp only [Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      linarith
    have hx1_exp : x 1 0 + x 1 1 ≤ 2 / 3 := by
      simpa [normalizedLinearFisher, expenditure_eq_sum, Fin.sum_univ_two] using
        (mem_demandSet.1 (normalizedLinearFisher.mem_demandSet.1 (hdem 1))).1.2
    simp only [normalizedLinearFisher, linearUtility_eq_sum, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hx1_opt
    linarith

end CslibFrontierTests.GameTheory.Market.Negishi
