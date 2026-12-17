/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.GameTheory.Mechanism.MultiParamRevenueEquivalence
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for connected-domain uniqueness, deficits, and multi-parameter revenue equivalence

Concrete checked witnesses exercising
`CslibFrontier.GameTheory.Mechanism.MultiParamRevenueEquivalence`:

* **Connected non-convex domain (`payment_sub_eq_of_isPreconnected`):** on an L-shaped union of two
  axis segments in `ℝ²` (connected, non-convex, not smoothly connected at the corner), two DSIC
  mechanisms sharing a welfare-maximizing rule have constant payment difference.
* **Bilateral trade DSIC budget deficit (§9.5.5 Cor. (ii)):** concrete VCG bilateral trade
  mechanism on `[0, 1]` satisfying `IsDSICOn`, `IsWelfareMaximizingOn`, and `IsIROn`, checking
  exact payments `(p_b, p_s) = (1/4, -3/4)` and subsidy `-1/2` at `(v_b, v_s) = (3/4, 1/4)`, plus
  instantiation of `not_bilateralTrade_budgetBalanced_of_isIROn`.
* **Public project DSIC budget deficit (§9.3.5.5 & §9.5.5 Cor. (iii)):** concrete 2-citizen public
  project of cost `C = 10`, checking:
  - strict deficit `∑ pᵢ = 8 < 10` at `(6, 6)`,
  - boundary equality `∑ pᵢ = 10 = C` at `(12, 0)` (the p. 221 single-pivotal edge case),
  - non-vacuous instantiation of `not_publicProject_costRecovery_of_isIROn`.
* **Multi-parameter Revenue Equivalence (Theorem 9.46):** two distinct indirect multi-parameter
  Bayesian mechanisms (on 2 agents, 3 outcomes `Fin 3`, convex valuation domains, Dirac priors)
  implementing the same outcome rule with matching reference-type interim payments have identical
  interim and ex-ante expected revenues.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.MultiParamRevenueEquivalence

open Cslib.GameTheory Cslib.GameTheory.Mechanism MeasureTheory Set

/-! ### 1. Connected non-convex L-shaped domain (Theorem 9.37) -/

/-- L-shaped union of two segments in `Bool → ℝ`: `{v | v false = 0 ∧ v true ∈ [0, 1]} ∪
{v | v false ∈ [0, 1] ∧ v true = 0}`. Connected, not convex. -/
private def lShapeDomain : Set (Bool → ℝ) :=
  (fun t : ℝ => fun b : Bool => if b then t else 0) '' Icc (0 : ℝ) 1 ∪
    (fun t : ℝ => fun b : Bool => if b then 0 else t) '' Icc (0 : ℝ) 1

private theorem lShapeDomain_isPreconnected : IsPreconnected lShapeDomain := by
  have h1 : IsPreconnected
      ((fun t : ℝ => fun b : Bool => if b then t else 0) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _
      (continuous_pi fun b => by
        cases b <;> [exact continuous_const; exact continuous_id]).continuousOn
  have h2 : IsPreconnected
      ((fun t : ℝ => fun b : Bool => if b then 0 else t) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _
      (continuous_pi fun b => by
        cases b <;> [exact continuous_id; exact continuous_const]).continuousOn
  refine h1.union' ⟨(0 : Bool → ℝ), ⟨0, ⟨le_rfl, zero_le_one⟩, by ext b; cases b <;> simp⟩,
    ⟨0, ⟨le_rfl, zero_le_one⟩, by ext b; cases b <;> simp⟩⟩ h2

private theorem lShapeDomain_not_convex : ¬ Convex ℝ lShapeDomain := by
  intro hc
  let e1 : Bool → ℝ := fun b => if b then 1 else 0
  let e0 : Bool → ℝ := fun b => if b then 0 else 1
  have he1 : e1 ∈ lShapeDomain := Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have he0 : e0 ∈ lShapeDomain := Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  have hmid := hc he1 he0 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  rcases hmid with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
  · have := congrFun ht false
    simp [e1, e0] at this
  · have := congrFun ht true
    simp [e1, e0] at this

/-- Nonvacuous instantiation of `payment_sub_eq_of_isPreconnected` on the connected, non-convex
L-shaped domain `lShapeDomain`. -/
theorem lShape_payment_uniqueness :
    let V : Fin 1 → Set (Bool → ℝ) := fun _ => lShapeDomain
    let f : (Fin 1 → Bool → ℝ) → Bool := fun b => decide (b 0 false ≤ b 0 true)
    let M₁ : Mechanism (Fin 1) Bool := ⟨f, fun _ _ => 0⟩
    let M₂ : Mechanism (Fin 1) Bool := ⟨f, fun _ _ => 5⟩
    M₁.IsDSICOn V ∧ M₂.IsDSICOn V ∧
      M₁.payment (fun _ => fun b => if b then 1 else 0) 0 -
        M₂.payment (fun _ => fun b => if b then 1 else 0) 0 =
      M₁.payment (fun _ => fun b => if b then 0 else 1) 0 -
        M₂.payment (fun _ => fun b => if b then 0 else 1) 0 := by
  intro V f M₁ M₂
  have hdsic : ∀ c : ℝ, IsDSICOn (⟨f, fun _ _ => c⟩ : Mechanism (Fin 1) Bool) V := by
    intro c i b v _ _
    fin_cases i
    change v (f b) - c ≤ v (f (Function.update b 0 v)) - c
    simp only [f, Function.update_self]
    by_cases h : v false ≤ v true <;> cases h' : decide (b 0 false ≤ b 0 true) <;>
      simp [h]; linarith
  have h1 := hdsic 0
  have h2 := hdsic 5
  have hEq := payment_sub_eq_of_isPreconnected (M₁ := M₁) (M₂ := M₂) rfl h1 h2
    (i := 0) lShapeDomain_isPreconnected
    (b := fun _ => 0) (fun _ => Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, by ext b; cases b <;> simp⟩)
    (Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩) (Or.inl ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  have hu1 : Function.update (fun _ : Fin 1 => (0 : Bool → ℝ)) 0 (fun b => if b then 1 else 0) =
      fun _ => fun b => if b then 1 else 0 := by
    funext j; fin_cases j; rfl
  have hu0 : Function.update (fun _ : Fin 1 => (0 : Bool → ℝ)) 0 (fun b => if b then 0 else 1) =
      fun _ => fun b => if b then 0 else 1 := by
    funext j; fin_cases j; rfl
  rw [hu1, hu0] at hEq
  exact ⟨h1, h2, hEq⟩

/-! ### 2. Bilateral trade DSIC budget deficit (§9.5.5 Cor. (ii)) -/

private noncomputable def bilateralTradeRule (b : Fin 2 → Bool → ℝ) : Bool :=
  decide (0 < b 0 true + b 1 true)

private noncomputable def bilateralTradeVCG : Mechanism (Fin 2) Bool :=
  groves bilateralTradeRule (fun _ _ => 0)

private theorem bilateralTradeRule_efficient :
    IsWelfareMaximizingOn bilateralTradeRule (bilateralTradeDomains 0 1) := by
  rintro b hb ω
  obtain ⟨v_b, _, hvb⟩ := hb 0
  obtain ⟨v_s, _, hvs⟩ := hb 1
  have h0f : b 0 false = 0 := by rw [← hvb]; rfl
  have h1f : b 1 false = 0 := by rw [← hvs]; rfl
  simp only [welfare, Fin.sum_univ_two, bilateralTradeRule]
  by_cases h : 0 < b 0 true + b 1 true <;> cases ω <;> simp [h, h0f, h1f] <;> linarith

/-- Checked bilateral trade witness on `[0, 1]`: `bilateralTradeVCG` is DSIC, welfare-maximizing,
and ex-post IR; at `(v_b, v_s) = (3/4, 1/4)`, trade occurs with buyer paying `1/4`, seller receiving
`3/4`, and subsidy `-1/2`; and no such mechanism is budget-balanced. -/
theorem bilateralTrade_witness :
    bilateralTradeVCG.IsDSICOn (bilateralTradeDomains 0 1) ∧
    bilateralTradeVCG.IsIROn (bilateralTradeDomains 0 1) ∧
    bilateralTradeVCG.payment ![twoOutcomeVal (3 / 4), twoOutcomeVal (-(1 / 4))] 0 = 1 / 4 ∧
    bilateralTradeVCG.payment ![twoOutcomeVal (3 / 4), twoOutcomeVal (-(1 / 4))] 1 = -(3 / 4) ∧
    ¬ ∀ b, (∀ j, b j ∈ bilateralTradeDomains 0 1 j) →
        0 ≤ ∑ i : Fin 2, bilateralTradeVCG.payment b i := by
  have hdsic : bilateralTradeVCG.IsDSICOn (bilateralTradeDomains 0 1) :=
    groves_isDSICOn bilateralTradeRule_efficient fun _ _ _ _ _ => rfl
  have hir : bilateralTradeVCG.IsIROn (bilateralTradeDomains 0 1) := by
    intro i b hb
    obtain ⟨v_b, _, hvb⟩ := hb 0
    obtain ⟨v_s, _, hvs⟩ := hb 1
    have h0f : b 0 false = 0 := by rw [← hvb]; rfl
    have h1f : b 1 false = 0 := by rw [← hvs]; rfl
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    match i with
    | 0 =>
      simp only [utility, bilateralTradeVCG, groves, he0, Finset.sum_singleton, bilateralTradeRule]
      by_cases h : 0 < b 0 true + b 1 true <;> simp [h, h0f, h1f]; linarith
    | 1 =>
      simp only [utility, bilateralTradeVCG, groves, he1, Finset.sum_singleton, bilateralTradeRule]
      by_cases h : 0 < b 0 true + b 1 true <;> simp [h, h0f, h1f]; linarith
  have hzero : ∀ b, (∀ j, b j ∈ bilateralTradeDomains 0 1 j) →
      bilateralTradeVCG.outcome b = false → ∀ i, bilateralTradeVCG.payment b i = 0 := by
    intro b hb hout i
    obtain ⟨v_b, _, hvb⟩ := hb 0
    obtain ⟨v_s, _, hvs⟩ := hb 1
    have h0f : b 0 false = 0 := by rw [← hvb]; rfl
    have h1f : b 1 false = 0 := by rw [← hvs]; rfl
    have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hrule : bilateralTradeRule b = false := hout
    match i with
    | 0 => simp [bilateralTradeVCG, groves, h1f, hrule]
    | 1 => simp [bilateralTradeVCG, groves, h0f, hrule]
  have hpay := bilateralTrade_payments_of_zero_noTrade hdsic bilateralTradeRule_efficient hzero
    (v_l := 0) (v_h := 1) (v_b := 3 / 4) (v_s := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hdsic, hir, hpay.2.1, hpay.2.2.1,
    not_bilateralTrade_budgetBalanced_of_isIROn (by norm_num) hdsic
      bilateralTradeRule_efficient hir⟩

/-! ### 3. Public project DSIC budget deficit and boundary case (§9.3.5.5 & §9.5.5 Cor. (iii)) -/

private noncomputable def ppRule (C : ℝ) (b : Fin 2 → Bool → ℝ) : Bool :=
  decide (C < ∑ i : Fin 2, b i true)

private theorem ppRule_efficient (C : ℝ) :
    IsPublicProjectEfficient C (ppRule C) (publicProjectDomains (Fin 2)) := by
  intro b hb ω
  have hf : ∀ i, b i false = 0 := fun i => by obtain ⟨v, _, hv⟩ := hb i; rw [← hv]; rfl
  simp only [ppRule]
  by_cases h : C < ∑ i : Fin 2, b i true
  · cases ω <;> simp only [h, decide_true, ↓reduceIte, Bool.false_eq_true, hf,
      Finset.sum_const_zero, sub_zero, le_refl]
    linarith
  · cases ω <;> simp only [h, decide_false, ↓reduceIte, Bool.false_eq_true, hf,
      Finset.sum_const_zero, sub_zero, le_refl]
    linarith

/-- Checked 2-citizen public project (`C = 10`):
* at `(6, 6)`, both citizens pay `4`, giving strict deficit `8 < 10`;
* at `(12, 0)`, citizen `0` pays `10` and citizen `1` pays `0`, illustrating the single-positive
  boundary where `∑ pᵢ = C = 10`;
* `publicProjectVCG 10 (ppRule 10)` is DSIC and ex-post IR, and cannot recover cost `10` on all
  built profiles (`not_publicProject_costRecovery_of_isIROn`). -/
theorem publicProject_witness :
    let M := publicProjectVCG 10 (ppRule 10)
    M.IsDSICOn (publicProjectDomains (Fin 2)) ∧
    M.IsIROn (publicProjectDomains (Fin 2)) ∧
    ∑ i : Fin 2, M.payment ![twoOutcomeVal 6, twoOutcomeVal 6] i = 8 ∧
    ∑ i : Fin 2, M.payment ![twoOutcomeVal 12, twoOutcomeVal 0] i = 10 ∧
    ¬ ∀ b, (∀ j, b j ∈ publicProjectDomains (Fin 2) j) → M.outcome b = true →
        10 ≤ ∑ i : Fin 2, M.payment b i := by
  intro M
  have heff := ppRule_efficient 10
  have hdsic := publicProjectVCG_isDSICOn (V := publicProjectDomains (Fin 2))
    (fun _ _ ⟨_, _, hx⟩ => by rw [← hx]; rfl) heff
  have hir := publicProjectVCG_isIROn heff
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  have h66 : ∑ i : Fin 2, M.payment ![twoOutcomeVal 6, twoOutcomeVal 6] i = 8 := by
    rw [Fin.sum_univ_two]
    simp only [M, publicProjectVCG, ppRule, Fin.sum_univ_two, he0, he1, Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, twoOutcomeVal, ↓reduceIte]
    norm_num
  have h120 : ∑ i : Fin 2, M.payment ![twoOutcomeVal 12, twoOutcomeVal 0] i = 10 := by
    rw [Fin.sum_univ_two]
    simp only [M, publicProjectVCG, ppRule, Fin.sum_univ_two, he0, he1, Finset.sum_singleton,
      Matrix.cons_val_zero, Matrix.cons_val_one, twoOutcomeVal, ↓reduceIte]
    norm_num
  exact ⟨hdsic, hir, h66, h120,
    not_publicProject_costRecovery_of_isIROn (by simp) (by norm_num) hdsic heff hir⟩

/-! ### 4. Multi-parameter convex-domain Bayesian Revenue Equivalence (Theorem 9.46) -/

/-- Nonvacuous multi-parameter instantiation of
`BayesianMechanism.interimPayment_eq_of_implementsInBayesNash` and
`integral_sum_payment_eq_of_implementsInBayesNash` on `Ω = Fin 3`, `ι = Fin 2`, with convex
valuation spaces `ℝ^(Fin 3)` and two distinct indirect mechanisms (one rescaling actions by `2`)
implementing the same welfare-maximizing rule on Dirac priors. -/
theorem multiparam_revenue_equivalence_witness :
    let T : Fin 2 → Type := fun _ => Fin 3 → ℝ
    let prior : ∀ i : Fin 2, Measure (T i) := fun _ => Measure.dirac 0
    let val : ∀ i : Fin 2, T i → Fin 3 → ℝ := fun _ v => v
    let f : (∀ i : Fin 2, T i) → Fin 3 := fun t =>
      if t 0 0 + t 1 0 ≥ t 0 1 + t 1 1 ∧ t 0 0 + t 1 0 ≥ t 0 2 + t 1 2 then 0
      else if t 0 1 + t 1 1 ≥ t 0 2 + t 1 2 then 1 else 2
    let M₁ : BayesianMechanism (Fin 2) T T (Fin 3) :=
      { outcome := f
        payment := fun t i => -(t (1 - i) (f t))
        prior := prior
        valuation := val }
    let M₂ : BayesianMechanism (Fin 2) T T (Fin 3) :=
      { outcome := fun x => f (fun j => (1 / 2 : ℝ) • x j)
        payment := fun x i => -(((1 / 2 : ℝ) • x (1 - i)) (f (fun j => (1 / 2 : ℝ) • x j)))
        prior := prior
        valuation := val }
    let s₁ : ∀ i : Fin 2, T i → T i := fun _ => id
    let s₂ : ∀ i : Fin 2, T i → T i := fun _ v => (2 : ℝ) • v
    (∀ i (t : T i), M₁.interimPayment s₁ i (s₁ i t) = M₂.interimPayment s₂ i (s₂ i t)) ∧
    ∫ t, (∑ i : Fin 2, M₁.payment (fun j => s₁ j (t j)) i) ∂Measure.pi M₁.prior =
      ∫ t, (∑ i : Fin 2, M₂.payment (fun j => s₂ j (t j)) i) ∂Measure.pi M₂.prior := by
  intro T prior val f M₁ M₂ s₁ s₂
  have hf_max : ∀ (t : ∀ i : Fin 2, T i) (ω : Fin 3),
      t 0 ω + t 1 ω ≤ t 0 (f t) + t 1 (f t) := by
    intro t ω
    dsimp only [f]
    split_ifs with h0 h1
    · match ω with
      | 0 => exact le_rfl
      | 1 => exact h0.1
      | 2 => exact h0.2
    · match ω with
      | 0 => by_contra hlt; exact h0 ⟨by linarith, by linarith⟩
      | 1 => exact le_rfl
      | 2 => exact h1
    · match ω with
      | 0 => by_contra hlt; exact h0 ⟨by linarith, by linarith⟩
      | 1 => linarith
      | 2 => exact le_rfl
  have hpi : Measure.pi prior = Measure.dirac (0 : ∀ i : Fin 2, T i) := by
    have : ∀ i : Fin 2, SigmaFinite (prior i) := fun _ => by dsimp only [prior]; infer_instance
    refine Measure.pi_eq (μ := prior) fun s hs => ?_
    rw [Measure.dirac_apply' (0 : ∀ i : Fin 2, T i) (MeasurableSet.univ_pi hs)]
    by_cases hall : ∀ i : Fin 2, (0 : T i) ∈ s i
    · have hmem : (0 : ∀ i : Fin 2, T i) ∈ Set.univ.pi s := fun i _ => hall i
      simp only [Set.indicator_of_mem hmem, Pi.one_apply, prior]
      symm
      exact Finset.prod_eq_one fun i _ => by
        rw [Measure.dirac_apply' (0 : T i) (hs i), Set.indicator_of_mem (hall i), Pi.one_apply]
    · have hnot : (0 : ∀ i : Fin 2, T i) ∉ Set.univ.pi s := fun h => hall fun i => h i trivial
      rw [Set.indicator_of_notMem hnot]
      push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) <| by
        simp only [prior, Measure.dirac_apply' (0 : T i₀) (hs i₀), Set.indicator_of_notMem hi₀]
  have : ∀ i : Fin 2, IsProbabilityMeasure (M₁.prior i) := fun _ => by
    dsimp only [M₁, prior]; infer_instance
  have hhalf : ∀ (t : ∀ i : Fin 2, T i), (fun j => (1 / 2 : ℝ) • s₂ j (t j)) = t := fun t => by
    funext j; ext ω; simp [s₂]
  have hout : ∀ t : ∀ i : Fin 2, T i,
      M₁.outcome (fun j => s₁ j (t j)) = M₂.outcome (fun j => s₂ j (t j)) := fun t => by
    simp only [M₁, M₂, s₁, id_eq, hhalf]
  have hintU₁ : M₁.toBayesianGame.HasIntegrableUtility s₁ := fun _ _ _ _ => by
    rw [BayesianMechanism.toBayesianGame_prior]; change Integrable _ (Measure.pi prior)
    rw [hpi]; exact integrable_dirac eNorm_lt_top
  have hintP₁ : M₁.HasIntegrableInterimPayment s₁ := fun _ _ => by
    change Integrable _ (Measure.pi prior); rw [hpi]; exact integrable_dirac eNorm_lt_top
  have hintU₂ : M₂.toBayesianGame.HasIntegrableUtility s₂ := fun _ _ _ _ => by
    rw [BayesianMechanism.toBayesianGame_prior]; change Integrable _ (Measure.pi prior)
    rw [hpi]; exact integrable_dirac eNorm_lt_top
  have hintP₂ : M₂.HasIntegrableInterimPayment s₂ := fun _ _ => by
    change Integrable _ (Measure.pi prior); rw [hpi]; exact integrable_dirac eNorm_lt_top
  have hne01 : (1 : Fin 2) ≠ 0 := by decide
  have hs₁ : M₁.toBayesianGame.InterimOptimal s₁ := by
    refine BayesianGame.interimOptimal_of_isExPostNash ?_ (fun i ti xi => hintU₁ i ti trivial xi)
    intro i t xi'
    simp only [BayesianMechanism.toBayesianGame_utility, M₁, s₁, id_eq, val, sub_neg_eq_add]
    match i with
    | 0 =>
      have h := hf_max t (f (Function.update t 0 xi'))
      simpa only [sub_zero, Function.update_of_ne hne01] using h
    | 1 =>
      have h := hf_max t (f (Function.update t 1 xi'))
      have h10 : (1 : Fin 2) - 1 = 0 := by decide
      rw [h10]
      simpa only [Function.update_of_ne hne01.symm, add_comm] using h
  have hs₂ : M₂.toBayesianGame.InterimOptimal s₂ := by
    refine BayesianGame.interimOptimal_of_isExPostNash ?_ (fun i ti xi => hintU₂ i ti trivial xi)
    intro i t xi'
    simp only [BayesianMechanism.toBayesianGame_utility, M₂, val, sub_neg_eq_add]
    have hupd_smul : (fun j => (1 / 2 : ℝ) • Function.update (fun k => s₂ k (t k)) i xi' j) =
        Function.update t i ((1 / 2 : ℝ) • xi') := by
      funext j
      rcases eq_or_ne j i with rfl | hji
      · simp
      · simp only [Function.update_of_ne hji, s₂]; ext ω; simp
    rw [hupd_smul, hhalf t]
    match i with
    | 0 =>
      have h := hf_max t (f (Function.update t 0 ((1 / 2 : ℝ) • xi')))
      have h1_eq : (1 / 2 : ℝ) • Function.update (fun k => s₂ k (t k)) 0 xi' 1 = t 1 := by
        rw [Function.update_of_ne hne01]; ext ω; simp [s₂]
      have h1_s : (1 / 2 : ℝ) • s₂ 1 (t 1) = t 1 := by ext ω; simp [s₂]
      have h10 : (1 : Fin 2) - 0 = 1 := by decide
      rw [h10, h1_eq, h1_s]
      exact h
    | 1 =>
      have h := hf_max t (f (Function.update t 1 ((1 / 2 : ℝ) • xi')))
      have h10 : (1 : Fin 2) - 1 = 0 := by decide
      have h0_eq : (1 / 2 : ℝ) • Function.update (fun k => s₂ k (t k)) 1 xi' 0 = t 0 := by
        rw [Function.update_of_ne hne01.symm]; ext ω; simp [s₂]
      have h0_s : (1 / 2 : ℝ) • s₂ 0 (t 0) = t 0 := by ext ω; simp [s₂]
      rw [h10, h0_eq, h0_s]
      linarith
  have hconv : ∀ i : Fin 2, Convex ℝ (Set.range (M₁.valuation i)) := fun i => by
    have : Set.range (M₁.valuation i) = Set.univ := Set.range_id
    rw [this]; exact convex_univ
  have hmatch : ∀ i : Fin 2, M₁.interimPayment s₁ i (s₁ i 0) = M₂.interimPayment s₂ i (s₂ i 0) := by
    intro i
    rw [BayesianMechanism.interimPayment_def, BayesianMechanism.interimPayment_def]
    simp only [M₁, M₂, hpi, integral_dirac, s₁, s₂, id_eq, smul_zero]
    have hupd0 : Function.update (fun j : Fin 2 => (0 : T j)) i 0 = 0 := by
      funext j
      rcases eq_or_ne j i with rfl | h
      · simp
      · simp [h]
    simp only [hupd0, Pi.zero_apply, smul_zero]
    rfl
  refine ⟨fun i t => BayesianMechanism.interimPayment_eq_of_implementsInBayesNash
      (M₁ := M₁) (M₂ := M₂) rfl rfl hout hintU₁ hintP₁ hs₁ hintU₂ hintP₂ hs₂
      (hconv i) (hmatch i) t,
    BayesianMechanism.integral_sum_payment_eq_of_implementsInBayesNash
      (M₁ := M₁) (M₂ := M₂) rfl rfl hout hintU₁ hintP₁ hs₁ hintU₂ hintP₂ hs₂
      hconv (fun i => ⟨0, hmatch i⟩)
      (fun _ => by
        change Integrable _ (Measure.pi prior); rw [hpi]; exact integrable_dirac eNorm_lt_top)
      (fun _ => by
        change Integrable _ (Measure.pi prior); rw [hpi]; exact integrable_dirac eNorm_lt_top)⟩

end CslibFrontierTests.GameTheory.MultiParamRevenueEquivalence
