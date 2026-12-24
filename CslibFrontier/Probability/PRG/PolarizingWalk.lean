/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.FourierLevelL1
public import CslibFrontier.Foundations.BooleanAnalysis.RealMultilinear
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.Fooling
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.SmallBias
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.Product.Estimator
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarizing random walk PRG for functions with bounded Fourier `ℓ₁` growth

Step-level formalization of the multiplicative polarizing random walk framework after
[ChattopadhyayHatamiHosseiniLovett2019] (*Theory of Computing* 15(10), 2019) for fooling classes
of bounded functions closed under coordinate restrictions (`Cslib.BitString.PartialAssignment`)
whose Fourier level-`k` `ℓ₁` weights satisfy `L_{1, k}(g) ≤ B * t ^ k` (`k ≥ 1`).

Starting from the origin `y₀ = 0 ∈ [-1, 1]ⁿ`, the multiplicative polarizing walk updates at step
`j < m` via
`polarizingStep α y x i = y i + α * (1 - |y i|) * signVal (x i)`
using independent `γ`-biased steps `x ∈ {0, 1}ⁿ` (`signVal : false ↦ 1, true ↦ -1`) drawn from
`Cslib.Probability.PMF.pi`, and outputs the deterministic sign rounding
`roundSign y_m i = decide (y_m i < 0)`.

**Scope and seed-length note:** These theorems are step-level / adapted results after
[ChattopadhyayHatamiHosseiniLovett2019] and do not establish that paper's sharper seed-length
theorem. When instantiated with full-length AGHP small-bias samples (`SmallBias.Powering`), the
resulting seed length is `O(t² · log(n / ε) · log(n · t · (B + 1) / ε))`, which is weaker than the
sharper `O(t² · log(n / ε) · (log log n + log(B / ε)))` bound of
[ChattopadhyayHatamiHosseiniLovett2019] obtained via truncated/almost-`k`-wise fractional PRGs;
that sharper seed-length objective is tracked in
[#12049](https://github.com/cslib-community/cslib-frontier/issues/12049).

## Main definitions

* `Cslib.Probability.PolarizingWalk.prodRestrictPMF`: independent coordinatewise random
  restriction `PMF (PartialAssignment (Fin n))` matching `y ∈ [-1, 1]ⁿ` (`none` with probability
  `1 - |y i|`, `some (decide (y i < 0))` with probability `|y i|`), built via
  `Cslib.Probability.PMF.pi`.
* `Cslib.Probability.PolarizingWalk.polarizingStep`,
  `Cslib.Probability.PolarizingWalk.polarizingWalkState`,
  `Cslib.Probability.PolarizingWalk.polarizingWalkOfSteps`,
  `Cslib.Probability.PolarizingWalk.polarizingWalk`: the multiplicative polarizing walk and its
  seeded evaluation (using `Cslib.BitString.PartialAssignment.fill` for restrictions and
  `Cslib.Probability.PMF.pi` for independent step distributions).

## Main results

* `Cslib.Probability.PolarizingWalk.prodRestrictPMF_apply`: pointwise mass specification of the
  independent coordinatewise random restriction `prodRestrictPMF`.
* `Cslib.Probability.PolarizingWalk.multilinearExt_polarizingStep_eq_expect_restrict`:
  exact multilinear coupling between a polarizing step and the random restriction
  `prodRestrictPMF y hy`.
* `Cslib.Probability.PolarizingWalk.expect_sqrt_one_sub_abs_polarizingStep_le`:
  exact one-step square-root polarization contraction with factor `1 - α² / 16` under marginal
  bias `γ ≤ α / 16`.
* `Cslib.Probability.PolarizingWalk.polarizingWalk_abs_expect_sub_le_add_pow`,
  `Cslib.Probability.PolarizingWalk.polarizingWalk_abs_expect_sub_le`, and
  `Cslib.Probability.PolarizingWalk.fools_polarizingWalk_of_isSmallBias`:
  step-level polarizing random walk fooling theorems for restriction-closed families with
  bounded Fourier `ℓ₁` growth `L_{1, k}(g) ≤ B * t ^ k` using independent `γ`-biased steps.

## References

* [E. Chattopadhyay, P. Hatami, K. Hosseini, S. Lovett, *Pseudorandom Generators from Polarizing
  Random Walks*, Theory of Computing 15(10), 2019][ChattopadhyayHatamiHosseiniLovett2019]
-/

public section

namespace Cslib.Probability.PolarizingWalk

open Cslib.BitString Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Section 1: Coordinate restrictions and exact multilinear coupling -/

/-- Single-coordinate restriction mass for `t ∈ [-1, 1]`: `none` gets `1 - |t|` and
`some (decide (t < 0))` gets `|t|`. -/
private noncomputable def coordRestrictWeight (t : ℝ) : Option Bool → ℝ≥0∞
  | none => ENNReal.ofReal (1 - |t|)
  | some b => if b = decide (t < 0) then ENNReal.ofReal |t| else 0

private lemma sum_coordRestrictWeight {t : ℝ} (ht : |t| ≤ 1) :
    ∑ o : Option Bool, coordRestrictWeight t o = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [coordRestrictWeight]
  cases decide (t < 0) <;> simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    add_zero, zero_add]
  all_goals
    rw [← ENNReal.ofReal_add (sub_nonneg.2 ht) (abs_nonneg t), sub_add_cancel, ENNReal.ofReal_one]

/-- Single-coordinate restriction distribution on `Option Bool` for `t ∈ [-1, 1]`. -/
private noncomputable def coordRestrictPMF (t : ℝ) (ht : |t| ≤ 1) : PMF (Option Bool) :=
  PMF.ofFintype (coordRestrictWeight t) (sum_coordRestrictWeight ht)

private lemma expect_coordRestrict_elim {t : ℝ} (ht : |t| ≤ 1) (c : ℝ) :
    ∑ o : Option Bool, (coordRestrictPMF t ht o).toReal * o.elim c signVal =
      t + (1 - |t|) * c := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  simp only [coordRestrictPMF, PMF.ofFintype_apply, coordRestrictWeight, Option.elim_none,
    Option.elim_some, signVal_true, signVal_false]
  by_cases hneg : t < 0
  · simp only [decide_eq_true hneg, ↓reduceIte, Bool.false_eq_true, ENNReal.toReal_zero, zero_mul,
      add_zero]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 ht), ENNReal.toReal_ofReal (abs_nonneg t),
      abs_of_neg hneg]
    ring
  · have hnonneg : 0 ≤ t := not_lt.1 hneg
    simp only [decide_eq_false hneg, ↓reduceIte, Bool.true_eq_false, ENNReal.toReal_zero, zero_mul,
      zero_add]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 ht), ENNReal.toReal_ofReal (abs_nonneg t),
      abs_of_nonneg hnonneg]
    ring

/-- Independent coordinatewise random restriction distribution `prodRestrictPMF y hy` for
`y ∈ [-1, 1]ⁿ`: each coordinate `i` is independently left free (`none`) with probability
`1 - |y i|` and fixed to `some (decide (y i < 0))` with probability `|y i|`. -/
noncomputable def prodRestrictPMF {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1) :
    PMF (PartialAssignment (Fin n)) :=
  Probability.PMF.pi fun i => coordRestrictPMF (y i) (hy i)

/-- Pointwise mass specification of `prodRestrictPMF y hy`: each coordinate `i` independently
contributes `ENNReal.ofReal (1 - |y i|)` for `ρ i = none` and
`if b = decide (y i < 0) then ENNReal.ofReal |y i| else 0` for `ρ i = some b`. -/
theorem prodRestrictPMF_apply {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ 1)
    (ρ : PartialAssignment (Fin n)) :
    prodRestrictPMF y hy ρ =
      ∏ i : Fin n,
        match ρ i with
        | none => ENNReal.ofReal (1 - |y i|)
        | some b => if b = decide (y i < 0) then ENNReal.ofReal |y i| else 0 := by
  rw [prodRestrictPMF, Probability.PMF.pi_apply]
  refine prod_congr rfl fun i _ => ?_
  simp only [coordRestrictPMF, PMF.ofFintype_apply]
  cases ρ i <;> rfl

private theorem sum_pi_mul_prod_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (S : Finset ι)
    (f : ∀ i, α i → ℝ) :
    ∑ x : ∀ i, α i, (Probability.PMF.pi p x).toReal * ∏ i ∈ S, f i (x i) =
      ∏ i ∈ S, ∑ a, (p i a).toReal * f i a := by
  let g : ∀ i, α i → ℝ := fun i a => if i ∈ S then f i a else 1
  have h := Probability.PMF.sum_pi_mul_prod p g
  have hlhs (x : ∀ i, α i) : ∏ i, g i (x i) = ∏ i ∈ S, f i (x i) := by
    simp only [g, Finset.prod_ite_mem, Finset.univ_inter]
  have hrhs (i : ι) : ∑ a, (p i a).toReal * g i a =
      if i ∈ S then ∑ a, (p i a).toReal * f i a else 1 := by
    by_cases hi : i ∈ S
    · simp [g, hi]
    · simp [g, hi, Probability.PMF.sum_toReal]
  simp_rw [hlhs, hrhs] at h
  simpa only [Finset.prod_ite_mem, Finset.univ_inter] using h

/-- **Exact multilinear coupling** (step after [ChattopadhyayHatamiHosseiniLovett2019]): for
`y ∈ [-1, 1]ⁿ`, `α : ℝ`, and `x : Fin n → ℝ`, averaging
`multilinearExt (f ∘ ρ.fill) (fun i => α * x i)` over `ρ ~ prodRestrictPMF y hy` equals
`multilinearExt f (fun i => y i + α * (1 - |y i|) * x i)`. -/
theorem multilinearExt_polarizingStep_eq_expect_restrict {n : ℕ} (f : BitString n → ℝ)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1) (α : ℝ) (x : Fin n → ℝ) :
    ∑ ρ : PartialAssignment (Fin n),
        ((prodRestrictPMF y hy) ρ).toReal *
          multilinearExt (f ∘ ρ.fill) (fun i => α * x i) =
      multilinearExt f (fun i => y i + α * (1 - |y i|) * x i) := by
  simp_rw [multilinearExt_comp_fill]
  unfold multilinearExt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have hlhs :
      ∑ ρ : PartialAssignment (Fin n),
          ((prodRestrictPMF y hy) ρ).toReal *
            (fourierCoeff f S * ∏ i ∈ S, (ρ i).elim (α * x i) signVal) =
        fourierCoeff f S *
          ∑ ρ : PartialAssignment (Fin n),
            ((prodRestrictPMF y hy) ρ).toReal * ∏ i ∈ S, (ρ i).elim (α * x i) signVal := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun ρ _ => by ring
  rw [hlhs, prodRestrictPMF,
    sum_pi_mul_prod_finset (fun i => coordRestrictPMF (y i) (hy i)) S
      (fun i o => o.elim (α * x i) signVal)]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [expect_coordRestrict_elim (hy i) (α * x i)]
  ring

/-- Specializing `multilinearExt_polarizingStep_eq_expect_restrict` to `α = 0`:
the expected mean of `f ∘ ρ.fill` under `prodRestrictPMF y hy` equals `multilinearExt f y`. -/
private theorem multilinearExt_eq_expect_restrict_zero {n : ℕ} (f : BitString n → ℝ)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    ∑ ρ : PartialAssignment (Fin n),
        ((prodRestrictPMF y hy) ρ).toReal * multilinearExt (f ∘ ρ.fill) 0 =
      multilinearExt f y := by
  have h := multilinearExt_polarizingStep_eq_expect_restrict f hy 0 (fun _ => 0)
  simp only [zero_mul, mul_zero, add_zero] at h
  exact h

/-! ### Section 2: Multiplicative polarizing walk and square-root contraction -/

/-- One multiplicative polarizing step from `y : Fin n → ℝ` along bit string `x : BitString n`
with step size `α`: `y i ↦ y i + α * (1 - |y i|) * signVal (x i)`. -/
@[expose] def polarizingStep {n : ℕ} (α : ℝ) (y : Fin n → ℝ) (x : BitString n) : Fin n → ℝ :=
  fun i => y i + α * (1 - |y i|) * signVal (x i)

/-- Deterministic sign rounding from `ℝⁿ` to `BitString n`: `true` if `y i < 0` (`signVal = -1`),
`false` if `0 ≤ y i` (`signVal = 1`). -/
@[expose] noncomputable def roundSign {n : ℕ} (y : Fin n → ℝ) : BitString n :=
  fun i => decide (y i < 0)

/-- State of the `m`-step multiplicative polarizing walk starting from `0` on steps `steps`. -/
@[expose] def polarizingWalkState {n m : ℕ} (α : ℝ) (steps : Fin m → BitString n) : Fin n → ℝ :=
  Fin.foldl m (fun y t => polarizingStep α y (steps t)) 0

/-- Output bit string of the `m`-step multiplicative polarizing walk on steps `steps`. -/
@[expose] noncomputable def polarizingWalkOfSteps {n m : ℕ} (α : ℝ)
    (steps : Fin m → BitString n) : BitString n :=
  roundSign (polarizingWalkState α steps)

/-- Seeded `m`-step polarizing random walk generator driven by per-step maps
`stepGen : Fin m → σ → BitString n` on independent seeds `seeds : Fin m → σ`. -/
@[expose] noncomputable def polarizingWalk {n m : ℕ} {σ : Type*} (α : ℝ)
    (stepGen : Fin m → σ → BitString n) (seeds : Fin m → σ) : BitString n :=
  polarizingWalkOfSteps α (fun t => stepGen t (seeds t))

/-- The polarizing walk stays inside `[-1, 1]ⁿ` at every step when `0 ≤ α ≤ 1`. -/
theorem abs_polarizingStep_le_one {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1) (x : BitString n) (i : Fin n) :
    |polarizingStep α y x i| ≤ 1 := by
  dsimp only [polarizingStep]
  have hyi := hy i
  rw [abs_le] at hyi ⊢
  rcases le_total 0 (y i) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    cases x i <;> simp only [signVal_false, signVal_true] <;> constructor <;> nlinarith
  · rw [abs_of_nonpos hneg]
    cases x i <;> simp only [signVal_false, signVal_true] <;> constructor <;> nlinarith

/-- Inductively, `polarizingWalkState α steps` lies in `[-1, 1]ⁿ` for every `m` and `steps`. -/
theorem abs_polarizingWalkState_le_one {n : ℕ} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ {m : ℕ} (steps : Fin m → BitString n) (i : Fin n),
      |polarizingWalkState α steps i| ≤ 1
  | 0, _, _ => by simp [polarizingWalkState]
  | m + 1, steps, i => by
    unfold polarizingWalkState
    rw [Fin.foldl_succ_last]
    exact abs_polarizingStep_le_one hα0 hα1
      (abs_polarizingWalkState_le_one hα0 hα1 (fun t => steps t.castSucc))
      (steps (Fin.last m)) i

/-- `polarizingWalkState` on `Fin.snoc prev last` advances `polarizingWalkState α prev` by one
`polarizingStep`. -/
theorem polarizingWalkState_snoc {n m : ℕ} (α : ℝ) (prev : Fin m → BitString n)
    (last : BitString n) :
    polarizingWalkState α (Fin.snoc prev last) =
      polarizingStep α (polarizingWalkState α prev) last := by
  unfold polarizingWalkState
  rw [Fin.foldl_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Sign rounding changes each coordinate `y i ∈ [-1, 1]` by exactly `1 - |y i|`. -/
theorem abs_signVal_roundSign_sub {n : ℕ} {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1) (i : Fin n) :
    |signVal (roundSign y i) - y i| = 1 - |y i| := by
  have hyi := hy i
  rw [abs_le] at hyi
  dsimp only [roundSign]
  by_cases hneg : y i < 0
  · simp only [decide_eq_true hneg, signVal_true, abs_of_neg hneg]
    rw [abs_of_nonpos (by linarith)]
    ring
  · have hpos : 0 ≤ y i := not_lt.1 hneg
    simp only [decide_eq_false hneg, signVal_false, abs_of_nonneg hpos]
    rw [abs_of_nonneg (by linarith)]

private lemma avg_sqrt_one_add_sub_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (Real.sqrt (1 + α) + Real.sqrt (1 - α)) / 2 ≤ 1 - α ^ 2 / 8 := by
  have h1a : 0 ≤ 1 + α := by linarith
  have h1s : 0 ≤ 1 - α := by linarith
  have hsq : Real.sqrt (1 - α ^ 2) ≤ 1 - α ^ 2 / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by nlinarith, ?_⟩
    nlinarith [sq_nonneg (α ^ 2)]
  have hprod : Real.sqrt (1 + α) * Real.sqrt (1 - α) = Real.sqrt (1 - α ^ 2) := by
    rw [← Real.sqrt_mul h1a]
    congr 1
    ring
  have hsq_lhs : ((Real.sqrt (1 + α) + Real.sqrt (1 - α)) / 2) ^ 2 ≤ (1 - α ^ 2 / 8) ^ 2 := by
    have hexp : ((Real.sqrt (1 + α) + Real.sqrt (1 - α)) / 2) ^ 2 =
        (Real.sqrt (1 + α) ^ 2 + Real.sqrt (1 - α) ^ 2 +
          2 * (Real.sqrt (1 + α) * Real.sqrt (1 - α))) / 4 := by ring
    rw [hexp, Real.sq_sqrt h1a, Real.sq_sqrt h1s, hprod]
    nlinarith [sq_nonneg (α ^ 2)]
  have hrhs_nn : 0 ≤ 1 - α ^ 2 / 8 := by nlinarith
  have hlhs_nn : 0 ≤ (Real.sqrt (1 + α) + Real.sqrt (1 - α)) / 2 := by positivity
  nlinarith [sq_nonneg ((Real.sqrt (1 + α) + Real.sqrt (1 - α)) / 2 - (1 - α ^ 2 / 8))]

private lemma half_diff_sqrt_le {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (Real.sqrt (1 + α) - Real.sqrt (1 - α)) / 2 ≤ α := by
  have h1a : 0 ≤ 1 + α := by linarith
  have h1s : 0 ≤ 1 - α := by linarith
  have hge1 : 1 ≤ Real.sqrt (1 + α) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + α)
  have hsum_ge1 : 1 ≤ Real.sqrt (1 + α) + Real.sqrt (1 - α) := by
    linarith [Real.sqrt_nonneg (1 - α)]
  have hdiff_nonneg : 0 ≤ Real.sqrt (1 + α) - Real.sqrt (1 - α) :=
    sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))
  have hmul : (Real.sqrt (1 + α) - Real.sqrt (1 - α)) *
      (Real.sqrt (1 + α) + Real.sqrt (1 - α)) = 2 * α := by
    calc (Real.sqrt (1 + α) - Real.sqrt (1 - α)) *
          (Real.sqrt (1 + α) + Real.sqrt (1 - α))
        = Real.sqrt (1 + α) ^ 2 - Real.sqrt (1 - α) ^ 2 := by ring
      _ = (1 + α) - (1 - α) := by rw [Real.sq_sqrt h1a, Real.sq_sqrt h1s]
      _ = 2 * α := by ring
  nlinarith

private lemma weighted_sqrt_step_le {α γ a p q u v : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγα : γ ≤ α / 16)
    (ha1 : a ≤ 1) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hpq : p + q = 1) (hμ : |p - q| ≤ γ)
    (hu : u ≤ (1 - a) * (1 - α)) (hv : v ≤ (1 - a) * (1 + α)) :
    p * Real.sqrt u + q * Real.sqrt v ≤ (1 - α ^ 2 / 16) * Real.sqrt (1 - a) := by
  have h1a : 0 ≤ 1 - a := by linarith
  have havg := avg_sqrt_one_add_sub_le hα0 hα1
  have hdiff := half_diff_sqrt_le hα0 hα1
  have hdiff_nn : 0 ≤ (Real.sqrt (1 + α) - Real.sqrt (1 - α)) / 2 :=
    div_nonneg (sub_nonneg.2 (Real.sqrt_le_sqrt (by linarith))) zero_le_two
  have hs1 : Real.sqrt u ≤ Real.sqrt (1 - a) * Real.sqrt (1 - α) :=
    (Real.sqrt_le_sqrt hu).trans_eq (Real.sqrt_mul h1a (1 - α))
  have hs2 : Real.sqrt v ≤ Real.sqrt (1 - a) * Real.sqrt (1 + α) :=
    (Real.sqrt_le_sqrt hv).trans_eq (Real.sqrt_mul h1a (1 + α))
  have hμ_neg : -(p - q) ≤ γ := by linarith [(abs_le.1 hμ).1]
  have hbd1 : (-(p - q)) * ((Real.sqrt (1 + α) - Real.sqrt (1 - α)) / 2) ≤ γ * α :=
    (mul_le_mul_of_nonneg_right hμ_neg hdiff_nn).trans
      (mul_le_mul_of_nonneg_left hdiff ((abs_nonneg _).trans hμ))
  have hbd2 : (Real.sqrt (1 + α) + Real.sqrt (1 - α)) / 2 +
      (-(p - q)) * ((Real.sqrt (1 + α) - Real.sqrt (1 - α)) / 2) ≤ 1 - α ^ 2 / 16 := by
    nlinarith
  calc p * Real.sqrt u + q * Real.sqrt v
      ≤ p * (Real.sqrt (1 - a) * Real.sqrt (1 - α)) +
        q * (Real.sqrt (1 - a) * Real.sqrt (1 + α)) := by gcongr
    _ = ((Real.sqrt (1 + α) + Real.sqrt (1 - α)) / 2 +
          (-(p - q)) * ((Real.sqrt (1 + α) - Real.sqrt (1 - α)) / 2)) *
        Real.sqrt (1 - a) := by
        linear_combination
          ((Real.sqrt (1 - α) + Real.sqrt (1 + α)) / 2 * Real.sqrt (1 - a)) * hpq
    _ ≤ (1 - α ^ 2 / 16) * Real.sqrt (1 - a) :=
        mul_le_mul_of_nonneg_right hbd2 (Real.sqrt_nonneg _)

/-- **Exact square-root polarization contraction** (step after
[ChattopadhyayHatamiHosseiniLovett2019]): for `y ∈ [-1, 1]ⁿ`, `0 ≤ α ≤ 1`, and a step distribution
`X` whose marginal bias on coordinate `i` satisfies `|bias X {i}| ≤ γ ≤ α / 16`,
`𝔼_{x ~ X}[√(1 - |polarizingStep α y x i|)] ≤ (1 - α² / 16) * √(1 - |y i|)`. -/
theorem expect_sqrt_one_sub_abs_polarizingStep_le {n : ℕ} {α γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγα : γ ≤ α / 16)
    {X : PMF (BitString n)} (i : Fin n) (hbias : |bias X {i}| ≤ γ)
    {y : Fin n → ℝ} (hy : |y i| ≤ 1) :
    ∑ x : BitString n, (X x).toReal * Real.sqrt (1 - |polarizingStep α y x i|) ≤
      (1 - α ^ 2 / 16) * Real.sqrt (1 - |y i|) := by
  let a : ℝ := |y i|
  let p : ℝ := ∑ x : BitString n with x i = false, (X x).toReal
  let q : ℝ := ∑ x : BitString n with x i = true, (X x).toReal
  have hp0 : 0 ≤ p := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hq0 : 0 ≤ q := sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hnot : (univ.filter fun x : BitString n => ¬x i = false) =
      univ.filter fun x : BitString n => x i = true := by
    ext x
    simp
  have hpq_sum : p + q = 1 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (BitString n))
      (fun x => x i = false) (fun x => (X x).toReal)
    rw [hnot, Probability.PMF.sum_toReal] at hsplit
    exact hsplit
  have hbias_eq : bias X {i} = p - q := by
    rw [bias, ← Finset.sum_filter_add_sum_filter_not (univ : Finset (BitString n))
      (fun x => x i = false) (fun x => (X x).toReal * chi ℝ {i} x), hnot]
    have hf : ∑ x : BitString n with x i = false, (X x).toReal * chi ℝ {i} x = p :=
      sum_congr rfl fun x hx => by simp [chi_singleton, (mem_filter.1 hx).2]
    have ht : ∑ x : BitString n with x i = true, (X x).toReal * chi ℝ {i} x = -q := by
      rw [← Finset.sum_neg_distrib]
      exact sum_congr rfl fun x hx => by simp [chi_singleton, (mem_filter.1 hx).2]
    rw [hf, ht]
    ring
  have hμ_le : |p - q| ≤ γ := hbias_eq ▸ hbias
  have hsplit_exp :
      ∑ x : BitString n, (X x).toReal * Real.sqrt (1 - |polarizingStep α y x i|) =
        p * Real.sqrt (1 - |y i + α * (1 - a)|) +
          q * Real.sqrt (1 - |y i - α * (1 - a)|) := by
    rw [← Finset.sum_filter_add_sum_filter_not (univ : Finset (BitString n))
      (fun x => x i = false) (fun x => (X x).toReal * Real.sqrt (1 - |polarizingStep α y x i|)),
      hnot, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine sum_congr rfl fun x hx => ?_
      simp only [polarizingStep, (mem_filter.1 hx).2, signVal_false, mul_one, a]
    · refine sum_congr rfl fun x hx => ?_
      simp only [polarizingStep, (mem_filter.1 hx).2, signVal_true, mul_neg_one, a]
      ring_nf
  rw [hsplit_exp]
  change _ ≤ (1 - α ^ 2 / 16) * Real.sqrt (1 - a)
  rcases le_total 0 (y i) with hpos | hneg
  · have hy_eq : y i = a := (abs_of_nonneg hpos).symm
    exact weighted_sqrt_step_le hα0 hα1 hγα hy hp0 hq0 hpq_sum hμ_le
      (by rw [hy_eq, abs_of_nonneg (by nlinarith [abs_nonneg (y i)])]; linarith)
      (by rw [hy_eq]; linarith [le_abs_self (a - α * (1 - a))])
  · have hy_eq : y i = -a := by linarith [abs_of_nonpos hneg]
    rw [add_comm]
    exact weighted_sqrt_step_le hα0 hα1 hγα hy hq0 hp0 (by linarith) (by rwa [abs_sub_comm])
      (by rw [hy_eq, abs_of_nonpos (by nlinarith [abs_nonneg (y i)])]; linarith)
      (by rw [hy_eq]; linarith [neg_le_abs (-a + α * (1 - a))])

/-- Iterated polarization bound under singleton marginal bias: after `m` independent steps whose
coordinate-1 biases satisfy `|bias (D t) {i}| ≤ γ ≤ α / 16`, each coordinate satisfies
`𝔼[√(1 - |Y_m i|)] ≤ (1 - α² / 16) ^ m`. -/
theorem expect_sqrt_one_sub_abs_walkState_le_of_singleton_bias {n : ℕ} {α γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγα : γ ≤ α / 16) :
    ∀ {m : ℕ} (D : Fin m → PMF (BitString n))
      (_hbias : ∀ t i, |bias (D t) {i}| ≤ γ) (i : Fin n),
      ∑ steps : Fin m → BitString n,
          ((Probability.PMF.pi D) steps).toReal *
            Real.sqrt (1 - |polarizingWalkState α steps i|) ≤
        (1 - α ^ 2 / 16) ^ m
  | 0, D, _, i => by
    simp only [polarizingWalkState, Fin.foldl_zero, Pi.zero_apply, abs_zero, sub_zero,
      Real.sqrt_one, mul_one, pow_zero]
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [Probability.PMF.pi_apply]
    · intro x _ hx; exact absurd (Subsingleton.elim x Fin.elim0) hx
    · intro h; exact absurd (mem_univ _) h
  | m + 1, D, hbias, i => by
    rw [Probability.PMF.sum_pi_fin_succ_last_mul]
    simp_rw [polarizingWalkState_snoc]
    have hstep (prev : Fin m → BitString n) :
        ∑ last : BitString n,
            ((D (Fin.last m)) last).toReal *
              Real.sqrt (1 - |polarizingStep α (polarizingWalkState α prev) last i|) ≤
          (1 - α ^ 2 / 16) * Real.sqrt (1 - |polarizingWalkState α prev i|) :=
      expect_sqrt_one_sub_abs_polarizingStep_le hα0 hα1 hγα i
        (hbias (Fin.last m) i)
        (abs_polarizingWalkState_le_one hα0 hα1 prev i)
    calc ∑ prev : Fin m → BitString n,
            ((Probability.PMF.pi (fun t => D t.castSucc)) prev).toReal *
              ∑ last : BitString n,
                ((D (Fin.last m)) last).toReal *
                  Real.sqrt (1 - |polarizingStep α (polarizingWalkState α prev) last i|)
        ≤ ∑ prev : Fin m → BitString n,
            ((Probability.PMF.pi (fun t => D t.castSucc)) prev).toReal *
              ((1 - α ^ 2 / 16) * Real.sqrt (1 - |polarizingWalkState α prev i|)) :=
          sum_le_sum fun prev _ => mul_le_mul_of_nonneg_left (hstep prev) ENNReal.toReal_nonneg
      _ = (1 - α ^ 2 / 16) *
            ∑ prev : Fin m → BitString n,
              ((Probability.PMF.pi (fun t => D t.castSucc)) prev).toReal *
                Real.sqrt (1 - |polarizingWalkState α prev i|) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun prev _ => by ring
      _ ≤ (1 - α ^ 2 / 16) * (1 - α ^ 2 / 16) ^ m := by
          refine mul_le_mul_of_nonneg_left
            (expect_sqrt_one_sub_abs_walkState_le_of_singleton_bias hα0 hα1 hγα
              (fun t => D t.castSucc) (fun t j => hbias t.castSucc j) i) (by nlinarith)
      _ = (1 - α ^ 2 / 16) ^ (m + 1) := (pow_succ' _ m).symm

/-! ### Section 3: One-step Fourier telescoping and step-level polarizing PRG theorems -/

/-- One-step Fourier error bound at `0` for a function `g` with level-`k` `ℓ₁` growth
`L_{1, k}(g) ≤ B * t ^ k` (`k ≥ 1`) under a `γ`-biased step `X` scaled by `α ≥ 0` with
`α * t ≤ 1 / 2`. -/
theorem abs_expect_multilinearExt_scale_sub_zero_le {n : ℕ} {g : BitString n → ℝ}
    {B t α γ : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α) (hαt : α * t ≤ 1 / 2)
    (hγ : 0 ≤ γ) {X : PMF (BitString n)} (hX : IsSmallBias γ X)
    (hL1 : ∀ k, 1 ≤ k → fourierLevelL1 g k ≤ B * t ^ k) :
    |∑ x : BitString n, (X x).toReal * multilinearExt g (fun i => α * signVal (x i)) -
        multilinearExt g 0| ≤ γ * B := by
  have hexp :
      ∑ x : BitString n, (X x).toReal * multilinearExt g (fun i => α * signVal (x i)) =
        ∑ S : Finset (Fin n), fourierCoeff g S * α ^ #S * bias X S := by
    unfold multilinearExt
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, ← chi_eq_prod_signVal, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [bias, Finset.mul_sum]
    refine sum_congr rfl fun x _ => by ring
  rw [hexp, multilinearExt_zero, ← fourierCoeff_empty,
    ← Finset.add_sum_erase univ (fun S => fourierCoeff g S * α ^ #S * bias X S) (mem_univ ∅)]
  simp only [card_empty, pow_zero, mul_one, bias_empty, add_sub_cancel_left]
  have hsplit : (Finset.univ.erase ∅ : Finset (Finset (Fin n))) =
      (Finset.Icc 1 n).biUnion fun k =>
        (Finset.univ : Finset (Finset (Fin n))).filter fun S => #S = k := by
    ext S
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, mem_Icc, mem_filter, true_and]
    constructor
    · intro hS
      exact ⟨#S, ⟨Finset.card_pos.2 (ne_empty_iff_nonempty.1 hS),
        (card_le_univ S).trans_eq (Fintype.card_fin n)⟩, rfl⟩
    · rintro ⟨k, ⟨hk, _⟩, hk_eq⟩
      subst hk_eq
      exact (Finset.card_pos.1 (by omega)).ne_empty
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 n) : Set ℕ)
      (fun k => (Finset.univ : Finset (Finset (Fin n))).filter fun S => #S = k) := by
    intro a _ b _ hab
    simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
    intro S hSa hSb
    exact hab (hSa.symm.trans hSb)
  calc |∑ S ∈ univ.erase ∅, fourierCoeff g S * α ^ #S * bias X S|
      ≤ ∑ S ∈ univ.erase ∅, |fourierCoeff g S * α ^ #S * bias X S| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ univ.erase ∅, |fourierCoeff g S| * α ^ #S * γ := by
        refine sum_le_sum fun S hS => ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hα _)]
        exact mul_le_mul_of_nonneg_left
          (hX S (ne_empty_iff_nonempty.1 (mem_erase.1 hS).1))
          (mul_nonneg (abs_nonneg _) (pow_nonneg hα _))
    _ = γ * ∑ S ∈ univ.erase ∅, |fourierCoeff g S| * α ^ #S := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun S _ => by ring
    _ = γ * ∑ k ∈ Finset.Icc 1 n, α ^ k * fourierLevelL1 g k := by
        congr 1
        rw [hsplit, Finset.sum_biUnion hdisj]
        refine sum_congr rfl fun k _ => ?_
        rw [fourierLevelL1, Finset.mul_sum]
        refine sum_congr rfl fun S hS => ?_
        rw [(mem_filter.1 hS).2, mul_comm]
    _ ≤ γ * ∑ k ∈ Finset.Icc 1 n, α ^ k * (B * t ^ k) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) hγ
        exact mul_le_mul_of_nonneg_left (hL1 k (mem_Icc.1 hk).1) (pow_nonneg hα k)
    _ = γ * B * ∑ k ∈ Finset.Icc 1 n, (α * t) ^ k := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_pow]
        ring
    _ ≤ γ * B * ∑ k ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ k := by
        rcases hB.eq_or_lt with rfl | hBpos
        · simp
        · have ht : 0 ≤ t := by
            have h1 := (fourierLevelL1_nonneg g 1).trans (hL1 1 le_rfl)
            rw [pow_one] at h1
            nlinarith
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (mul_nonneg hγ hB)
          exact pow_le_pow_left₀ (mul_nonneg hα ht) hαt k
    _ ≤ γ * B * 1 := mul_le_mul_of_nonneg_left
        ((Finset.sum_Icc_half_pow n).trans_le (sub_le_self 1 (by positivity))) (mul_nonneg hγ hB)
    _ = γ * B := mul_one _

/-- One-step multilinear error bound from any point `y ∈ [-1, 1]ⁿ`:
if every restriction `f ∘ ρ.fill` satisfies `L_{1, k} ≤ B * t ^ k` (`k ≥ 1`), then a `γ`-biased
polarizing step changes `𝔼[multilinearExt f]` by at most `γ * B`. -/
theorem abs_expect_multilinearExt_polarizingStep_sub_le {n : ℕ} {f : BitString n → ℝ}
    {B t α γ : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α) (hαt : α * t ≤ 1 / 2)
    (hγ : 0 ≤ γ) {X : PMF (BitString n)} (hX : IsSmallBias γ X)
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1)
    (hL1 : ∀ ρ : PartialAssignment (Fin n), ∀ k, 1 ≤ k →
      fourierLevelL1 (f ∘ ρ.fill) k ≤ B * t ^ k) :
    |∑ x : BitString n, (X x).toReal * multilinearExt f (polarizingStep α y x) -
        multilinearExt f y| ≤ γ * B := by
  have h1 :
      ∑ x : BitString n, (X x).toReal * multilinearExt f (polarizingStep α y x) =
        ∑ ρ : PartialAssignment (Fin n),
          ((prodRestrictPMF y hy) ρ).toReal *
            ∑ x : BitString n,
              (X x).toReal * multilinearExt (f ∘ ρ.fill) (fun i => α * signVal (x i)) := by
    have hinner (x : BitString n) :
        multilinearExt f (polarizingStep α y x) =
          ∑ ρ : PartialAssignment (Fin n),
            ((prodRestrictPMF y hy) ρ).toReal *
              multilinearExt (f ∘ ρ.fill) (fun i => α * signVal (x i)) :=
      (multilinearExt_polarizingStep_eq_expect_restrict f hy α (fun i => signVal (x i))).symm
    simp_rw [hinner, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    refine sum_congr rfl fun x _ => by ring
  rw [h1, ← multilinearExt_eq_expect_restrict_zero f hy, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact Probability.PMF.abs_sum_toReal_mul_le_of_support (prodRestrictPMF y hy) fun ρ _ =>
    abs_expect_multilinearExt_scale_sub_zero_le hB hα hαt hγ hX (hL1 ρ)

/-- `m`-step multilinear telescoping bound for `polarizingWalkState` under a per-step fooling bound
`η`: if each step distribution `D s` changes `multilinearExt f` by at most `η` from every
`y ∈ [-1, 1]ⁿ`, then `|𝔼[multilinearExt f Y_m] - 𝔼_U[f]| ≤ m * η`. -/
theorem abs_expect_multilinearExt_walkState_sub_le_of_step {n : ℕ} {f : BitString n → ℝ}
    {α η : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∀ {m : ℕ} (D : Fin m → PMF (BitString n))
      (_hstep : ∀ s (y : Fin n → ℝ), (∀ i, |y i| ≤ 1) →
        |∑ x : BitString n, (D s x).toReal * multilinearExt f (polarizingStep α y x) -
          multilinearExt f y| ≤ η),
      |∑ steps : Fin m → BitString n,
          ((Probability.PMF.pi D) steps).toReal *
            multilinearExt f (polarizingWalkState α steps) -
        𝔼 x, f x| ≤ (m : ℝ) * η
  | 0, D, _ => by
    simp only [polarizingWalkState, Fin.foldl_zero, Nat.cast_zero, zero_mul]
    rw [Finset.sum_eq_single Fin.elim0]
    · simp only [Probability.PMF.pi_apply, Finset.univ_eq_empty, Finset.prod_empty,
        ENNReal.toReal_one, one_mul, multilinearExt_zero, sub_self, abs_zero, le_refl]
    · intro x _ hx; exact absurd (Subsingleton.elim x Fin.elim0) hx
    · intro h; exact absurd (mem_univ _) h
  | m + 1, D, hstep => by
    rw [Probability.PMF.sum_pi_fin_succ_last_mul]
    simp_rw [polarizingWalkState_snoc]
    set Pprev := Probability.PMF.pi (fun s : Fin m => D s.castSucc)
    have hih := abs_expect_multilinearExt_walkState_sub_le_of_step hα0 hα1
      (fun s => D s.castSucc) (fun s => hstep s.castSucc)
    have hstep_diff :
        |∑ prev : Fin m → BitString n,
            (Pprev prev).toReal *
              ∑ last : BitString n,
                ((D (Fin.last m)) last).toReal *
                  multilinearExt f (polarizingStep α (polarizingWalkState α prev) last) -
          ∑ prev : Fin m → BitString n,
            (Pprev prev).toReal * multilinearExt f (polarizingWalkState α prev)| ≤ η := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [← mul_sub]
      exact Probability.PMF.abs_sum_toReal_mul_le_of_support Pprev fun prev _ =>
        hstep (Fin.last m) _ (abs_polarizingWalkState_le_one hα0 hα1 prev)
    have htri := abs_sub_le
      (∑ prev : Fin m → BitString n,
        (Pprev prev).toReal *
          ∑ last : BitString n,
            ((D (Fin.last m)) last).toReal *
              multilinearExt f (polarizingStep α (polarizingWalkState α prev) last))
      (∑ prev : Fin m → BitString n,
        (Pprev prev).toReal * multilinearExt f (polarizingWalkState α prev))
      (𝔼 x, f x)
    cast_linarith

/-- **Distribution-level polarizing random walk error bound under singleton bias and per-step
error**: for any `f : BitString n → ℝ` with `|f x| ≤ 1`, step size `0 ≤ α ≤ 1`, and `m`
independent step distributions `D` with singleton biases `|bias (D s) {i}| ≤ γ ≤ α / 16` and
single-step multilinear error at most `η`:
`|(𝔼[f (polarizingWalkOfSteps α steps)]) - 𝔼_U[f]| ≤ m * η + n * (1 - α² / 16) ^ m`. -/
theorem polarizingWalk_abs_expect_sub_le_add_pow_of_step {n m : ℕ} {f : BitString n → ℝ}
    {α γ η : ℝ} (hf : ∀ x, |f x| ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγα : γ ≤ α / 16)
    (D : Fin m → PMF (BitString n))
    (hbias : ∀ s i, |bias (D s) {i}| ≤ γ)
    (hstep : ∀ s (y : Fin n → ℝ), (∀ i, |y i| ≤ 1) →
      |∑ x : BitString n, (D s x).toReal * multilinearExt f (polarizingStep α y x) -
        multilinearExt f y| ≤ η) :
    |∑ steps : Fin m → BitString n,
        ((Probability.PMF.pi D) steps).toReal * f (polarizingWalkOfSteps α steps) - 𝔼 x, f x| ≤
      (m : ℝ) * η + (n : ℝ) * (1 - α ^ 2 / 16) ^ m := by
  have htel := abs_expect_multilinearExt_walkState_sub_le_of_step hα0 hα1 D hstep
  have hround_pt (steps : Fin m → BitString n) :
      |f (polarizingWalkOfSteps α steps) - multilinearExt f (polarizingWalkState α steps)| ≤
        ∑ i : Fin n, Real.sqrt (1 - |polarizingWalkState α steps i|) := by
    have hbd := abs_polarizingWalkState_le_one hα0 hα1 steps
    have hsign_bd : ∀ i : Fin n, |signVal (roundSign (polarizingWalkState α steps) i)| ≤ 1 :=
      fun i => by rw [abs_signVal]
    rw [polarizingWalkOfSteps, ← multilinearExt_signVal f]
    refine (abs_multilinearExt_sub_le hf hbd hsign_bd).trans ?_
    rw [one_mul]
    refine sum_le_sum fun i _ => ?_
    rw [abs_signVal_roundSign_sub hbd i]
    have h0 : 0 ≤ 1 - |polarizingWalkState α steps i| := sub_nonneg.2 (hbd i)
    have h1 : 1 - |polarizingWalkState α steps i| ≤ 1 := by
      linarith [abs_nonneg (polarizingWalkState α steps i)]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hround :
      |∑ steps : Fin m → BitString n,
          ((Probability.PMF.pi D) steps).toReal * f (polarizingWalkOfSteps α steps) -
        ∑ steps : Fin m → BitString n,
          ((Probability.PMF.pi D) steps).toReal *
            multilinearExt f (polarizingWalkState α steps)| ≤
        (n : ℝ) * (1 - α ^ 2 / 16) ^ m := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ steps : Fin m → BitString n,
            (((Probability.PMF.pi D) steps).toReal * f (polarizingWalkOfSteps α steps) -
              ((Probability.PMF.pi D) steps).toReal *
                multilinearExt f (polarizingWalkState α steps))|
        ≤ ∑ steps : Fin m → BitString n,
            ((Probability.PMF.pi D) steps).toReal *
              |f (polarizingWalkOfSteps α steps) -
                multilinearExt f (polarizingWalkState α steps)| := by
          refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun steps _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ ∑ steps : Fin m → BitString n,
            ((Probability.PMF.pi D) steps).toReal *
              ∑ i : Fin n, Real.sqrt (1 - |polarizingWalkState α steps i|) :=
          sum_le_sum fun steps _ =>
            mul_le_mul_of_nonneg_left (hround_pt steps) ENNReal.toReal_nonneg
      _ = ∑ i : Fin n,
            ∑ steps : Fin m → BitString n,
              ((Probability.PMF.pi D) steps).toReal *
                Real.sqrt (1 - |polarizingWalkState α steps i|) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ _i : Fin n, (1 - α ^ 2 / 16) ^ m :=
          sum_le_sum fun i _ =>
            expect_sqrt_one_sub_abs_walkState_le_of_singleton_bias hα0 hα1 hγα D hbias i
      _ = (n : ℝ) * (1 - α ^ 2 / 16) ^ m := by simp
  have htri := abs_sub_le
    (∑ steps : Fin m → BitString n,
      ((Probability.PMF.pi D) steps).toReal * f (polarizingWalkOfSteps α steps))
    (∑ steps : Fin m → BitString n,
      ((Probability.PMF.pi D) steps).toReal * multilinearExt f (polarizingWalkState α steps))
    (𝔼 x, f x)
  linarith

/-- **Distribution-level polarizing random walk error bound** (step after
[ChattopadhyayHatamiHosseiniLovett2019]): for any `f : BitString n → ℝ` bounded by `|f x| ≤ 1`
whose coordinate restrictions all satisfy `fourierLevelL1 (f ∘ ρ.fill) k ≤ B * t ^ k` (`k ≥ 1`),
and any `m` independent `γ`-biased step distributions `D` with `0 ≤ α ≤ 1`, `α * t ≤ 1 / 2`, and
`0 ≤ γ ≤ α / 16`:
`|(𝔼[f (polarizingWalkOfSteps α steps)]) - 𝔼_U[f]| ≤ m * γ * B + n * (1 - α² / 16) ^ m`. -/
theorem polarizingWalk_abs_expect_sub_le_add_pow {n m : ℕ} {f : BitString n → ℝ}
    {B t α γ : ℝ} (hf : ∀ x, |f x| ≤ 1) (hB : 0 ≤ B)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hαt : α * t ≤ 1 / 2)
    (hγ0 : 0 ≤ γ) (hγα : γ ≤ α / 16)
    (D : Fin m → PMF (BitString n)) (hD : ∀ s, IsSmallBias γ (D s))
    (hL1 : ∀ ρ : PartialAssignment (Fin n), ∀ k, 1 ≤ k →
      fourierLevelL1 (f ∘ ρ.fill) k ≤ B * t ^ k) :
    |∑ steps : Fin m → BitString n,
        ((Probability.PMF.pi D) steps).toReal * f (polarizingWalkOfSteps α steps) - 𝔼 x, f x| ≤
      (m : ℝ) * (γ * B) + (n : ℝ) * (1 - α ^ 2 / 16) ^ m :=
  polarizingWalk_abs_expect_sub_le_add_pow_of_step hf hα0 hα1 hγα D
    (fun s i => hD s {i} (singleton_nonempty i))
    (fun s _ hy => abs_expect_multilinearExt_polarizingStep_sub_le hB hα0 hαt hγ0 (hD s) hy hL1)

/-- **Step-level distribution polarizing random walk PRG bound** after
[ChattopadhyayHatamiHosseiniLovett2019] (not that paper's full seed-length-optimal fractional PRG
theorem, tracked in [#12049](https://github.com/cslib-community/cslib-frontier/issues/12049)): for
`n ≥ 1`, `m ≥ 1`, and any `f : BitString n → ℝ` with `|f| ≤ 1` whose restrictions satisfy
`L_{1, k}(f ∘ ρ.fill) ≤ B * t ^ k` (`k ≥ 1`, `1 ≤ t`), setting `α = 1 / (2 * t)`,
`m ≥ (64 * t²) * log (2 * n / ε)`, and independent `γ`-biased distributions `D` with
`γ ≤ min (α / 16) (ε / (2 * m * (B + 1)))`, the walk distribution `ε`-fools `f`. -/
theorem polarizingWalk_abs_expect_sub_le {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {f : BitString n → ℝ}
    {B t ε γ : ℝ} (hf : ∀ x, |f x| ≤ 1) (ht : 1 ≤ t) (hε : 0 < ε)
    (hm_ge : (64 * t ^ 2) * Real.log (2 * (n : ℝ) / ε) ≤ (m : ℝ))
    (hγ1 : γ ≤ (1 / (2 * t)) / 16)
    (hγ2 : γ ≤ ε / (2 * (m : ℝ) * (B + 1)))
    (D : Fin m → PMF (BitString n)) (hD : ∀ s, IsSmallBias γ (D s))
    (hL1 : ∀ ρ : PartialAssignment (Fin n), ∀ k, 1 ≤ k →
      fourierLevelL1 (f ∘ ρ.fill) k ≤ B * t ^ k) :
    Fools ((Probability.PMF.pi D).map (polarizingWalkOfSteps (1 / (2 * t)))) ε f := by
  rw [Fools, Probability.PMF.sum_map_mul]
  have hB : 0 ≤ B := by
    have h1 := (fourierLevelL1_nonneg
      (f ∘ (PartialAssignment.empty : PartialAssignment (Fin n)).fill) 1).trans
      (hL1 PartialAssignment.empty 1 le_rfl)
    simp only [pow_one] at h1
    nlinarith
  have hγ0 : 0 ≤ γ :=
    (abs_nonneg _).trans (hD ⟨0, hm⟩ {⟨0, hn⟩} (singleton_nonempty _))
  let α : ℝ := 1 / (2 * t)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hαt : α * t ≤ 1 / 2 := by
    dsimp only [α]
    field_simp
    exact le_rfl
  have hraw := polarizingWalk_abs_expect_sub_le_add_pow hf hB hα0 hα1 hαt hγ0 hγ1 D hD hL1
  have hpart1 : (m : ℝ) * (γ * B) ≤ ε / 2 := by
    have hmR : (0 : ℝ) < m := by cast_linarith
    have hB1 : (0 : ℝ) < B + 1 := by linarith
    calc (m : ℝ) * (γ * B)
        ≤ (m : ℝ) * ((ε / (2 * (m : ℝ) * (B + 1))) * B) := by gcongr
      _ = (ε / 2) * (B / (B + 1)) := by field_simp
      _ ≤ (ε / 2) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (by linarith) hB1.le) (by positivity)
      _ = ε / 2 := mul_one _
  have hpart2 : (n : ℝ) * (1 - α ^ 2 / 16) ^ m ≤ ε / 2 := by
    have hn_pos : (0 : ℝ) < n := by cast_linarith
    have harg : (m : ℝ) * -(α ^ 2 / 16) ≤ -Real.log (2 * (n : ℝ) / ε) := by
      have hα2 : α ^ 2 / 16 = 1 / (64 * t ^ 2) := by
        dsimp only [α]
        field_simp
        ring
      rw [hα2, mul_neg, mul_one_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
      linarith
    calc (n : ℝ) * (1 - α ^ 2 / 16) ^ m
        ≤ (n : ℝ) * (Real.exp (-(α ^ 2 / 16))) ^ m :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by nlinarith) (by linarith [Real.add_one_le_exp (-(α ^ 2 / 16))]) m)
            hn_pos.le
      _ = (n : ℝ) * Real.exp ((m : ℝ) * -(α ^ 2 / 16)) := by rw [Real.exp_natCast_mul]
      _ ≤ (n : ℝ) * Real.exp (-Real.log (2 * (n : ℝ) / ε)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 harg) hn_pos.le
      _ = (n : ℝ) * (2 * (n : ℝ) / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = ε / 2 := by field_simp
  linarith

/-! ### Section 4: Seeded product distribution bridge -/

/-- **Step-level seeded polarizing random walk PRG theorem** using independent `γ`-biased steps,
after [ChattopadhyayHatamiHosseiniLovett2019] (not that paper's full seed-length-optimal theorem
via truncated/almost-`k`-wise fractional PRGs, tracked in
[#12049](https://github.com/cslib-community/cslib-frontier/issues/12049)): for `n ≥ 1` and `m ≥ 1`,
running `polarizingWalk (1 / (2 * t)) stepGen` on `m` independent uniform seeds `Fin m → σ` where
each `stepGen s` is `γ`-biased (`γ ≤ min (1 / (32 * t)) (ε / (2 * m * (B + 1)))`) `ε`-fools every
`|f| ≤ 1` whose coordinate restrictions `f ∘ ρ.fill` satisfy `L_{1, k} ≤ B * t ^ k` (`k ≥ 1`).

Instantiating each step with a full-length AGHP small-bias sample (`SmallBias.Powering`) yields
seed length `O(t² · log(n / ε) · log(n · t · (B + 1) / ε))`, weaker than the
`O(t² · log(n / ε) · (log log n + log(B / ε)))` bound of [ChattopadhyayHatamiHosseiniLovett2019]
tracked in [#12049](https://github.com/cslib-community/cslib-frontier/issues/12049). -/
theorem fools_polarizingWalk_of_isSmallBias {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {σ : Type*} [Fintype σ] [Nonempty σ]
    {f : BitString n → ℝ} {B t ε γ : ℝ} (hf : ∀ x, |f x| ≤ 1) (ht : 1 ≤ t)
    (hε : 0 < ε)
    (hm_ge : (64 * t ^ 2) * Real.log (2 * (n : ℝ) / ε) ≤ (m : ℝ))
    (hγ1 : γ ≤ (1 / (2 * t)) / 16) (hγ2 : γ ≤ ε / (2 * (m : ℝ) * (B + 1)))
    (stepGen : Fin m → σ → BitString n)
    (hgen : ∀ s, IsSmallBias γ ((PMF.uniformOfFintype σ).map (stepGen s)))
    (hL1 : ∀ ρ : PartialAssignment (Fin n), ∀ k, 1 ≤ k →
      fourierLevelL1 (f ∘ ρ.fill) k ≤ B * t ^ k) :
    Fools ((PMF.uniformOfFintype (Fin m → σ)).map (polarizingWalk (1 / (2 * t)) stepGen)) ε f := by
  have hmap :
      (PMF.uniformOfFintype (Fin m → σ)).map (polarizingWalk (1 / (2 * t)) stepGen) =
        (Probability.PMF.pi (fun s => (PMF.uniformOfFintype σ).map (stepGen s))).map
          (polarizingWalkOfSteps (1 / (2 * t))) := by
    rw [Probability.PMF.pi_map, Probability.PMF.pi_uniformOfFintype, PMF.map_comp]
    rfl
  rw [hmap]
  exact polarizingWalk_abs_expect_sub_le hn hm hf ht hε hm_ge hγ1 hγ2 _ hgen hL1

end Cslib.Probability.PolarizingWalk
