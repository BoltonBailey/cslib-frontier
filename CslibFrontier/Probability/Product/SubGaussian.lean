/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.SubGaussian
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Sub-Gaussian moment-generating functions under finite product laws

Sub-Gaussian moment-generating bounds, single-coordinate Chernoff tails, and coordinatewise union
bounds under the independent finite product `Cslib.Probability.PMF.pi` (read through
`PMF.toMeasure`) and finite `PMF`s:

* A weighted sum of coordinate functions, each sub-Gaussian with variance proxy `c`, with weights
  bounded by `W` in absolute value, is sub-Gaussian with variance proxy `card ι * W ^ 2 * c`. The
  exact proxy `∑ i, w i ^ 2 * c` is `ProbabilityTheory.hasSubgaussianMGF_sum_mul_measurePi`; the
  uniform bound is what a caller has when the weights depend on data and only their size is known.
* Adaptive additivity along `Fin.snoc`: if a function of `k + 1` independent coordinates is
  `X init + Y init last`, where `X` is `c₁`-sub-Gaussian under the law of the first `k`
  coordinates and `Y init` is `c₂`-sub-Gaussian under the law of the last coordinate for every
  value `init` of the first `k`, then it is `(c₁ + c₂)`-sub-Gaussian under the product law. The
  last summand may depend on the earlier coordinates in any way; only its conditional proxy is
  uniform. Iterating gives sums of adapted increments with arbitrary conditional proxies.
  Mathlib's `ProbabilityTheory.Kernel.HasSubgaussianMGF.add_compProd` and
  `ProbabilityTheory.HasSubgaussianMGF.add_of_hasCondSubgaussianMGF` state the same additivity for
  Markov kernels and conditional expectations, and
  `CslibFrontier.Foundations.Probability.AzumaPi` assumes bounded increments; here the finite
  product makes the proof a finite sum.
* Single-coordinate Chernoff tails (`toOuterMeasure_abs_ge_toReal_le`), entrywise `ℓ_∞` union
  bounds (`toOuterMeasure_pi_exists_gt_le`, `toOuterMeasure_map_pi_le_of_subgaussian`), and
  sub-Gaussianity of a fair `±1` coin (`hasSubgaussianMGF_fairBoolCoin`).

## Main results

* `Cslib.Probability.PMF.hasSubgaussianMGF_pi_sum_mul`: weighted sums with bounded weights.
* `Cslib.Probability.PMF.hasSubgaussianMGF_pi_snoc`: adaptive additivity along `Fin.snoc`.
* `Cslib.Probability.PMF.toOuterMeasure_abs_ge_toReal_le`: single-coordinate Chernoff tail for
  real-valued sub-Gaussian laws.
* `Cslib.Probability.PMF.toOuterMeasure_pi_exists_gt_le`: generic coordinatewise `ℓ_∞` union bound
  under `PMF.pi`.
* `Cslib.Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian`: entrywise `ℓ_∞` union bound for
  pushforwards of independent sub-Gaussian laws.
* `Cslib.Probability.PMF.hasSubgaussianMGF_fairBoolCoin`: `1 ^ 2`-sub-Gaussianity of a uniform
  `±1` coin.
-/

public section

namespace Cslib.Probability.PMF

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Weighted sums with bounded weights under a finite product law**: if every coordinate
function `f i` is `c`-sub-Gaussian under `p i` and `|w i| ≤ W` for every `i`, then
`∑ i, w i * f i (x i)` is sub-Gaussian with variance proxy `card ι * W ^ 2 * c` under `pi p`. -/
theorem hasSubgaussianMGF_pi_sum_mul {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i))
    {f : ∀ i, α i → ℝ} {c : ℝ≥0} (hf : ∀ i, HasSubgaussianMGF (f i) c (p i).toMeasure)
    (w : ι → ℝ) {W : ℝ≥0} (hw : ∀ i, |w i| ≤ W) :
    HasSubgaussianMGF (fun x : ∀ i, α i => ∑ i, w i * f i (x i)) (Fintype.card ι * W ^ 2 * c)
      (pi p).toMeasure := by
  rw [toMeasure_pi]
  refine Cslib.ForMathlib.ProbabilityTheory.HasSubgaussianMGF.mono
    (hasSubgaussianMGF_sum_mul_measurePi hf w) ?_
  calc ∑ i, NNReal.mk (w i ^ 2) (sq_nonneg (w i)) * c ≤ ∑ _i : ι, W ^ 2 * c := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ c.coe_nonneg
        rw [← NNReal.coe_le_coe, NNReal.coe_mk, NNReal.coe_pow]
        have hsq := pow_le_pow_left₀ (abs_nonneg (w i)) (hw i) 2
        rwa [sq_abs] at hsq
    _ = Fintype.card ι * W ^ 2 * c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **Adaptive sub-Gaussian additivity along `Fin.snoc`**: if `F (Fin.snoc init last)` splits as
`X init + Y init last`, where `X` is `c₁`-sub-Gaussian under the product of the first `k`
coordinate laws and `Y init` is `c₂`-sub-Gaussian under the last coordinate law for every `init`,
then `F` is `(c₁ + c₂)`-sub-Gaussian under the full product law. The last summand may depend on
`init`. -/
theorem hasSubgaussianMGF_pi_snoc {k : ℕ} {α : Fin (k + 1) → Type*} [∀ i, Finite (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i))
    {F : (∀ i, α i) → ℝ} {X : (∀ r : Fin k, α r.castSucc) → ℝ}
    {Y : (∀ r : Fin k, α r.castSucc) → α (Fin.last k) → ℝ} {c₁ c₂ : ℝ≥0}
    (hF : ∀ init last, F (Fin.snoc init last) = X init + Y init last)
    (hX : HasSubgaussianMGF X c₁ (pi fun r : Fin k => p r.castSucc).toMeasure)
    (hY : ∀ init, HasSubgaussianMGF (Y init) c₂ (p (Fin.last k)).toMeasure) :
    HasSubgaussianMGF F (c₁ + c₂) (pi p).toMeasure where
  integrable_exp_mul _ := Integrable.of_finite
  mgf_le t := by
    let _ (i : Fin (k + 1)) : Fintype (α i) := Fintype.ofFinite (α i)
    have hstep (init : ∀ r : Fin k, α r.castSucc) :
        ∑ last, (p (Fin.last k) last).toReal * Real.exp (t * F (Fin.snoc init last)) ≤
          Real.exp (t * X init) * Real.exp (c₂ * t ^ 2 / 2) := by
      have h := (hY init).mgf_le t
      rw [mgf, integral_toMeasure_fintype] at h
      simp_rw [hF, mul_add, Real.exp_add, mul_left_comm _ (Real.exp (t * X init)),
        ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    have h₁ := hX.mgf_le t
    rw [mgf, integral_toMeasure_fintype] at h₁
    rw [mgf, integral_toMeasure_fintype, sum_pi_fin_succ_last_mul]
    calc _ ≤ ∑ init, (pi (fun r : Fin k => p r.castSucc) init).toReal *
            (Real.exp (t * X init) * Real.exp (c₂ * t ^ 2 / 2)) :=
          Finset.sum_le_sum fun init _ =>
            mul_le_mul_of_nonneg_left (hstep init) ENNReal.toReal_nonneg
      _ ≤ Real.exp (c₁ * t ^ 2 / 2) * Real.exp (c₂ * t ^ 2 / 2) := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
      _ = Real.exp (↑(c₁ + c₂) * t ^ 2 / 2) := by
          rw [← Real.exp_add, NNReal.coe_add]
          ring_nf

/-- Single-coordinate Chernoff tail for a real-valued sub-Gaussian law with variance proxy `c` at
threshold `t ≥ 0`: `Pr[t ≤ |X x|] ≤ 2 * exp (-t² / (2 * c))`. At `c = 0`, Lean's division gives
`-t² / 0 = 0`, so the bound is the trivial `2 * exp 0 = 2`. -/
theorem toOuterMeasure_abs_ge_toReal_le {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ν : PMF Ω) (X : Ω → ℝ) (c : ℝ≥0) {t : ℝ} (ht : 0 ≤ t)
    (h : HasSubgaussianMGF X c ν.toMeasure) :
    (ν.toOuterMeasure {x | t ≤ |X x|}).toReal ≤ 2 * Real.exp (-t ^ 2 / (2 * (c : ℝ))) := by
  have h' := h.measure_abs_ge_le ht
  rwa [measureReal_toMeasure_eq_toOuterMeasure] at h'

/-- Generic coordinatewise `ℓ_∞` union bound for a pushforward of `PMF.pi μ`: derives from
`toOuterMeasure_pi_exists_le` on the event `{x | B + 1 ≤ |val x|}` when every coordinate tail has
probability at most `δ`. -/
theorem toOuterMeasure_pi_exists_gt_le {ι Ω β : Type*} [Fintype ι] [Finite Ω]
    (μ : ι → PMF Ω) (val : Ω → ℤ) (B : ℕ) (δ : ℝ)
    (htail : ∀ idx, ((μ idx).toOuterMeasure {x | ((B + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|}).toReal ≤ δ)
    (φ : (ι → Ω) → β) (E : Set β) (hE : ∀ ω, φ ω ∈ E → ¬ ∀ idx, |val (ω idx)| ≤ (B : ℤ)) :
    ((pi μ).map φ).toOuterMeasure E ≤ Real.toNNReal ((Fintype.card ι : ℝ) * δ) := by
  let bad (_idx : ι) : Set Ω := {x | ((B + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|}
  have hsub : φ ⁻¹' E ⊆ {ω | ∃ idx, ω idx ∈ bad idx} := fun ω hω => by
    obtain ⟨idx, hidx⟩ := not_forall.mp (hE ω hω)
    exact ⟨idx, show ((B + 1 : ℕ) : ℝ) ≤ |(val (ω idx) : ℝ)| from by
      exact_mod_cast show (B : ℤ) + 1 ≤ |val (ω idx)| by omega⟩
  have hmono : ((pi μ).map φ).toOuterMeasure E ≤
      (pi μ).toOuterMeasure {ω | ∃ idx, ω idx ∈ bad idx} := by
    rw [PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.OuterMeasure.mono _ hsub
  have hsum := toOuterMeasure_pi_exists_le μ bad
  ennreal_to_real at hmono hsum
  rw [← ENNReal.ofReal_toReal (toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((hmono.trans hsum).trans
    ((Finset.sum_le_sum fun idx _ => htail idx).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))

/-- Entrywise `ℓ_∞` union bound for a pushforward of an independent product of sub-Gaussian
integer coefficient laws: any event forcing some coordinate above `B` has probability at most
`card ι * (2 * exp (-(B + 1)² / (2 * σ²)))`. -/
theorem toOuterMeasure_map_pi_le_of_subgaussian {ι Ω β : Type*} [Fintype ι] [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : ι → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0)
    (B : ℕ) (hsub : ∀ idx, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ idx).toMeasure)
    (φ : (ι → Ω) → β) (E : Set β) (hE : ∀ ω, φ ω ∈ E → ¬ ∀ idx, |val (ω idx)| ≤ (B : ℤ)) :
    ((pi μ).map φ).toOuterMeasure E ≤
      Real.toNNReal ((Fintype.card ι : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) :=
  toOuterMeasure_pi_exists_gt_le μ val B _
    (fun idx => by
      simpa only [NNReal.coe_pow] using
        toOuterMeasure_abs_ge_toReal_le (μ idx) (fun x => (val x : ℝ)) (σ ^ 2)
          (Nat.cast_nonneg (B + 1)) (hsub idx))
    φ E hE

/-- A fair `±1` coin (`Bool → if x then 1 else -1`) is sub-Gaussian with variance proxy `1 ^ 2`
under `PMF.uniformOfFintype Bool`. -/
theorem hasSubgaussianMGF_fairBoolCoin :
    HasSubgaussianMGF (fun x : Bool => ((if x then 1 else -1 : ℤ) : ℝ)) (1 ^ 2)
      (PMF.uniformOfFintype Bool).toMeasure := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -1) (b := 1)
    (X := fun x : Bool => ((if x then 1 else -1 : ℤ) : ℝ))
    (μ := (PMF.uniformOfFintype Bool).toMeasure) (measurable_of_finite _).aemeasurable
    (ae_of_all _ fun x => by cases x <;> norm_num) (by
      rw [PMF.integral_eq_sum]
      simp [PMF.uniformOfFintype_apply])
  rwa [show ((‖(1 : ℝ) - -1‖₊ / 2) ^ 2 : ℝ≥0) = 1 ^ 2 from NNReal.eq (by norm_num)] at h

end Cslib.Probability.PMF
