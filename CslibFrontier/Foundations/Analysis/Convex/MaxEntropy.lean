/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis

/-!
# Maximum-entropy distributions on finite standard simplices

On a finite standard simplex `Convexity.StdSimplex ℝ X`, Shannon entropy
`τ ↦ ∑ s : X, Real.negMulLog (τ.weights s)` has infinite right derivative at `0⁺`, so any
maximizer over a segment-closed set puts strictly positive mass on every coordinate charged by a
feasible witness (`Cslib.ForMathlib.Convexity.StdSimplex.pos_of_isMaxOn_shannonEntropy`). On the
linear fiber `{τ | A τ.weights = A τStar.weights}` of any linear map `A : (X → ℝ) →ₗ[ℝ] E`, every
strictly positive Shannon-entropy maximizer admits an exponential-family (Gibbs) factorization
`τStar.weights s = Real.exp (η (A (Pi.single s 1))) / Z`
(`Cslib.ForMathlib.Convexity.StdSimplex.exists_dual_exp_of_isMaxOn_shannonEntropy_fiber`).

## Main results

* `Cslib.ForMathlib.Convexity.StdSimplex.pos_of_isMaxOn_shannonEntropy`: coordinate-wise strict
  positivity of a Shannon-entropy maximizer on a segment-closed subset of the finite standard
  simplex.
* `Cslib.ForMathlib.Convexity.StdSimplex.exists_dual_exp_of_isMaxOn_shannonEntropy_fiber`:
  exponential-family / Gibbs factorization of a strictly positive Shannon-entropy maximizer on a
  linear fiber.
-/

public section

namespace Cslib.ForMathlib.Convexity.StdSimplex

open Finset _root_.Convexity _root_.Convexity.StdSimplex
open scoped Topology

/-- **Interiority of Shannon-entropy maximizers on convex simplex sets**: if `τStar` maximizes
Shannon entropy `∑ s, Real.negMulLog (τ.weights s)` on a set `K` containing the convex segment
between `τStar` and `τ₀`, then every coordinate receiving positive mass under `τ₀` also receives
positive mass under `τStar` (by the infinite right derivative of `Real.negMulLog` at `0⁺`). -/
theorem pos_of_isMaxOn_shannonEntropy {X : Type*} [Fintype X]
    {K : Set (StdSimplex ℝ X)} {τStar τ₀ : StdSimplex ℝ X}
    (hseg : ∀ (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
      _root_.Convexity.convexCombPair a b ha hb hab τStar τ₀ ∈ K)
    (hmax : IsMaxOn (fun τ : StdSimplex ℝ X =>
      ∑ s : X, Real.negMulLog (τ.weights s)) K τStar)
    {s₀ : X} (hs₀ : 0 < τ₀.weights s₀) :
    0 < τStar.weights s₀ := by
  classical
  by_contra hle
  have h0 : τStar.weights s₀ = 0 := le_antisymm (not_lt.mp hle) (τStar.weights_nonneg s₀)
  let HStar : ℝ := ∑ s : X, Real.negMulLog (τStar.weights s)
  have hH_nn : 0 ≤ HStar := sum_nonneg fun s _ =>
    Real.negMulLog_nonneg (τStar.weights_nonneg s) (τStar.weights_apply_le_one s)
  let t : ℝ := Real.exp (-(HStar + 1) / τ₀.weights s₀) / 2
  have ht_pos : 0 < t := by positivity
  have hexp_lt : Real.exp (-(HStar + 1) / τ₀.weights s₀) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hs₀)
  have ht_lt_one : t < 1 := by dsimp [t]; linarith
  let τt : StdSimplex ℝ X :=
    _root_.Convexity.convexCombPair (1 - t) t (by linarith) ht_pos.le (by ring) τStar τ₀
  have hrest_ge : (1 - t) * HStar ≤ ∑ s ∈ univ.erase s₀, Real.negMulLog (τt.weights s) := by
    have hH_erase : HStar = ∑ s ∈ univ.erase s₀, Real.negMulLog (τStar.weights s) := by
      dsimp only [HStar]
      rw [← add_sum_erase univ _ (mem_univ s₀), h0, Real.negMulLog_zero, zero_add]
    rw [hH_erase, mul_sum]
    refine sum_le_sum fun s _ => ?_
    have hconc := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (τStar.weights_nonneg s))
      (Set.mem_Ici.mpr (τ₀.weights_nonneg s)) (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
    have hnn : 0 ≤ t * Real.negMulLog (τ₀.weights s) :=
      mul_nonneg ht_pos.le (Real.negMulLog_nonneg (τ₀.weights_nonneg s) (τ₀.weights_apply_le_one s))
    simp only [τt, weights_convexCombPair, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hconc ⊢
    linarith
  have hlog_lt : Real.log (t * τ₀.weights s₀) < -(HStar + 1) / τ₀.weights s₀ := by
    real_log [t, τ₀.weights_apply_le_one s₀]
  have hmul : τ₀.weights s₀ * Real.log (t * τ₀.weights s₀) < -(HStar + 1) := by
    have := mul_lt_mul_of_pos_left hlog_lt hs₀
    rwa [mul_div_cancel₀ _ hs₀.ne'] at this
  have hmul' : t * (τ₀.weights s₀ * Real.log (t * τ₀.weights s₀)) < t * -(HStar + 1) :=
    mul_lt_mul_of_pos_left hmul ht_pos
  have hle_max : ∑ s : X, Real.negMulLog (τt.weights s) ≤ HStar :=
    hmax (hseg (1 - t) t (by linarith) ht_pos.le (by ring))
  rw [← add_sum_erase univ _ (mem_univ s₀)] at hle_max
  have hs₀_val : Real.negMulLog (τt.weights s₀) =
      -(t * (τ₀.weights s₀ * Real.log (t * τ₀.weights s₀))) := by
    simp only [τt, weights_convexCombPair, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, zero_add, Real.negMulLog]
    ring
  linarith

/-- **Exponential-family characterization of positive Shannon-entropy maximizers on a linear
fiber**: for any linear map `A : (X → ℝ) →ₗ[ℝ] E` on a finite type `X`, if a strictly positive
distribution `τStar` maximizes Shannon entropy `∑ s, Real.negMulLog (τ.weights s)` on its linear
fiber `{τ | A τ.weights = A τStar.weights}`, then `τStar` admits a Gibbs / exponential-family
factorization `τStar.weights s = Real.exp (η (A (Pi.single s 1))) / Z` with `η : Module.Dual ℝ E`
and `0 < Z`. -/
theorem exists_dual_exp_of_isMaxOn_shannonEntropy_fiber
    {X E : Type*} [Fintype X] [DecidableEq X] [AddCommGroup E] [Module ℝ E]
    (A : (X → ℝ) →ₗ[ℝ] E) {τStar : StdSimplex ℝ X}
    (hτStar_pos : ∀ s : X, 0 < τStar.weights s)
    (hmax : IsMaxOn (fun τ : StdSimplex ℝ X =>
      ∑ s : X, Real.negMulLog (τ.weights s)) {τ | A τ.weights = A τStar.weights} τStar) :
    ∃ (η : Module.Dual ℝ E) (Z : ℝ), 0 < Z ∧
      ∀ s : X, τStar.weights s = Real.exp (η (A (Pi.single s 1))) / Z := by
  let sumLin : (X → ℝ) →ₗ[ℝ] ℝ := (Pi.basisFun ℝ X).constr ℝ fun _ => (1 : ℝ)
  let B : (X → ℝ) →ₗ[ℝ] E × ℝ := A.prod sumLin
  let slope (s : X) : ℝ := -Real.log (τStar.weights s) - 1
  let φ : Module.Dual ℝ (X → ℝ) := (Pi.basisFun ℝ X).constr ℝ slope
  have hφ_ker : φ ∈ (LinearMap.ker B).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod_apply, Prod.mk_eq_zero] at hv
    obtain ⟨hvA, hvSum⟩ := hv
    have hvSum : ∑ s : X, v s = 0 := by
      have h := Module.piEquiv_apply_apply X ℝ ℝ (fun _ => (1 : ℝ)) v
      simp only [smul_eq_mul, mul_one] at h
      exact h.symm.trans hvSum
    let g : ℝ → ℝ := fun t => ∑ s : X, Real.negMulLog (τStar.weights s + t * v s)
    have hg_max : IsLocalMax g 0 := by
      have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ s : X, 0 ≤ τStar.weights s + t * v s :=
        Filter.eventually_all.mpr fun s =>
          have hc : ContinuousAt (fun t : ℝ => τStar.weights s + t * v s) 0 := by fun_prop
          hc.eventually_const_le (by simpa only [zero_mul, add_zero] using hτStar_pos s)
      rw [IsLocalMax, IsMaxFilter]
      filter_upwards [hnear] with t hw_nn
      have hw_sum : ∑ s : X, (τStar.weights s + t * v s) = 1 := by
        rw [sum_add_distrib, τStar.total_of_fintype, ← mul_sum, hvSum, mul_zero, add_zero]
      let τt : StdSimplex ℝ X := ofFintype _ hw_nn hw_sum
      have hτt_mem : A τt.weights = A τStar.weights := by
        change A ((τStar.weights : X → ℝ) + t • v) = A _
        rw [map_add, map_smul, hvA, smul_zero, add_zero]
      have hle : ∑ s : X, Real.negMulLog (τt.weights s) ≤
          ∑ s : X, Real.negMulLog (τStar.weights s) := hmax hτt_mem
      simpa only [g, τt, weights_ofFintype, zero_mul, add_zero] using hle
    have hg_deriv : HasDerivAt g (φ v) 0 := by
      have hterm (s : X) (_ : s ∈ (univ : Finset X)) :
          HasDerivAt (fun t : ℝ => Real.negMulLog (τStar.weights s + t * v s))
            (slope s * v s) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => τStar.weights s + t * v s) (v s) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v s)).const_add (τStar.weights s)
        have houter : HasDerivAt Real.negMulLog (slope s) (τStar.weights s + 0 * v s) := by
          simpa only [zero_mul, add_zero] using Real.hasDerivAt_negMulLog (hτStar_pos s).ne'
        exact houter.comp (0 : ℝ) hlin
      rw [show φ v = ∑ s : X, v s • slope s from Module.piEquiv_apply_apply X ℝ ℝ slope v]
      simpa only [smul_eq_mul, mul_comm] using HasDerivAt.fun_sum hterm
    exact hg_max.hasDerivAt_eq_zero hg_deriv
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ_ker
  obtain ⟨ψ, hψ⟩ := hφ_ker
  refine ⟨-(ψ.comp (LinearMap.inl ℝ E ℝ)), Real.exp (ψ (0, 1) + 1), Real.exp_pos _, fun s => ?_⟩
  have hdual : ψ (A (Pi.single s 1), 1) = -Real.log (τStar.weights s) - 1 := by
    have hev := congrArg (fun f : Module.Dual ℝ (X → ℝ) => f (Pi.basisFun ℝ X s)) hψ
    rw [LinearMap.dualMap_apply, Module.Basis.constr_basis] at hev
    dsimp only [B, sumLin, slope] at hev
    rwa [LinearMap.prod_apply, Function.prod_apply, Module.Basis.constr_basis,
      Pi.basisFun_apply] at hev
  have hsplit : ψ (A (Pi.single s 1), 1) = ψ (A (Pi.single s 1), 0) + ψ (0, 1) := by
    rw [← map_add]; simp
  have hpos := hτStar_pos s
  simp only [LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply]
  real_log [hdual, hsplit]

end Cslib.ForMathlib.Convexity.StdSimplex
