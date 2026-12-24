/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
public import CslibFrontier.Foundations.Analysis.Complex.HadamardFactorization
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Gamma.DigammaSeries
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Stark (1974) Lemmas 1 and 2: General Completed L-Function Bounds

This module formalizes Lemmas 1 and 2 of H. M. Stark's *Some Effective Cases of the Brauer–Siegel
Theorem* ([Stark1974], Section 2, pp. 137–139, Eqs. (5)–(7)) for general completed entire
`L`-functions of order at most one satisfying the functional equation `g(1 - s) = g(s)`.

## Main definitions

* `Cslib.NumberTheory.StarkSiegelZero.CompletedLData`: bundled hypotheses of [Stark1974] Lemma 1
  for `g(s) = α^(s/2) Γ(s/2)^a Γ((s+1)/2)^b Γ(s)^c f(s)`.
* `Cslib.NumberTheory.StarkSiegelZero.starkZeroRegion`: the exceptional-zero box
  `S = {s = σ + i t | 1 - σ ≤ (4 log d)⁻¹, |t| ≤ (4 log d)⁻¹}`.
* `Cslib.NumberTheory.StarkSiegelZero.starkConst`: Stark's explicit computable constant
  `c₃(c₁, c₂) = exp (21 / 8 + c₁ / 2 - (c₂ / 8) * (Γ'(1/2) / Γ(1/2)))` ([Stark1974], Eq. (7)).
* `Cslib.NumberTheory.StarkSiegelZero.starkZeroFactor`: the damping factor
  `E = (1 - β₀) / (σ₀ - β₀)` if `f` vanishes in `starkZeroRegion d`, and `1` otherwise.

## Main results

* `Cslib.NumberTheory.StarkSiegelZero.summable_pair_sub`: unconditional summability of the
  conjugate-paired reciprocal-zero series `p ↦ 1 / (s - p.val) + 1 / (s - conj p.val)` away from
  zeros of `D.g`.
* `Cslib.NumberTheory.StarkSiegelZero.stark_lemma_one`: [Stark1974], Section 2, Lemma 1, Eq. (5)
  (p. 137), in `HasSum` form certifying convergence alongside the value.
* `Cslib.NumberTheory.StarkSiegelZero.stark_lemma_one_tsum`: `tsum` corollary of
  `stark_lemma_one`.
* `Cslib.NumberTheory.StarkSiegelZero.stark_exceptional_zero_is_real`: any zero of `D.f` in
  `starkZeroRegion d` when unique there is real and lies in `(0, 1)`.
* `Cslib.NumberTheory.StarkSiegelZero.stark_lemma_two`: [Stark1974], Section 2, Lemma 2,
  Eqs. (6)–(7) (pp. 137–139).

## References

* [H. M. Stark, *Some Effective Cases of the Brauer–Siegel Theorem*, Invent. Math. 23 (1974),
  135–152][Stark1974]
-/

public section

noncomputable section

namespace Cslib.NumberTheory.StarkSiegelZero

open Complex Filter Set Topology
open Cslib.ForMathlib.Complex
open scoped BigOperators Real

/-! ## Real-axis digamma monotonicity and negativity on `(0, 5/4]` -/

private lemma ne_neg_natCast_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h
  have hre : z.re = -(m : ℝ) := by simpa using congrArg Complex.re h
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) (m : ℕ) : (x : ℂ) ≠ -(m : ℂ) :=
  ne_neg_natCast_of_re_pos (by simpa using hx) m

private lemma re_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    Complex.digamma (x : ℂ) = ((deriv Real.Gamma x / Real.Gamma x : ℝ) : ℂ) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -(m : ℂ) := ne_neg_natCast_of_pos hx
  have hC : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) (deriv Complex.Gamma (x : ℂ)) x :=
    (Complex.differentiableAt_Gamma (x : ℂ) hne).hasDerivAt.comp_ofReal
  have hR : HasDerivAt (fun t : ℝ => ((Real.Gamma t : ℝ) : ℂ))
      ((deriv Real.Gamma x : ℝ) : ℂ) x :=
    (Real.differentiableAt_Gamma fun m h => hne m (by exact_mod_cast h)).hasDerivAt.ofReal_comp
  have hfun : (fun t : ℝ => Complex.Gamma (t : ℂ)) = (fun t : ℝ => ((Real.Gamma t : ℝ) : ℂ)) :=
    funext Complex.Gamma_ofReal
  have hd : deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) :=
    hC.unique (hfun ▸ hR)
  rw [Complex.digamma_def, logDeriv_apply, hd, Complex.Gamma_ofReal]
  push_cast
  rfl

private lemma hasSum_real_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x))
      (deriv Real.Gamma x / Real.Gamma x + Real.eulerMascheroniConstant) := by
  have hC := Complex.reCLM.hasSum (hasSum_digamma (ne_neg_natCast_of_pos hx))
  convert hC using 1
  · ext n
    simp only [Complex.reCLM_apply, Complex.sub_re, one_div]
    rw [show ((n : ℂ) + 1)⁻¹ = (((n : ℝ) + 1)⁻¹ : ℝ) by push_cast; rfl,
      show ((n : ℂ) + (x : ℂ))⁻¹ = (((n : ℝ) + x)⁻¹ : ℝ) by push_cast; rfl,
      Complex.ofReal_re, Complex.ofReal_re]
  · simp [re_digamma_of_pos hx]

private lemma monotoneOn_logDeriv_realGamma :
    MonotoneOn (fun x : ℝ => deriv Real.Gamma x / Real.Gamma x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hsx := hasSum_real_digamma_of_pos hx
  have hsy := hasSum_real_digamma_of_pos hy
  have hle : ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + x)) ≤
      ∑' n : ℕ, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + y)) := by
    refine hsx.summable.tsum_le_tsum (fun n => ?_) hsy.summable
    have hnx : 0 < (n : ℝ) + x := by linarith [Nat.cast_nonneg (α := ℝ) n, mem_Ioi.mp hx]
    gcongr
  linarith [hsx.tsum_eq, hsy.tsum_eq]

private lemma logDeriv_realGamma_neg_of_le_five_fourths {x : ℝ} (hx : 0 < x) (hx5 : x ≤ 5 / 4) :
    deriv Real.Gamma x / Real.Gamma x < 0 := by
  have hmono : deriv Real.Gamma x / Real.Gamma x ≤
      deriv Real.Gamma (5 / 4) / Real.Gamma (5 / 4) :=
    monotoneOn_logDeriv_realGamma hx (by norm_num) hx5
  suffices h54 : deriv Real.Gamma (5 / 4) / Real.Gamma (5 / 4) < 0 from hmono.trans_lt h54
  have hs := hasSum_real_digamma_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have htel : HasSum (fun k : ℕ => 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun k => sub_nonneg.mpr ?_) 1).mpr ?_
    · exact one_div_le_one_div_of_le (by positivity) (by linarith)
    · have hpart : ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 - 1 / ((m : ℝ) + 1) := fun m => by
        simpa [add_assoc, one_add_one_eq_two] using
          Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 1)) m
      simp_rw [hpart]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  have htail_le : ∑' k : ℕ, (1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 5 / 4)) ≤
      1 / 4 := by
    have hsm := ((hasSum_nat_add_iff' 1).mpr hs).summable
    have hterm : ∀ k : ℕ,
        1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 5 / 4) ≤
          (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      intro k
      have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hL : 1 / (((k + 1 : ℕ) : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 5 / 4) =
          (1 / 4 : ℝ) / (((k : ℝ) + 2) * ((k : ℝ) + 9 / 4)) := by
        push_cast
        have hd1 : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
        have hd2 : (k : ℝ) + 1 + 5 / 4 ≠ 0 := by positivity
        rw [div_sub_div _ _ hd1 hd2]
        ring
      have hR : (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          (1 / 4 : ℝ) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        have hd1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hd2 : (k : ℝ) + 2 ≠ 0 := by positivity
        rw [div_sub_div _ _ hd1 hd2]
        ring
      rw [hL, hR]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    have hle := hsm.tsum_le_tsum hterm (htel.summable.mul_left (1 / 4))
    rwa [tsum_mul_left, htel.tsum_eq, mul_one] at hle
  have hsplit := hs.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one, Nat.cast_zero, zero_add, hs.tsum_eq] at hsplit
  have hgamma := Real.one_half_lt_eulerMascheroniConstant
  linarith

private lemma logDeriv_realGamma_one_half_eq :
    deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2) =
      -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  have h := re_digamma_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num, Complex.digamma_one_half] at h
  have hlog2 : (Complex.log (2 : ℂ)).re = Real.log 2 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
      Complex.ofReal_re]
  have hre := congrArg Complex.re h
  simpa [hlog2] using hre.symm

/-! ## Completed `L`-function data and symmetries -/

/-- Completed entire `L`-function hypotheses of [Stark1974], Section 2, Lemma 1 (p. 137):
`g(s) = α ^ (s / 2) * Γ(s / 2) ^ a * Γ((s + 1) / 2) ^ b * Γ(s) ^ c * f(s)` on `{s | 0 < s.re}`,
where `f` is entire and positive on `(1, ∞)`, `g` is entire of order at most `1`, `g(1 - s) = g(s)`,
and every zero of `g` lies in `0 < Re ρ < 1`. -/
structure CompletedLData where
  /-- The uncompleted entire function `f`. -/
  f : ℂ → ℂ
  /-- The completed entire function `g`. -/
  g : ℂ → ℂ
  /-- The conductor-like exponential base `α > 0`. -/
  α : ℝ
  /-- Multiplicity `a` of `Γ(s / 2)`. -/
  a : ℕ
  /-- Multiplicity `b` of `Γ((s + 1) / 2)`. -/
  b : ℕ
  /-- Multiplicity `c` of `Γ(s)`. -/
  c : ℕ
  /-- Positivity of `α`. -/
  α_pos : 0 < α
  /-- `f` is entire on `ℂ`. -/
  f_entire : Differentiable ℂ f
  /-- `f(σ)` is real and strictly positive for real `σ > 1`. -/
  f_pos_of_one_lt : ∀ σ : ℝ, 1 < σ → (f σ).im = 0 ∧ 0 < (f σ).re
  /-- Factorization of `g` in terms of `f` and Gamma factors on `{s | 0 < s.re}`. -/
  g_eq_of_re_pos : ∀ s : ℂ, 0 < s.re →
    g s = (α : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ a *
      Complex.Gamma ((s + 1) / 2) ^ b * Complex.Gamma s ^ c * f s
  /-- `g` is entire of order at most `1`. -/
  g_order_one : EntireOfOrderAtMost 1 g
  /-- Functional equation `g(1 - s) = g(s)`. -/
  g_one_sub : ∀ s : ℂ, g (1 - s) = g s
  /-- All zeros of `g` lie in the open critical strip `0 < Re ρ < 1`. -/
  g_zeros_strip : ∀ ρ : ℂ, g ρ = 0 → 0 < ρ.re ∧ ρ.re < 1

namespace CompletedLData

private lemma tendsto_ofReal_add_inv_nat_succ (c : ℝ) :
    Tendsto (fun n : ℕ => ((c + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (c : ℂ)) := by
  have hR : Tendsto (fun n : ℕ => c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop))
  exact (Complex.continuous_ofReal.tendsto c).comp hR

private lemma eq_conj_of_real_on_Ioi {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hreal : ∀ σ : ℝ, 1 < σ → (h σ).im = 0) (z : ℂ) :
    h (starRingEnd ℂ z) = starRingEnd ℂ (h z) := by
  let hstar : ℂ → ℂ := starRingEnd ℂ ∘ h ∘ starRingEnd ℂ
  have hhstar : Differentiable ℂ hstar := fun w =>
    differentiableAt_conj_conj_iff.mpr (hh (starRingEnd ℂ w))
  have heq : ∀ σ : ℝ, 1 < σ → h (σ : ℂ) = hstar (σ : ℂ) := fun σ hσ => by
    have hconj : starRingEnd ℂ (h (σ : ℂ)) = h (σ : ℂ) :=
      Complex.conj_eq_iff_im.mpr (hreal σ hσ)
    simp [hstar, Function.comp_apply, Complex.conj_ofReal, hconj]
  have heq_fn : h = hstar := by
    have hseq : Tendsto (fun n : ℕ => ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))
        atTop (𝓝[≠] (2 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall fun n => ?_⟩
      · exact tendsto_ofReal_add_inv_nat_succ 2
      · intro h2
        have h2' := congrArg Complex.re h2
        rw [Complex.ofReal_re, show (2 : ℂ).re = 2 from rfl] at h2'
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hev : ∀ n : ℕ, h ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) =
        hstar ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) := fun n =>
      heq (2 + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
    have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), h w = hstar w :=
      hseq.frequently (Filter.Eventually.of_forall hev).frequently
    exact AnalyticOnNhd.eq_of_frequently_eq
      (hh.differentiableOn.analyticOnNhd isOpen_univ)
      (hhstar.differentiableOn.analyticOnNhd isOpen_univ) hfreq
  have hzz := congrFun heq_fn (starRingEnd ℂ z)
  simpa [hstar, Function.comp_apply] using hzz

/-- Conjugation symmetry `f (conj z) = conj (f z)` of the uncompleted function `D.f`. -/
theorem f_conj (D : CompletedLData) (z : ℂ) :
    D.f (starRingEnd ℂ z) = starRingEnd ℂ (D.f z) :=
  eq_conj_of_real_on_Ioi D.f_entire (fun σ hσ => (D.f_pos_of_one_lt σ hσ).1) z

/-- Conjugation symmetry `g (conj z) = conj (g z)` of the completed function `D.g`. -/
theorem g_conj (D : CompletedLData) (z : ℂ) :
    D.g (starRingEnd ℂ z) = starRingEnd ℂ (D.g z) := by
  refine eq_conj_of_real_on_Ioi D.g_order_one.differentiable (fun σ hσ => ?_) z
  have hs0 : 0 < ((σ : ℂ)).re := by simpa using zero_lt_one.trans hσ
  rw [D.g_eq_of_re_pos (σ : ℂ) hs0]
  have hα : ((D.α : ℂ) ^ ((σ : ℂ) / 2)).im = 0 := by
    rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow D.α_pos.le]
    exact Complex.ofReal_im _
  have hΓ1 : (Complex.Gamma ((σ : ℂ) / 2)).im = 0 := by
    rw [show (σ : ℂ) / 2 = ((σ / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    exact Complex.ofReal_im _
  have hΓ2 : (Complex.Gamma (((σ : ℂ) + 1) / 2)).im = 0 := by
    rw [show ((σ : ℂ) + 1) / 2 = (((σ + 1) / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.Gamma_ofReal]
    exact Complex.ofReal_im _
  have hΓ3 : (Complex.Gamma (σ : ℂ)).im = 0 := by
    rw [Complex.Gamma_ofReal]
    exact Complex.ofReal_im _
  have hmul : ∀ u v : ℂ, u.im = 0 → v.im = 0 → (u * v).im = 0 := fun u v hu hv => by
    simp [Complex.mul_im, hu, hv]
  have hpow : ∀ u : ℂ, u.im = 0 → ∀ k : ℕ, (u ^ k).im = 0 := fun u hu k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; exact hmul _ _ ih hu
  exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ hα (hpow _ hΓ1 D.a)) (hpow _ hΓ2 D.b))
    (hpow _ hΓ3 D.c)) (D.f_pos_of_one_lt σ hσ).1

private def gammaPrefix (D : CompletedLData) (s : ℂ) : ℂ :=
  (D.α : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ D.a *
    Complex.Gamma ((s + 1) / 2) ^ D.b * Complex.Gamma s ^ D.c

private def gammaProductFactor (D : CompletedLData) (s : ℂ) : ℂ :=
  gammaPrefix D s * D.f s

private def poleFreeSet (D : CompletedLData) : Set ℂ :=
  {s : ℂ | (D.a ≠ 0 → ∀ m : ℕ, s / 2 ≠ -(m : ℂ)) ∧
    (D.b ≠ 0 → ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ)) ∧
    (D.c ≠ 0 → ∀ m : ℕ, s ≠ -(m : ℂ))}

private lemma re_pos_mem_poleFreeSet (D : CompletedLData) {s : ℂ} (hs : 0 < s.re) :
    s ∈ poleFreeSet D :=
  ⟨fun _ => ne_neg_natCast_of_re_pos (by simpa using div_pos hs two_pos),
    fun _ => ne_neg_natCast_of_re_pos (by simp; linarith),
    fun _ => ne_neg_natCast_of_re_pos hs⟩

private lemma poleFreeSet_compl_subset (D : CompletedLData) :
    (poleFreeSet D)ᶜ ⊆ Set.range (fun k : ℕ => -(k : ℂ)) := by
  intro s hs
  simp only [poleFreeSet, mem_compl_iff, mem_ofPred_eq, not_and, not_forall, not_not] at hs
  by_cases ha : D.a ≠ 0 ∧ ∃ m : ℕ, s / 2 = -(m : ℂ)
  · rcases ha with ⟨_, m, hm⟩
    refine ⟨2 * m, ?_⟩
    calc -((2 * m : ℕ) : ℂ) = 2 * -(m : ℂ) := by push_cast; ring
      _ = s := by linear_combination -2 * hm
  · by_cases hb : D.b ≠ 0 ∧ ∃ m : ℕ, (s + 1) / 2 = -(m : ℂ)
    · rcases hb with ⟨_, m, hm⟩
      refine ⟨2 * m + 1, ?_⟩
      calc -((2 * m + 1 : ℕ) : ℂ) = 2 * -(m : ℂ) - 1 := by push_cast; ring
        _ = s := by linear_combination -2 * hm
    · rcases hs (fun ha0 m hm => ha ⟨ha0, m, hm⟩) (fun hb0 m hm => hb ⟨hb0, m, hm⟩) with
        ⟨_, m, hm⟩
      exact ⟨m, hm.symm⟩

private lemma isOpen_poleFreeSet (D : CompletedLData) : IsOpen (poleFreeSet D) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  let K : Set ℂ := (poleFreeSet D)ᶜ ∩ Metric.closedBall z 1
  have hfin : K.Finite := by
    let N : ℕ := Nat.floor (‖z‖ + 1) + 1
    have hmap : K ⊆ (fun k : ℕ => -(k : ℂ)) '' (Finset.range N : Set ℕ) := by
      intro s ⟨hs, hsb⟩
      obtain ⟨k, rfl⟩ := poleFreeSet_compl_subset D hs
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
      have hnorm : (k : ℝ) ≤ ‖z‖ + 1 := by
        have h1 : ‖-(k : ℂ) - z‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hsb
        have h2 : (k : ℝ) = ‖-(k : ℂ)‖ := by simp
        have h3 := norm_sub_norm_le (-(k : ℂ)) z
        linarith
      exact Nat.lt_of_le_of_lt (Nat.le_floor hnorm) (Nat.lt_succ_self _)
    exact ((Finset.finite_toSet _).image _).subset hmap
  refine Filter.mem_of_superset
    (IsOpen.mem_nhds (s := Metric.ball z 1 \ K) (Metric.isOpen_ball.sdiff hfin.isClosed) ?_) ?_
  · exact ⟨Metric.mem_ball_self zero_lt_one, fun h => h.1 hz⟩
  · rintro w ⟨hwb, hwK⟩
    by_contra hwc
    exact hwK ⟨hwc, Metric.ball_subset_closedBall hwb⟩

private lemma gammaPow_ne_zero (k : ℕ) {z : ℂ} (hz : k ≠ 0 → ∀ m : ℕ, z ≠ -(m : ℂ)) :
    Complex.Gamma z ^ k ≠ 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · exact pow_ne_zero k (Complex.Gamma_ne_zero (hz hk))

private lemma gammaPow_differentiableAt_comp {φ : ℂ → ℂ} {s : ℂ} (k : ℕ)
    (hφ : DifferentiableAt ℂ φ s) (hz : k ≠ 0 → ∀ m : ℕ, φ s ≠ -(m : ℂ)) :
    DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (φ w) ^ k) s := by
  by_cases hk : k = 0
  · simp [hk]
  · exact ((Complex.differentiableAt_Gamma _ (hz hk)).comp s hφ).pow k

private lemma gammaPrefix_ne_zero (D : CompletedLData) {s : ℂ} (hs : s ∈ poleFreeSet D) :
    gammaPrefix D s ≠ 0 := by
  have hα : (D.α : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr D.α_pos.ne')]
    exact Complex.exp_ne_zero _
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero hα (gammaPow_ne_zero D.a hs.1)) (gammaPow_ne_zero D.b hs.2.1))
    (gammaPow_ne_zero D.c hs.2.2)

private lemma gammaPrefix_differentiableAt (D : CompletedLData) {s : ℂ}
    (hs : s ∈ poleFreeSet D) : DifferentiableAt ℂ (gammaPrefix D) s := by
  have hα : DifferentiableAt ℂ (fun w : ℂ => (D.α : ℂ) ^ (w / 2)) s :=
    DifferentiableAt.const_cpow (differentiableAt_id.div_const 2)
      (Or.inl (Complex.ofReal_ne_zero.mpr D.α_pos.ne'))
  have hΓ1 := gammaPow_differentiableAt_comp (φ := fun w : ℂ => w / 2) D.a
    ((differentiableAt_id (𝕜 := ℂ)).div_const 2) hs.1
  have hΓ2 := gammaPow_differentiableAt_comp (φ := fun w : ℂ => (w + 1) / 2) D.b
    (((differentiableAt_id (𝕜 := ℂ)).add_const (1 : ℂ)).div_const 2) hs.2.1
  have hΓ3 := gammaPow_differentiableAt_comp (φ := fun w : ℂ => w) D.c
    (differentiableAt_id (𝕜 := ℂ)) hs.2.2
  exact ((hα.mul hΓ1).mul hΓ2).mul hΓ3

private lemma differentiableOn_gammaProductFactor (D : CompletedLData) :
    DifferentiableOn ℂ (gammaProductFactor D) (poleFreeSet D) := fun s hs =>
  ((gammaPrefix_differentiableAt D hs).mul (D.f_entire s)).differentiableWithinAt

/-- Factorization `g(s) = α^(s/2) Γ(s/2)^a Γ((s+1)/2)^b Γ(s)^c f(s)` extended by analytic
continuation to all points avoiding the poles of active Gamma factors. -/
theorem g_eq (D : CompletedLData) {s : ℂ}
    (ha : D.a ≠ 0 → ∀ m : ℕ, s / 2 ≠ -(m : ℂ))
    (hb : D.b ≠ 0 → ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ))
    (hc : D.c ≠ 0 → ∀ m : ℕ, s ≠ -(m : ℂ)) :
    D.g s = (D.α : ℂ) ^ (s / 2) * Complex.Gamma (s / 2) ^ D.a *
      Complex.Gamma ((s + 1) / 2) ^ D.b * Complex.Gamma s ^ D.c * D.f s := by
  have hcount : (poleFreeSet D)ᶜ.Countable :=
    (Set.countable_range (fun k : ℕ => -(k : ℂ))).mono (poleFreeSet_compl_subset D)
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hconn : IsPreconnected (poleFreeSet D) := by
    simpa only [compl_compl] using
      (hcount.isConnected_compl_of_one_lt_rank hrank).isPreconnected
  have han1 : AnalyticOnNhd ℂ D.g (poleFreeSet D) :=
    (D.g_order_one.differentiable.differentiableOn.analyticOnNhd isOpen_univ).mono
      (Set.subset_univ _)
  have han2 : AnalyticOnNhd ℂ (gammaProductFactor D) (poleFreeSet D) :=
    (differentiableOn_gammaProductFactor D).analyticOnNhd (isOpen_poleFreeSet D)
  have h2U : (2 : ℂ) ∈ poleFreeSet D := re_pos_mem_poleFreeSet D (by norm_num)
  have hev : D.g =ᶠ[𝓝 (2 : ℂ)] gammaProductFactor D := by
    refine Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (2 : ℂ).re)) fun w hw => ?_
    exact D.g_eq_of_re_pos w hw
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hconn h2U hev ⟨ha, hb, hc⟩

/-- For every real `σ ≥ 1`, `D.f σ` is real and strictly positive (in particular `D.f 1 > 0`). -/
theorem f_pos_of_one_le (D : CompletedLData) {σ : ℝ} (hσ : 1 ≤ σ) :
    (D.f (σ : ℂ)).im = 0 ∧ 0 < (D.f (σ : ℂ)).re := by
  rcases hσ.eq_or_lt with rfl | hgt
  · have him : (D.f (1 : ℂ)).im = 0 := by
      have hc := D.f_conj (1 : ℂ)
      rw [map_one] at hc
      exact Complex.conj_eq_iff_im.mp hc.symm
    have hre_nn : 0 ≤ (D.f (1 : ℂ)).re := by
      have hseq : Tendsto (fun n : ℕ => (D.f (((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ))).re)
          atTop (𝓝 (D.f (1 : ℂ)).re) :=
        (Complex.continuous_re.tendsto _).comp
          ((D.f_entire.continuous.tendsto _).comp (tendsto_ofReal_add_inv_nat_succ 1))
      exact ge_of_tendsto hseq (Filter.Eventually.of_forall fun n =>
        (D.f_pos_of_one_lt (1 + 1 / ((n : ℝ) + 1))
          (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])).2.le)
    have hgne : D.g (1 : ℂ) ≠ 0 := fun hg0 => by
      have hstrip := (D.g_zeros_strip 1 hg0).2
      simp at hstrip
    have hfne : D.f (1 : ℂ) ≠ 0 := fun hf0 => hgne <| by
      rw [D.g_eq_of_re_pos 1 (by simp), hf0, mul_zero]
    have hre_ne : (D.f (1 : ℂ)).re ≠ 0 := fun hre0 => hfne (Complex.ext hre0 him)
    exact ⟨him, lt_of_le_of_ne hre_nn hre_ne.symm⟩
  · exact D.f_pos_of_one_lt σ hgt

/-- `D.g s ≠ 0` whenever `1 ≤ s.re`. -/
theorem g_ne_zero_of_one_le_re (D : CompletedLData) {s : ℂ} (hs : 1 ≤ s.re) : D.g s ≠ 0 :=
  fun hg0 => (D.g_zeros_strip s hg0).2.not_ge hs

private lemma f_eq_zero_of_g_eq_zero (D : CompletedLData) {s : ℂ} (hs : 0 < s.re)
    (hgs : D.g s = 0) : D.f s = 0 := by
  have hmem := re_pos_mem_poleFreeSet D hs
  rw [D.g_eq hmem.1 hmem.2.1 hmem.2.2] at hgs
  exact (mul_eq_zero.mp hgs).resolve_left (gammaPrefix_ne_zero D hmem)

private lemma g_not_identically_zero (D : CompletedLData) : ∃ z : ℂ, D.g z ≠ 0 :=
  ⟨2, D.g_ne_zero_of_one_le_re (by norm_num)⟩

private lemma analyticOrderAt_g_conj (D : CompletedLData) (z₀ : ℂ) :
    analyticOrderAt D.g (starRingEnd ℂ z₀) = analyticOrderAt D.g z₀ := by
  have han : AnalyticAt ℂ D.g z₀ := D.g_order_one.differentiable.analyticAt z₀
  have han' : AnalyticAt ℂ D.g (starRingEnd ℂ z₀) :=
    D.g_order_one.differentiable.analyticAt (starRingEnd ℂ z₀)
  have hderiv : ∀ i : ℕ, ∀ w : ℂ,
      iteratedDeriv i D.g (starRingEnd ℂ w) = starRingEnd ℂ (iteratedDeriv i D.g w) := by
    intro i
    induction i with
    | zero => intro w; simp [D.g_conj]
    | succ i ih =>
      intro w
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv i D.g = starRingEnd ℂ ∘ iteratedDeriv i D.g ∘ starRingEnd ℂ := by
        ext u
        simp [Function.comp_apply, ih u]
      conv_lhs => rw [heq, deriv_conj_conj]
      simp [Function.comp_apply]
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han',
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han]
  simp [hderiv]

private lemma analyticOrderAt_g_one_sub (D : CompletedLData) (z₀ : ℂ) :
    analyticOrderAt D.g (1 - z₀) = analyticOrderAt D.g z₀ := by
  have han : AnalyticAt ℂ D.g z₀ := D.g_order_one.differentiable.analyticAt z₀
  have han' : AnalyticAt ℂ D.g (1 - z₀) := D.g_order_one.differentiable.analyticAt (1 - z₀)
  have hderiv : ∀ i : ℕ, ∀ w : ℂ,
      iteratedDeriv i D.g (1 - w) = (-1 : ℂ) ^ i * iteratedDeriv i D.g w := by
    intro i
    induction i with
    | zero => intro w; simp [D.g_one_sub]
    | succ i ih =>
      intro w
      rw [iteratedDeriv_succ]
      have hg_diff : Differentiable ℂ (iteratedDeriv i D.g) :=
        (D.g_order_one.differentiable.contDiff (n := ⊤)).differentiable_iteratedDeriv i (by simp)
      have hsub : HasDerivAt (fun u : ℂ => iteratedDeriv i D.g (1 - u))
          ((-1 : ℂ) * deriv (iteratedDeriv i D.g) (1 - w)) w := by
        have hd := (hg_diff (1 - w)).hasDerivAt.comp w ((hasDerivAt_id w).const_sub 1)
        exact hd.congr_deriv (by ring)
      have hmul : HasDerivAt (fun u : ℂ => (-1 : ℂ) ^ i * iteratedDeriv i D.g u)
          ((-1 : ℂ) ^ i * deriv (iteratedDeriv i D.g) w) w :=
        ((hg_diff w).hasDerivAt).const_mul ((-1 : ℂ) ^ i)
      have heq : (fun u : ℂ => iteratedDeriv i D.g (1 - u)) =
          (fun u : ℂ => (-1 : ℂ) ^ i * iteratedDeriv i D.g u) := funext ih
      have hres := hsub.unique (heq ▸ hmul)
      linear_combination (norm := ring) (-1 : ℂ) * hres
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han',
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero han]
  simp [hderiv]

private lemma divisor_val_eq_zero (D : CompletedLData) (p : DivisorZeroIndex₀ D.g Set.univ) :
    D.g p.val = 0 := by
  have han := D.g_order_one.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have h := p.divisor_pos
  rw [divisor_eq_analyticOrderNatAt han (mem_univ _)] at h
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega)

private def divisorEquivOfInvol (D : CompletedLData) (τ : ℂ → ℂ)
    (hτ_invol : Function.Involutive τ)
    (hτ_ne : ∀ p : DivisorZeroIndex₀ D.g Set.univ, τ p.val ≠ 0)
    (hτ_ord : ∀ z : ℂ, analyticOrderAt D.g (τ z) = analyticOrderAt D.g z) :
    DivisorZeroIndex₀ D.g Set.univ ≃ DivisorZeroIndex₀ D.g Set.univ :=
  let han := D.g_order_one.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  let toF (p : DivisorZeroIndex₀ D.g Set.univ) : DivisorZeroIndex₀ D.g Set.univ :=
    ⟨τ p.val, hτ_ne p, p.idx, by
      rw [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt, hτ_ord]
      have h := p.idx_lt
      rwa [divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt] at h⟩
  { toFun := toF
    invFun := toF
    left_inv := fun p => DivisorZeroIndex₀.ext (hτ_invol p.val) rfl
    right_inv := fun p => DivisorZeroIndex₀.ext (hτ_invol p.val) rfl }

private def divisorEquivConj (D : CompletedLData) :
    DivisorZeroIndex₀ D.g Set.univ ≃ DivisorZeroIndex₀ D.g Set.univ :=
  divisorEquivOfInvol D (starRingEnd ℂ) Complex.conj_conj
    (fun p => (map_ne_zero (starRingEnd ℂ)).mpr p.ne_zero) D.analyticOrderAt_g_conj

private def divisorEquivOneSub (D : CompletedLData) :
    DivisorZeroIndex₀ D.g Set.univ ≃ DivisorZeroIndex₀ D.g Set.univ :=
  divisorEquivOfInvol D (1 - ·) (fun z => by ring)
    (fun p h => by
      have hre := (D.g_zeros_strip p.val (divisor_val_eq_zero D p)).2
      have hp1 : p.val = 1 := (sub_eq_zero.mp h).symm
      rw [hp1] at hre
      simp at hre)
    D.analyticOrderAt_g_one_sub

private lemma divisorEquivConj_val (D : CompletedLData) (p : DivisorZeroIndex₀ D.g Set.univ) :
    (D.divisorEquivConj p).val = starRingEnd ℂ p.val := rfl

private lemma divisorEquivOneSub_val (D : CompletedLData) (p : DivisorZeroIndex₀ D.g Set.univ) :
    (D.divisorEquivOneSub p).val = 1 - p.val := rfl

end CompletedLData

/-! ## Stark (1974) Lemma 1: Hadamard logarithmic-derivative formula -/

private lemma summable_inv_sq_divisor (D : CompletedLData) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ => ‖p.val‖⁻¹ ^ (2 : ℕ)) := by
  simpa using D.g_order_one.summable_norm_inv_pow_divisorZeroIndex₀

private lemma divisor_val_eq_zero (D : CompletedLData) (p : DivisorZeroIndex₀ D.g Set.univ) :
    D.g p.val = 0 :=
  CompletedLData.divisor_val_eq_zero D p

private lemma summable_inv_add_inv_conj (D : CompletedLData) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / p.val + 1 / starRingEnd ℂ p.val) := by
  refine ((summable_inv_sq_divisor D).mul_left 2).of_norm_bounded fun p => ?_
  have hstrip := D.g_zeros_strip p.val (divisor_val_eq_zero D p)
  have hconj : starRingEnd ℂ p.val ≠ 0 := by simpa using p.ne_zero
  have heq : 1 / p.val + 1 / starRingEnd ℂ p.val =
      (2 * (p.val.re : ℂ)) / (p.val * starRingEnd ℂ p.val) := by
    field_simp [p.ne_zero, hconj]
    have hc : p.val + starRingEnd ℂ p.val = 2 * (p.val.re : ℂ) := by
      rw [Complex.add_conj]
      push_cast
      ring
    linear_combination hc
  rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hstrip.1, ← sq]
  have hnorm_pos : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
  calc 2 * p.val.re / ‖p.val‖ ^ 2
      ≤ 2 * 1 / ‖p.val‖ ^ 2 := by gcongr; exact hstrip.2.le
    _ = 2 * ‖p.val‖⁻¹ ^ (2 : ℕ) := by rw [inv_pow]; ring

private lemma summable_inv_conj_sub_one_sub (D : CompletedLData) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) := by
  have hbig := (Filter.tendsto_atTop.1
    (tendsto_norm_cofinite_of_summable_inv_pow (summable_inv_sq_divisor D)
      (fun p => p.ne_zero))) 2
  refine ((summable_inv_sq_divisor D).mul_left 2).of_norm_bounded_eventually ?_
  filter_upwards [hbig] with p hp
  have hstrip := D.g_zeros_strip p.val (divisor_val_eq_zero D p)
  have hconj : starRingEnd ℂ p.val ≠ 0 := by simpa using p.ne_zero
  have h1sub : 1 - p.val ≠ 0 := sub_ne_zero.mpr fun h => by
    linarith [hstrip.2, show p.val.re = 1 by simp [← h]]
  have heq : 1 / starRingEnd ℂ p.val - 1 / (1 - p.val) =
      ((1 - 2 * p.val.re : ℝ) : ℂ) / (starRingEnd ℂ p.val * (1 - p.val)) := by
    field_simp [hconj, h1sub]
    have hc := Complex.add_conj p.val
    push_cast at hc ⊢
    linear_combination -hc
  have hnum : ‖((1 - 2 * p.val.re : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hstrip.2], by linarith [hstrip.1]⟩
  have hden : ‖p.val‖ / 2 ≤ ‖1 - p.val‖ := by
    linarith [norm_sub_norm_le p.val 1, norm_sub_rev p.val 1, norm_one (α := ℂ)]
  have hpos : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
  rw [heq, norm_div, norm_mul, Complex.norm_conj]
  calc ‖((1 - 2 * p.val.re : ℝ) : ℂ)‖ / (‖p.val‖ * ‖1 - p.val‖)
      ≤ 1 / (‖p.val‖ * (‖p.val‖ / 2)) := by gcongr
    _ = 2 * ‖p.val‖⁻¹ ^ (2 : ℕ) := by rw [inv_pow]; field_simp [hpos.ne']

private lemma summable_logDeriv_one_term (D : CompletedLData) {s : ℂ} (hs : D.g s ≠ 0) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ => 1 / (s - p.val) + 1 / p.val) := by
  have hz : ∀ p : DivisorZeroIndex₀ D.g Set.univ, s ≠ p.val := fun p h =>
    hs (h ▸ divisor_val_eq_zero D p)
  simpa only [Finset.range_one, Finset.sum_singleton, pow_zero, zero_add, pow_one, one_div] using
    summable_logDerivTerms_divisorZeroIndex₀ (m := 1) (summable_inv_sq_divisor D) hz

/-- Away from zeros of `D.g`, the conjugate-paired reciprocal-zero series
`p ↦ 1 / (s - p.val) + 1 / (s - conj p.val)` is unconditionally summable. -/
theorem summable_pair_sub (D : CompletedLData) {s : ℂ} (hs : D.g s ≠ 0) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)) := by
  have hsm1 := summable_logDeriv_one_term D hs
  have hsm2 : Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / (s - starRingEnd ℂ p.val) + 1 / starRingEnd ℂ p.val) :=
    (D.divisorEquivConj.summable_iff.mpr hsm1).congr fun p => by
      change 1 / (s - (D.divisorEquivConj p).val) + 1 / (D.divisorEquivConj p).val = _
      rw [CompletedLData.divisorEquivConj_val]
  have hsum : Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      ((1 / (s - p.val) + 1 / p.val) +
        (1 / (s - starRingEnd ℂ p.val) + 1 / starRingEnd ℂ p.val)) -
      (1 / p.val + 1 / starRingEnd ℂ p.val)) :=
    (hsm1.add hsm2).sub (summable_inv_add_inv_conj D)
  refine hsum.congr fun p => ?_
  ring

private lemma logDeriv_g_one_sub (D : CompletedLData) (s : ℂ) :
    logDeriv D.g (1 - s) = -logDeriv D.g s := by
  have heq : D.g = fun w : ℂ => D.g (1 - w) := funext fun w => (D.g_one_sub w).symm
  have hd : HasDerivAt (fun w : ℂ => D.g (1 - w)) (-deriv D.g (1 - s)) s := by
    have h := (D.g_order_one.differentiable (1 - s)).hasDerivAt.comp s
      ((hasDerivAt_id s).const_sub 1)
    exact h.congr_deriv (by ring)
  have hderiv_eq : deriv D.g s = -deriv D.g (1 - s) := by
    conv_lhs => rw [heq, hd.deriv]
  rw [logDeriv_apply, logDeriv_apply, hderiv_eq, D.g_one_sub]
  ring

private lemma tsum_inv_conj_sub_one_sub_eq_zero (D : CompletedLData) :
    ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) = 0 := by
  let e := D.divisorEquivOneSub.trans D.divisorEquivConj
  have hterm : ∀ p : DivisorZeroIndex₀ D.g Set.univ,
      1 / starRingEnd ℂ (e p).val - 1 / (1 - (e p).val) =
        -(1 / starRingEnd ℂ p.val - 1 / (1 - p.val)) := fun p => by
    have he : (e p).val = 1 - starRingEnd ℂ p.val := by
      dsimp only [e, Equiv.trans_apply]
      rw [CompletedLData.divisorEquivConj_val, CompletedLData.divisorEquivOneSub_val, map_sub,
        map_one]
    rw [he, map_sub, map_one, Complex.conj_conj]
    ring
  have hneg := ((e.tsum_eq fun p =>
    1 / starRingEnd ℂ p.val - 1 / (1 - p.val)).symm.trans (tsum_congr hterm)).trans tsum_neg
  linear_combination hneg / 2

private lemma logDeriv_g_eq_hadamard (D : CompletedLData) {s : ℂ} (hs : D.g s ≠ 0) :
    HasSum (fun p : DivisorZeroIndex₀ D.g Set.univ =>
        (1 / 2 : ℂ) * (1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)))
      (logDeriv D.g s) := by
  have h0 : D.g 0 ≠ 0 := fun h => by simpa using (D.g_zeros_strip 0 h).1
  have hord0 : analyticOrderNatAt D.g 0 = 0 :=
    by_contra fun h => h0 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
  obtain ⟨P, hPdeg, hPeq⟩ := hadamard_factorization_of_order (ρ := (1 : ℝ)) zero_le_one
    D.g_not_identically_zero D.g_order_one
  let B : ℂ := P.coeff 1
  have hfun : D.g = fun z : ℂ =>
      Complex.exp (B * z + P.coeff 0) * divisorCanonicalProduct 1 D.g Set.univ z :=
    funext fun z => by
      have hP_eval : P.eval z = B * z + P.coeff 0 := by
        have hlin := Polynomial.eq_X_add_C_of_degree_le_one (p := P) (by simpa using hPdeg)
        conv_lhs => rw [hlin]
        simp [B]
      simpa [hP_eval, hord0, Nat.floor_one] using hPeq z
  have hlog_at : ∀ {w : ℂ}, D.g w ≠ 0 →
      HasSum (fun p : DivisorZeroIndex₀ D.g Set.univ => 1 / (w - p.val) + 1 / p.val)
        (logDeriv D.g w - B) := fun {w} hw => by
    have hw_ne : ∀ p : DivisorZeroIndex₀ D.g Set.univ, w ≠ p.val := fun p h =>
      hw (h ▸ divisor_val_eq_zero D p)
    have hd_exp : HasDerivAt (fun z : ℂ => Complex.exp (B * z + P.coeff 0))
        (Complex.exp (B * w + P.coeff 0) * B) w := by
      simpa [mul_comm] using (((hasDerivAt_id w).const_mul B).add_const (P.coeff 0)).cexp
    have hne_prod : divisorCanonicalProduct 1 D.g Set.univ w ≠ 0 :=
      (divisorCanonicalProduct_eq_zero_iff (summable_inv_sq_divisor D)).not.mpr
        fun ⟨p, hp⟩ => hw_ne p hp.symm
    have hld : logDeriv D.g w =
        B + ∑' p : DivisorZeroIndex₀ D.g Set.univ, (1 / (w - p.val) + 1 / p.val) := by
      conv_lhs => rw [hfun]
      rw [logDeriv_fun_mul (f := fun z : ℂ => Complex.exp (B * z + P.coeff 0))
          (g := divisorCanonicalProduct 1 D.g Set.univ) w (Complex.exp_ne_zero _) hne_prod
          hd_exp.differentiableAt
          (differentiable_divisorCanonicalProduct (summable_inv_sq_divisor D) w),
        logDeriv_apply, hd_exp.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
        logDeriv_divisorCanonicalProduct_one_eq_tsum (summable_inv_sq_divisor D) hw_ne]
    rw [hld, add_sub_cancel_left]
    exact (summable_logDeriv_one_term D hw).hasSum
  have hs1 : D.g (1 - s) ≠ 0 := by rwa [D.g_one_sub]
  have hsum : HasSum (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val))
      ((logDeriv D.g s - B) - (logDeriv D.g (1 - s) - B) - 0) := by
    refine (((D.divisorEquivConj.hasSum_iff.mpr (hlog_at hs)).sub
        (D.divisorEquivOneSub.hasSum_iff.mpr (hlog_at hs1))).sub
      (tsum_inv_conj_sub_one_sub_eq_zero D ▸ (summable_inv_conj_sub_one_sub D).hasSum)).congr_fun
        fun p => ?_
    dsimp only [Function.comp_apply]
    rw [CompletedLData.divisorEquivConj_val, CompletedLData.divisorEquivOneSub_val,
      show 1 - s - (1 - p.val) = -(s - p.val) by ring, div_neg]
    ring
  convert hsum.mul_left (1 / 2 : ℂ) using 1
  rw [logDeriv_g_one_sub D s]
  ring

private lemma logDeriv_gamma_comp_pow {φ : ℂ → ℂ} {c₀ s : ℂ} (hφ : HasDerivAt φ c₀ s) (k : ℕ)
    (hk : k ≠ 0 → ∀ m : ℕ, φ s ≠ -(m : ℂ)) :
    logDeriv (fun w : ℂ => Complex.Gamma (φ w) ^ k) s =
      (k : ℂ) * c₀ * Complex.digamma (φ s) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hdiff : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (φ w)) s :=
      (Complex.differentiableAt_Gamma _ (hk hk0)).comp s hφ.differentiableAt
    rw [logDeriv_fun_pow hdiff, hφ.logDeriv_Gamma (hk hk0)]
    ring

private lemma logDeriv_gammaPrefix (D : CompletedLData) {s : ℂ}
    (hs : s ∈ CompletedLData.poleFreeSet D) :
    logDeriv (CompletedLData.gammaPrefix D) s =
      (1 / 2 : ℂ) * (Real.log D.α : ℂ) +
        ((D.a : ℂ) / 2) * Complex.digamma (s / 2) +
        ((D.b : ℂ) / 2) * Complex.digamma ((s + 1) / 2) +
        (D.c : ℂ) * Complex.digamma s := by
  have hα_ne : (D.α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr D.α_pos.ne'
  have hα_pow_ne : (D.α : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hα_ne]
    exact Complex.exp_ne_zero _
  have hld_α : logDeriv (fun w : ℂ => (D.α : ℂ) ^ (w / 2)) s =
      (1 / 2 : ℂ) * (Real.log D.α : ℂ) := by
    have hd := ((hasDerivAt_id' s).div_const 2).const_cpow (Or.inl hα_ne)
    rw [logDeriv_apply, hd.deriv, ← Complex.ofReal_log D.α_pos.le]
    field_simp [hα_pow_ne]
  have hd_a := (hasDerivAt_id' s).div_const (2 : ℂ)
  have hd_b := ((hasDerivAt_id' s).add_const (1 : ℂ)).div_const (2 : ℂ)
  have hd_c := hasDerivAt_id' s
  have hαd := hd_a.differentiableAt.const_cpow (Or.inl hα_ne)
  have had := CompletedLData.gammaPow_differentiableAt_comp D.a hd_a.differentiableAt hs.1
  have hbd := CompletedLData.gammaPow_differentiableAt_comp D.b hd_b.differentiableAt hs.2.1
  have hcd := CompletedLData.gammaPow_differentiableAt_comp D.c hd_c.differentiableAt hs.2.2
  have ha0 := CompletedLData.gammaPow_ne_zero D.a hs.1
  have hb0 := CompletedLData.gammaPow_ne_zero D.b hs.2.1
  have hc0 := CompletedLData.gammaPow_ne_zero D.c hs.2.2
  unfold CompletedLData.gammaPrefix
  rw [logDeriv_fun_mul (f := fun w : ℂ =>
        (D.α : ℂ) ^ (w / 2) * Complex.Gamma (w / 2) ^ D.a * Complex.Gamma ((w + 1) / 2) ^ D.b)
        (g := fun w : ℂ => Complex.Gamma w ^ D.c) s
        (mul_ne_zero (mul_ne_zero hα_pow_ne ha0) hb0) hc0 ((hαd.mul had).mul hbd) hcd,
    logDeriv_fun_mul (f := fun w : ℂ => (D.α : ℂ) ^ (w / 2) * Complex.Gamma (w / 2) ^ D.a)
        (g := fun w : ℂ => Complex.Gamma ((w + 1) / 2) ^ D.b) s
        (mul_ne_zero hα_pow_ne ha0) hb0 (hαd.mul had) hbd,
    logDeriv_fun_mul (f := fun w : ℂ => (D.α : ℂ) ^ (w / 2))
        (g := fun w : ℂ => Complex.Gamma (w / 2) ^ D.a) s hα_pow_ne ha0 hαd had,
    hld_α, logDeriv_gamma_comp_pow hd_a D.a hs.1,
    logDeriv_gamma_comp_pow hd_b D.b hs.2.1, logDeriv_gamma_comp_pow hd_c D.c hs.2.2]
  ring

/-- **Stark (1974), Section 2, Lemma 1, Eq. (5) (p. 137)**:
for `D : CompletedLData` and any `s : ℂ` with `D.g s ≠ 0` avoiding the poles of the active Gamma
factors (`Γ(s/2)` if `D.a ≠ 0`, `Γ((s+1)/2)` if `D.b ≠ 0`, `Γ(s)` if `D.c ≠ 0`), the
conjugate-paired reciprocal-zero series
`p ↦ (1/2) * (1 / (s - p.val) + 1 / (s - conj p.val))` converges unconditionally (`HasSum`) to
`(1/2) * log α + (a/2) * ψ(s/2) + (b/2) * ψ((s+1)/2) + c * ψ(s) + (f'/f)(s)`, where
`ψ = Complex.digamma`. Grouping `p.val` with `conj p.val` and halving pairs non-real conjugate
roots (counting real roots once) according to divisor multiplicity, while eliminating the linear
Hadamard exponential term via `g(1 - s) = g(s)` and real-axis symmetry. -/
theorem stark_lemma_one (D : CompletedLData) {s : ℂ} (hs_ne : D.g s ≠ 0)
    (ha : D.a ≠ 0 → ∀ m : ℕ, s / 2 ≠ -(m : ℂ))
    (hb : D.b ≠ 0 → ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ))
    (hc : D.c ≠ 0 → ∀ m : ℕ, s ≠ -(m : ℂ)) :
    HasSum (fun p : DivisorZeroIndex₀ D.g Set.univ =>
        (1 / 2 : ℂ) * (1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)))
      ((1 / 2 : ℂ) * (Real.log D.α : ℂ) +
        ((D.a : ℂ) / 2) * Complex.digamma (s / 2) +
        ((D.b : ℂ) / 2) * Complex.digamma ((s + 1) / 2) +
        (D.c : ℂ) * Complex.digamma s +
        logDeriv D.f s) := by
  have hs : s ∈ CompletedLData.poleFreeSet D := ⟨ha, hb, hc⟩
  have hnb : D.g =ᶠ[𝓝 s] CompletedLData.gammaProductFactor D :=
    Filter.eventually_of_mem ((CompletedLData.isOpen_poleFreeSet D).mem_nhds hs)
      fun w hw => D.g_eq hw.1 hw.2.1 hw.2.2
  have hf_ne : D.f s ≠ 0 := fun hf0 => hs_ne <| by
    rw [D.g_eq ha hb hc, hf0, mul_zero]
  have hgp : CompletedLData.gammaProductFactor D =
      fun w : ℂ => CompletedLData.gammaPrefix D w * D.f w := rfl
  have hld : logDeriv D.g s =
      (1 / 2 : ℂ) * (Real.log D.α : ℂ) +
        ((D.a : ℂ) / 2) * Complex.digamma (s / 2) +
        ((D.b : ℂ) / 2) * Complex.digamma ((s + 1) / 2) +
        (D.c : ℂ) * Complex.digamma s +
        logDeriv D.f s := by
    rw [(logDeriv_congr_nhds hnb).eq_of_nhds,
      hgp, logDeriv_fun_mul (f := CompletedLData.gammaPrefix D)
        (g := D.f) s (CompletedLData.gammaPrefix_ne_zero D hs) hf_ne
        (CompletedLData.gammaPrefix_differentiableAt D hs) (D.f_entire s),
      logDeriv_gammaPrefix D hs]
  exact hld ▸ logDeriv_g_eq_hadamard D hs_ne

/-- `tsum` corollary of `stark_lemma_one` ([Stark1974], Section 2, Lemma 1, Eq. (5)). -/
theorem stark_lemma_one_tsum (D : CompletedLData) {s : ℂ} (hs_ne : D.g s ≠ 0)
    (ha : D.a ≠ 0 → ∀ m : ℕ, s / 2 ≠ -(m : ℂ))
    (hb : D.b ≠ 0 → ∀ m : ℕ, (s + 1) / 2 ≠ -(m : ℂ))
    (hc : D.c ≠ 0 → ∀ m : ℕ, s ≠ -(m : ℂ)) :
    (1 / 2 : ℂ) * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (1 / (s - p.val) + 1 / (s - starRingEnd ℂ p.val)) =
      (1 / 2 : ℂ) * (Real.log D.α : ℂ) +
        ((D.a : ℂ) / 2) * Complex.digamma (s / 2) +
        ((D.b : ℂ) / 2) * Complex.digamma ((s + 1) / 2) +
        (D.c : ℂ) * Complex.digamma s +
        logDeriv D.f s := by
  rw [← tsum_mul_left]
  exact (stark_lemma_one D hs_ne ha hb hc).tsum_eq

/-! ## Stark (1974) Lemma 2: Effective f(1) / residue lower bound (with exceptional-zero factor) -/

/-- The exceptional-zero region
`S = {s = σ + i t | 1 - σ ≤ (4 log d)⁻¹, |t| ≤ (4 log d)⁻¹}`
from [Stark1974], Section 2, Lemma 2 (p. 138). -/
@[expose] def starkZeroRegion (d : ℝ) : Set ℂ :=
  {s : ℂ | 1 - s.re ≤ (4 * Real.log d)⁻¹ ∧ |s.im| ≤ (4 * Real.log d)⁻¹}

/-- Stark's explicit computable constant `c₃(c₁, c₂) > 0` from [Stark1974], Section 2, Lemma 2,
Eq. (7) (p. 139): `exp (21 / 8 + c₁ / 2 - (c₂ / 8) * (Γ'(1/2) / Γ(1/2)))`. -/
@[expose] def starkConst (c₁ c₂ : ℝ) : ℝ :=
  Real.exp (21 / 8 + c₁ / 2 - c₂ / 8 * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)))

/-- `starkConst c₁ c₂` is strictly positive. -/
theorem starkConst_pos (c₁ c₂ : ℝ) : 0 < starkConst c₁ c₂ :=
  Real.exp_pos _

/-- Explicit evaluation of `starkConst c₁ c₂` via `Γ'(1/2)/Γ(1/2) = -2 log 2 - γ`. -/
theorem starkConst_eq (c₁ c₂ : ℝ) :
    starkConst c₁ c₂ =
      Real.exp (21 / 8 + c₁ / 2 + c₂ / 8 * (2 * Real.log 2 + Real.eulerMascheroniConstant)) := by
  rw [starkConst, logDeriv_realGamma_one_half_eq]
  ring_nf

open Classical in
/-- The exceptional-zero damping factor `E` in [Stark1974], Section 2, Lemma 2 (p. 138):
`E = (1 - β₀) / (σ₀ - β₀)` if `f` has a zero `β₀` in `starkZeroRegion d` (with
`σ₀ = 1 + (4 log d)⁻¹`), and `E = 1` otherwise. -/
def starkZeroFactor (f : ℂ → ℂ) (d : ℝ) : ℝ :=
  if h : ∃ s ∈ starkZeroRegion d, f s = 0 then
    (1 - h.choose.re) / (1 + (4 * Real.log d)⁻¹ - h.choose.re)
  else 1

/-- When `f` has no zeros in `starkZeroRegion d`, `starkZeroFactor f d = 1`. -/
theorem starkZeroFactor_eq_one_of_ne_zero {f : ℂ → ℂ} {d : ℝ}
    (h : ∀ s ∈ starkZeroRegion d, f s ≠ 0) :
    starkZeroFactor f d = 1 := by
  classical
  unfold starkZeroFactor
  split_ifs with hex
  · rcases hex with ⟨s, hs, hfs⟩
    exact False.elim (h s hs hfs)
  · rfl

/-- When `f` has a unique zero `β₀ : ℝ` in `starkZeroRegion d`, `starkZeroFactor f d` evaluates to
`(1 - β₀) / (σ₀ - β₀)` with `σ₀ = 1 + (4 log d)⁻¹`. -/
theorem starkZeroFactor_eq_of_zero {f : ℂ → ℂ} {d β₀ : ℝ}
    (hS : {s ∈ starkZeroRegion d | f s = 0}.Subsingleton)
    (hmem : (β₀ : ℂ) ∈ starkZeroRegion d) (hzero : f (β₀ : ℂ) = 0) :
    starkZeroFactor f d = (1 - β₀) / (1 + (4 * Real.log d)⁻¹ - β₀) := by
  classical
  unfold starkZeroFactor
  have hex : ∃ s ∈ starkZeroRegion d, f s = 0 := ⟨(β₀ : ℂ), hmem, hzero⟩
  rw [dite_eq_left hex]
  have heq : hex.choose = (β₀ : ℂ) := hS hex.choose_spec ⟨hmem, hzero⟩
  rw [heq, Complex.ofReal_re]

private lemma inv_four_mul_log_lt_quarter {d : ℝ} (hd3 : 3 ≤ d) :
    (4 * Real.log d)⁻¹ < 1 / 4 := by
  have hlog : 1 < Real.log d := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
  rw [inv_lt_comm₀ (by positivity) (by norm_num)]
  linarith

/-- Any zero of `D.f` in `starkZeroRegion d` (`d ≥ 3`) when unique there is real and lies in
`(0, 1)` ([Stark1974], Section 2, Lemma 2 (iii), p. 138). -/
theorem stark_exceptional_zero_is_real (D : CompletedLData) {d : ℝ} (hd3 : 3 ≤ d)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    {s : ℂ} (hs : s ∈ starkZeroRegion d) (hfs : D.f s = 0) :
    s.im = 0 ∧ 0 < s.re ∧ s.re < 1 := by
  have hinv_lt : (4 * Real.log d)⁻¹ < 1 / 4 := inv_four_mul_log_lt_quarter hd3
  have hs_re_pos : 0 < s.re := by linarith [hs.1]
  have hconj_mem : starRingEnd ℂ s ∈ starkZeroRegion d := by
    refine ⟨?_, ?_⟩
    · simpa using hs.1
    · simpa [abs_neg] using hs.2
  have hconj_zero : D.f (starRingEnd ℂ s) = 0 := by
    rw [D.f_conj, hfs, map_zero]
  have heq : starRingEnd ℂ s = s := hS_unique ⟨hconj_mem, hconj_zero⟩ ⟨hs, hfs⟩
  have him : s.im = 0 := Complex.conj_eq_iff_im.mp heq
  have hg0 : D.g s = 0 := by
    rw [D.g_eq_of_re_pos s hs_re_pos, hfs, mul_zero]
  exact ⟨him, D.g_zeros_strip s hg0⟩

private lemma h_div_sq_add_sq_le_two {x x₁ y : ℝ} (hx : 0 ≤ x) (hxx₁ : x ≤ x₁) (hy : 0 ≤ y)
    (hcond : x₁ < 2 * y ∨ (1 / 2) * x₁ ≤ x) :
    x / (x ^ 2 + y ^ 2) ≤ 2 * (x₁ / (x₁ ^ 2 + y ^ 2)) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_div]
    positivity
  have hx₁ : 0 ≤ x₁ := hx.trans hxx₁
  have hden1 : 0 < x ^ 2 + y ^ 2 := by positivity
  have hden2 : 0 < x₁ ^ 2 + y ^ 2 := by nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ hden1 hden2]
  rcases hcond with hy_big | hx_big
  · have hpos : 0 ≤ x₁ * (2 * (2 * x - x₁) ^ 2 + 3 * x * x₁) +
        (2 * x₁ - x) * (4 * y ^ 2 - x₁ ^ 2) :=
      add_nonneg (mul_nonneg hx₁ (by positivity)) (mul_nonneg (by linarith) (by nlinarith))
    linarith
  · have hpos : 0 ≤ x * x₁ * (2 * x - x₁) + y ^ 2 * (2 * x₁ - x) :=
      add_nonneg (mul_nonneg (mul_nonneg hx hx₁) (by linarith))
        (mul_nonneg (sq_nonneg y) (by linarith))
    linarith

private lemma re_one_div_sub_add_conj (r : ℝ) (ρ : ℂ) :
    (1 / ((r : ℂ) - ρ) + 1 / ((r : ℂ) - starRingEnd ℂ ρ)).re =
      2 * ((r - ρ.re) / ((r - ρ.re) ^ 2 + ρ.im ^ 2)) := by
  have hconj : ((r : ℂ) - starRingEnd ℂ ρ)⁻¹ = starRingEnd ℂ ((r : ℂ) - ρ)⁻¹ := by
    rw [map_inv₀, map_sub, Complex.conj_ofReal]
  simp only [one_div, hconj, Complex.add_re, Complex.conj_re, Complex.inv_re,
    Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    zero_sub]
  ring

private lemma summable_re_zero_term (D : CompletedLData) {r : ℝ} (hr : 1 ≤ r) :
    Summable (fun p : DivisorZeroIndex₀ D.g Set.univ =>
      (r - p.val.re) / ((r - p.val.re) ^ 2 + p.val.im ^ 2)) := by
  have hrC : (1 : ℝ) ≤ (r : ℂ).re := by simpa using hr
  have hsm := (Complex.reCLM.hasSum
    (summable_pair_sub D (D.g_ne_zero_of_one_le_re hrC)).hasSum).summable
  refine (hsm.mul_left (1 / 2 : ℝ)).congr fun p => ?_
  rw [Complex.reCLM_apply, re_one_div_sub_add_conj]
  ring

private lemma tsum_re_zero_pair_eq (D : CompletedLData) {r : ℝ} (hr : 1 ≤ r) :
    ((1 / 2 : ℂ) * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (1 / ((r : ℂ) - p.val) + 1 / ((r : ℂ) - starRingEnd ℂ p.val))).re =
      ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (r - p.val.re) / ((r - p.val.re) ^ 2 + p.val.im ^ 2) := by
  have hrC : (1 : ℝ) ≤ (r : ℂ).re := by simpa using hr
  have hsm := summable_pair_sub D (D.g_ne_zero_of_one_le_re hrC)
  let S : ℂ := ∑' p : DivisorZeroIndex₀ D.g Set.univ,
    (1 / ((r : ℂ) - p.val) + 1 / ((r : ℂ) - starRingEnd ℂ p.val))
  have hre : S.re = ∑' p : DivisorZeroIndex₀ D.g Set.univ,
      2 * ((r - p.val.re) / ((r - p.val.re) ^ 2 + p.val.im ^ 2)) := by
    change (Complex.reCLM S) = _
    rw [← (Complex.reCLM.hasSum hsm.hasSum).tsum_eq]
    exact tsum_congr fun p => by rw [Complex.reCLM_apply, re_one_div_sub_add_conj]
  change ((1 / 2 : ℂ) * S).re = _
  rw [show ((1 / 2 : ℂ) * S).re = (1 / 2 : ℝ) * S.re by simp, hre, ← tsum_mul_left]
  exact tsum_congr fun p => by ring

private lemma divisor_g_simple_in_region (D : CompletedLData) {d : ℝ} (hd3 : 3 ≤ d)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    (hS_simple : ∀ s ∈ starkZeroRegion d, D.f s = 0 → deriv D.f s ≠ 0) :
    {p : DivisorZeroIndex₀ D.g Set.univ | p.val ∈ starkZeroRegion d}.Subsingleton := by
  intro p hp q hq
  have hinv_lt : (4 * Real.log d)⁻¹ < 1 / 4 := inv_four_mul_log_lt_quarter hd3
  have hp_pos : 0 < p.val.re := by linarith [hp.1]
  have hfp : D.f p.val = 0 := D.f_eq_zero_of_g_eq_zero hp_pos (divisor_val_eq_zero D p)
  have hfq : D.f q.val = 0 :=
    D.f_eq_zero_of_g_eq_zero (by linarith [hq.1]) (divisor_val_eq_zero D q)
  have hpq_val : p.val = q.val := hS_unique ⟨hp, hfp⟩ ⟨hq, hfq⟩
  have hmem := D.re_pos_mem_poleFreeSet hp_pos
  have hev : D.g =ᶠ[𝓝 p.val] fun w => CompletedLData.gammaPrefix D w * D.f w :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_re).mem_nhds hp_pos)
      fun w hw => D.g_eq_of_re_pos w hw
  have hdg_ne : deriv D.g p.val ≠ 0 := by
    rw [hev.deriv_eq, deriv_fun_mul (D.gammaPrefix_differentiableAt hmem) (D.f_entire p.val),
      hfp, mul_zero, zero_add]
    exact mul_ne_zero (D.gammaPrefix_ne_zero hmem) (hS_simple p.val hp hfp)
  have hord1 : analyticOrderAt D.g p.val = 1 :=
    (D.g_order_one.differentiable.analyticAt p.val).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
      (divisor_val_eq_zero D p) hdg_ne
  have han := D.g_order_one.differentiable.differentiableOn.analyticOnNhd isOpen_univ
  have hlt : ∀ r : DivisorZeroIndex₀ D.g Set.univ, r.val = p.val → r.idx < 1 := fun r hr => by
    have h := r.idx_lt
    rwa [hr, divisor_eq_analyticOrderNatAt han (mem_univ _), analyticOrderNatAt, hord1] at h
  exact DivisorZeroIndex₀.ext hpq_val (by have := hlt p rfl; have := hlt q hpq_val.symm; omega)

open Classical in
private lemma zero_sum_le (D : CompletedLData) {d : ℝ} (hd3 : 3 ≤ d)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    (hS_simple : ∀ s ∈ starkZeroRegion d, D.f s = 0 → deriv D.f s ≠ 0)
    {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ0 : σ ≤ 1 + (4 * Real.log d)⁻¹) :
    ∑' p : DivisorZeroIndex₀ D.g Set.univ,
        (σ - p.val.re) / ((σ - p.val.re) ^ 2 + p.val.im ^ 2) ≤
      (if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0) +
        2 * ∑' p : DivisorZeroIndex₀ D.g Set.univ,
          (1 + (4 * Real.log d)⁻¹ - p.val.re) /
            ((1 + (4 * Real.log d)⁻¹ - p.val.re) ^ 2 + p.val.im ^ 2) := by
  set σ₀ : ℝ := 1 + (4 * Real.log d)⁻¹
  set B : ℝ := if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0
  have hlog_pos : 0 < Real.log d :=
    zero_lt_one.trans (Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3)
  have hσ0_ge : 1 ≤ σ₀ := le_add_of_nonneg_right (by positivity)
  have hsub := divisor_g_simple_in_region D hd3 hS_unique hS_simple
  let bterm : DivisorZeroIndex₀ D.g Set.univ → ℝ := fun p =>
    if p.val ∈ starkZeroRegion d then 1 / (σ - p.val.re) else 0
  have h_bterm_le : ∑' p : DivisorZeroIndex₀ D.g Set.univ, bterm p ≤ B := by
    by_cases hmem : ∃ p : DivisorZeroIndex₀ D.g Set.univ, p.val ∈ starkZeroRegion d
    · obtain ⟨p₀, hp₀⟩ := hmem
      have hts : ∑' p : DivisorZeroIndex₀ D.g Set.univ, bterm p = 1 / (σ - p₀.val.re) := by
        rw [tsum_eq_single p₀]
        · simp [bterm, hp₀]
        · exact fun p hp => ite_eq_right_iff.mpr fun hps => False.elim (hp (hsub hps hp₀))
      have hfp₀ : D.f p₀.val = 0 :=
        D.f_eq_zero_of_g_eq_zero (by linarith [hp₀.1, inv_four_mul_log_lt_quarter hd3])
          (divisor_val_eq_zero D p₀)
      have hex : ∃ s ∈ starkZeroRegion d, D.f s = 0 := ⟨p₀.val, hp₀, hfp₀⟩
      simp [B, dite_eq_left hex, hS_unique hex.choose_spec ⟨hp₀, hfp₀⟩, hts]
    · rw [show (∑' p : DivisorZeroIndex₀ D.g Set.univ, bterm p) = 0 by
        simp [bterm, not_exists.mp hmem]]
      dsimp only [B]
      split_ifs with hex
      · have hre := (stark_exceptional_zero_is_real D hd3 hS_unique hex.choose_spec.1
          hex.choose_spec.2).2.2
        exact one_div_nonneg.mpr (by linarith)
      · exact le_rfl
  have hsumm_b : Summable bterm :=
    summable_of_hasFiniteSupport <| hsub.finite.subset fun p hp => by
      simp only [bterm, Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hp
      exact hp.1
  have hsumm_σ := summable_re_zero_term D hσ1
  have hsumm_σ0 := (summable_re_zero_term D hσ0_ge).mul_left 2
  have hpt : ∀ p : DivisorZeroIndex₀ D.g Set.univ,
      (σ - p.val.re) / ((σ - p.val.re) ^ 2 + p.val.im ^ 2) ≤
        bterm p + 2 * ((σ₀ - p.val.re) / ((σ₀ - p.val.re) ^ 2 + p.val.im ^ 2)) := by
    intro p
    have hstrip := D.g_zeros_strip p.val (divisor_val_eq_zero D p)
    by_cases hp : p.val ∈ starkZeroRegion d
    · have him := (stark_exceptional_zero_is_real D hd3 hS_unique hp
        (D.f_eq_zero_of_g_eq_zero (by linarith [hp.1]) (divisor_val_eq_zero D p))).1
      have hEq : (σ - p.val.re) / ((σ - p.val.re) ^ 2 + p.val.im ^ 2) = bterm p := by
        simp only [bterm, ite_eq_left hp]
        rw [him, zero_pow two_ne_zero, add_zero, sq, div_mul_cancel_left₀ (by linarith), ← one_div]
      rw [hEq]
      exact le_add_of_nonneg_right
        (mul_nonneg two_pos.le (div_nonneg (by linarith) (by positivity)))
    · simp only [bterm, ite_eq_right hp, zero_add]
      have hcond : σ₀ - p.val.re < 2 * |p.val.im| ∨ (1 / 2) * (σ₀ - p.val.re) ≤ σ - p.val.re := by
        by_contra hnot
        push Not at hnot
        dsimp only [σ₀] at hnot
        exact hp ⟨by linarith [hnot.2], by linarith [hnot.1]⟩
      simpa only [sq_abs] using h_div_sq_add_sq_le_two (x := σ - p.val.re) (x₁ := σ₀ - p.val.re)
        (y := |p.val.im|) (by linarith) (by linarith) (abs_nonneg _) hcond
  refine (hsumm_σ.tsum_le_tsum hpt (hsumm_b.add hsumm_σ0)).trans ?_
  rw [hsumm_b.tsum_add hsumm_σ0, tsum_mul_left]
  linarith

private lemma monotone_gamma_comb {k x x₀ : ℝ} (hk : 0 ≤ k) (hx : 1 / 2 ≤ x)
    (hx0 : 0 < x₀) (hx0_5 : x₀ ≤ 5 / 4) :
    -(k * (deriv Real.Gamma x / Real.Gamma x)) +
        2 * (k * (deriv Real.Gamma x₀ / Real.Gamma x₀)) ≤
      -(k * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) := by
  have hmono : -(deriv Real.Gamma x / Real.Gamma x) ≤
      -(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) :=
    neg_le_neg (monotoneOn_logDeriv_realGamma (by norm_num) (show 0 < x by linarith) hx)
  have h1 := mul_le_mul_of_nonneg_left hmono hk
  have h2 : 2 * (k * (deriv Real.Gamma x₀ / Real.Gamma x₀)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos zero_le_two
      (mul_nonpos_of_nonneg_of_nonpos hk
        (logDeriv_realGamma_neg_of_le_five_fourths hx0 hx0_5).le)
  linarith

open Classical in
private lemma stark_logDeriv_f_le_of_mem_Icc (D : CompletedLData) {c₁ d : ℝ}
    (hd3 : 3 ≤ d)
    (hlogDeriv : ∀ σ : ℝ, 1 < σ → σ ≤ 5 / 4 →
      (logDeriv D.f σ).re ≤ 1 / σ + 1 / (σ - 1) + c₁ * Real.log D.α)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    (hS_simple : ∀ s ∈ starkZeroRegion d, D.f s = 0 → deriv D.f s ≠ 0)
    {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ0 : σ ≤ 1 + (4 * Real.log d)⁻¹) :
    (logDeriv D.f (σ : ℂ)).re ≤
      (if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0) +
        (2 / (1 + (4 * Real.log d)⁻¹) + 2 / ((1 + (4 * Real.log d)⁻¹) - 1) +
          (2 * c₁ + 1 / 2) * Real.log D.α -
          (((D.a + D.b + 2 * D.c : ℕ) : ℝ) / 2) *
            (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) := by
  set σ₀ : ℝ := 1 + (4 * Real.log d)⁻¹
  have hlog_pos : 0 < Real.log d :=
    zero_lt_one.trans (Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3)
  have hinv_lt : (4 * Real.log d)⁻¹ < 1 / 4 := inv_four_mul_log_lt_quarter hd3
  have hσ0_gt1 : 1 < σ₀ := lt_add_of_pos_right _ (by positivity)
  have hσ0_lt : σ₀ < 5 / 4 := by dsimp only [σ₀]; linarith
  have hdig : ∀ (k : ℝ) {x : ℝ}, 0 < x →
      ((k : ℂ) * Complex.digamma (x : ℂ)).re = k * (deriv Real.Gamma x / Real.Gamma x) :=
    fun k x hx => by rw [re_digamma_of_pos hx]; simp
  have hlemma1_real : ∀ r : ℝ, 1 ≤ r →
      ∑' p : DivisorZeroIndex₀ D.g Set.univ,
          (r - p.val.re) / ((r - p.val.re) ^ 2 + p.val.im ^ 2) =
        (1 / 2 : ℝ) * Real.log D.α +
          ((D.a : ℝ) / 2) * (deriv Real.Gamma (r / 2) / Real.Gamma (r / 2)) +
          ((D.b : ℝ) / 2) * (deriv Real.Gamma ((r + 1) / 2) / Real.Gamma ((r + 1) / 2)) +
          (D.c : ℝ) * (deriv Real.Gamma r / Real.Gamma r) +
          (logDeriv D.f (r : ℂ)).re := by
    intro r hr
    have hrC : (1 : ℝ) ≤ (r : ℂ).re := by simpa using hr
    have hmem := D.re_pos_mem_poleFreeSet (by linarith : 0 < (r : ℂ).re)
    have h1 := congrArg Complex.re
      (stark_lemma_one_tsum D (D.g_ne_zero_of_one_le_re hrC) hmem.1 hmem.2.1 hmem.2.2)
    rw [tsum_re_zero_pair_eq D hr,
      show (r : ℂ) / 2 = ((r / 2 : ℝ) : ℂ) by push_cast; rfl,
      show ((r : ℂ) + 1) / 2 = (((r + 1) / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (D.a : ℂ) / 2 = (((D.a : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (D.b : ℂ) / 2 = (((D.b : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (D.c : ℂ) = ((D.c : ℝ) : ℂ) by push_cast; rfl] at h1
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.one_re, Complex.div_ofNat_re, Complex.one_im, zero_div, zero_mul,
      hdig ((D.a : ℝ) / 2) (by linarith : 0 < r / 2),
      hdig ((D.b : ℝ) / 2) (by linarith : 0 < (r + 1) / 2),
      hdig (D.c : ℝ) (by linarith : 0 < r)] using h1
  have hsum_le := zero_sum_le D hd3 hS_unique hS_simple hσ1 hσ0
  rw [hlemma1_real σ hσ1, hlemma1_real σ₀ hσ0_gt1.le] at hsum_le
  have ha_bd := monotone_gamma_comb (k := (D.a : ℝ) / 2) (x := σ / 2) (x₀ := σ₀ / 2)
    (by positivity) (by linarith) (by linarith) (by linarith)
  have hb_bd := monotone_gamma_comb (k := (D.b : ℝ) / 2) (x := (σ + 1) / 2) (x₀ := (σ₀ + 1) / 2)
    (by positivity) (by linarith) (by linarith) (by linarith)
  have hc_bd := monotone_gamma_comb (k := (D.c : ℝ)) (x := σ) (x₀ := σ₀)
    (Nat.cast_nonneg D.c) (by linarith) (by linarith) hσ0_lt.le
  have hi := hlogDeriv σ₀ hσ0_gt1 hσ0_lt.le
  rw [mul_add, mul_add, mul_add, mul_add] at hsum_le
  set γh : ℝ := deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)
  suffices h : (logDeriv D.f (σ : ℂ)).re ≤
      (if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0) +
        (2 * (1 / σ₀) + 2 * (1 / (σ₀ - 1)) + 2 * (c₁ * Real.log D.α) +
          (1 / 2 : ℝ) * Real.log D.α -
          ((D.a : ℝ) / 2 * γh) - ((D.b : ℝ) / 2 * γh) - (D.c : ℝ) * γh) by
    refine h.trans_eq ?_
    congr 1
    push_cast
    ring
  linarith

private lemma bracket_mul_lt_log_const {α c₁ c₂ d : ℝ} {n : ℕ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hd3 : 3 ≤ d) (hdα : α ≤ d) (hα : 0 < α)
    (hlogd : c₂⁻¹ * (n : ℝ) ≤ Real.log d) :
    (2 / (1 + (4 * Real.log d)⁻¹) + 2 / ((1 + (4 * Real.log d)⁻¹) - 1) +
        (2 * c₁ + 1 / 2) * Real.log α -
        ((n : ℝ) / 2) * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) *
        ((1 + (4 * Real.log d)⁻¹) - 1) <
      Real.log (starkConst c₁ c₂) := by
  set σ₀ : ℝ := 1 + (4 * Real.log d)⁻¹
  have hlog_pos : 0 < Real.log d :=
    zero_lt_one.trans (Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3)
  have hsub : σ₀ - 1 = (4 * Real.log d)⁻¹ := by dsimp only [σ₀]; ring
  have hsub_pos : 0 < σ₀ - 1 := by rw [hsub]; positivity
  have hsub_lt : σ₀ - 1 < 1 / 4 := hsub ▸ inv_four_mul_log_lt_quarter hd3
  have ht1 : (2 / σ₀) * (σ₀ - 1) < 2 * (1 / 4 : ℝ) := by
    have h2σ : 2 / σ₀ < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    nlinarith
  have ht2 : (2 / (σ₀ - 1)) * (σ₀ - 1) = 2 := by field_simp [hsub_pos.ne']
  have hprod_le : ∀ x : ℝ, x ≤ Real.log d → x * (σ₀ - 1) ≤ 1 / 4 := fun x hx => by
    rw [hsub, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have ht3 : ((2 * c₁ + 1 / 2) * Real.log α) * (σ₀ - 1) ≤ (1 / 4 : ℝ) * (2 * c₁ + 1 / 2) := by
    have hdiv := hprod_le (Real.log α) (Real.log_le_log hα hdα)
    nlinarith [show 0 ≤ 2 * c₁ + 1 / 2 by linarith]
  have ht4 : (-((n : ℝ) / 2) * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))) * (σ₀ - 1) ≤
      -(c₂ / 8) * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) := by
    have hneg_gamma : 0 < -(deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2)) :=
      neg_pos.mpr (logDeriv_realGamma_neg_of_le_five_fourths (by norm_num) (by norm_num))
    have hn_le : (n : ℝ) * (σ₀ - 1) ≤ c₂ / 4 := by
      have hn : (n : ℝ) ≤ c₂ * Real.log d := (inv_mul_le_iff₀ hc₂).mp hlogd
      rw [hsub, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    nlinarith
  rw [starkConst, Real.log_exp]
  linarith

private lemma hasDerivAt_log_re_f (D : CompletedLData) {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (fun t : ℝ => Real.log ((D.f (t : ℂ)).re)) (logDeriv D.f (x : ℂ)).re x := by
  have hfre := D.f_pos_of_one_le hx
  have hC : HasDerivAt (fun t : ℝ => D.f (t : ℂ)) (deriv D.f (x : ℂ)) x :=
    (D.f_entire (x : ℂ)).hasDerivAt.comp_ofReal
  have hR : HasDerivAt (fun t : ℝ => (D.f (t : ℂ)).re) (deriv D.f (x : ℂ)).re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hC
  have him_eq : (fun t : ℝ => (D.f (t : ℂ)).im) = fun _ => (0 : ℝ) := funext fun t =>
    Complex.conj_eq_iff_im.mp (by simpa [Complex.conj_ofReal] using (D.f_conj (t : ℂ)).symm)
  have hderiv_im : (deriv D.f (x : ℂ)).im = 0 := by
    have hIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hC
    change HasDerivAt (fun t : ℝ => (D.f (t : ℂ)).im) (deriv D.f (x : ℂ)).im x at hIm
    rw [him_eq] at hIm
    exact hIm.unique (hasDerivAt_const x (0 : ℝ))
  have hld_re : (logDeriv D.f (x : ℂ)).re = (deriv D.f (x : ℂ)).re / (D.f (x : ℂ)).re := by
    have h1 : deriv D.f (x : ℂ) = ((deriv D.f (x : ℂ)).re : ℂ) := Complex.ext rfl hderiv_im
    have h2 : D.f (x : ℂ) = ((D.f (x : ℂ)).re : ℂ) := Complex.ext rfl hfre.1
    conv_lhs => rw [logDeriv_apply, h1, h2, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hld_re]
  simpa [div_eq_mul_inv] using hR.log hfre.2.ne'

open Classical in
private lemma starkZeroB_props (D : CompletedLData) {d : ℝ} (hd3 : 3 ≤ d)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton) :
    let σ₀ := 1 + (4 * Real.log d)⁻¹
    let B : ℝ → ℝ := fun σ =>
      if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0
    ContinuousOn B (Set.uIcc 1 σ₀) ∧
      ∫ σ in (1 : ℝ)..σ₀, B σ = -Real.log (starkZeroFactor D.f d) ∧
      0 < starkZeroFactor D.f d := by
  intro σ₀ B
  have hσ₀_gt1 : 1 < σ₀ := lt_add_of_pos_right _ (by
    have := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
    positivity)
  by_cases hex : ∃ s ∈ starkZeroRegion d, D.f s = 0
  · have hβ1 := (stark_exceptional_zero_is_real D hd3 hS_unique hex.choose_spec.1
      hex.choose_spec.2).2.2
    let β₀ : ℝ := hex.choose.re
    have hE : starkZeroFactor D.f d = (1 - β₀) / (σ₀ - β₀) := by
      unfold starkZeroFactor
      rw [dite_eq_left hex]
    have hB_eq : B = fun σ => 1 / (σ - β₀) := funext fun σ => by simp only [B, dite_eq_left hex, β₀]
    have hd_log : ∀ x ∈ Set.uIcc (1 : ℝ) σ₀,
        HasDerivAt (fun t : ℝ => Real.log (t - β₀)) (1 / (x - β₀)) x := fun x hx => by
      rw [Set.uIcc_of_le hσ₀_gt1.le] at hx
      simpa [one_div] using ((hasDerivAt_id' x).sub_const β₀).log (by linarith [hx.1])
    have hcont : ContinuousOn (fun t : ℝ => 1 / (t - β₀)) (Set.uIcc 1 σ₀) :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun x hx => by
        rw [Set.uIcc_of_le hσ₀_gt1.le] at hx; linarith [hx.1]
    refine ⟨hB_eq ▸ hcont, ?_, hE ▸ div_pos (by linarith) (by linarith)⟩
    rw [hB_eq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hcont.intervalIntegrable,
      hE, Real.log_div (by linarith) (by linarith)]
    ring
  · have hB_eq : B = fun _ => (0 : ℝ) := funext fun σ => by simp only [B, dite_eq_right hex]
    have hE : starkZeroFactor D.f d = 1 := by
      unfold starkZeroFactor
      rw [dite_eq_right hex]
    refine ⟨hB_eq ▸ continuousOn_const, ?_, hE.symm ▸ zero_lt_one⟩
    simp [hB_eq, hE]

/-- **Stark (1974), Section 2, Lemma 2, Eqs. (6)–(7) (pp. 137–139)**:
under `D : CompletedLData` (with `n = D.a + D.b + 2 * D.c`), `0 ≤ c₁`, `0 < c₂`, `3 ≤ d`,
`D.α ≤ d`, `c₂⁻¹ * n ≤ log d`, the logarithmic-derivative bound
`(logDeriv D.f σ).re ≤ 1 / σ + 1 / (σ - 1) + c₁ * log D.α` for `1 < σ ≤ 5 / 4`, and at most
one zero (counted with multiplicity: `hS_unique`, `hS_simple`) of `D.f` in
`starkZeroRegion d`, we have
`(starkConst c₁ c₂)⁻¹ * starkZeroFactor D.f d * (D.f σ₀).re < (D.f 1).re`
where `σ₀ = 1 + (4 * log d)⁻¹`.

Notes on source correspondence:
- Eq. (6) of [Stark1974] (p. 138) states the non-strict inequality `f(1) ≥ c₃⁻¹ E f(σ₀)`;
  Stark's derivation on p. 139 proves `<` since `d ≥ 3 > e` gives `σ₀ > 1` and
  `σ₀ - 1 = (4 log d)⁻¹ < 1/4` (so `(2 / σ₀) * (σ₀ - 1) < 2 * (1/4)`), and `≥` follows by `.le`.
- [Stark1974] (p. 137) writes "positive numbers `c₁, c₂` and `d`" and then uses `c₁ = 0` in
  Lemma 4 (p. 140); the proof only requires `0 ≤ c₁`.
- Hypothesis (i) on p. 138 is printed `1 ≤ σ ≤ 5/4`, intended as `1 < σ ≤ 5/4` since
  `1 / (σ - 1)` has a pole at `σ = 1` and is only evaluated at `σ = σ₀ ∈ (1, 5/4)`.
- This lemma bounds `(D.f 1).re` from below; rearranging gives an upper bound on `1 - β₀`,
  whereas Stark's effective upper bound on `β₀` (keeping a Siegel zero away from `1`) is not
  formalized here. -/
theorem stark_lemma_two (D : CompletedLData) {c₁ c₂ d : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (hd3 : 3 ≤ d) (hdα : D.α ≤ d)
    (hlogd : c₂⁻¹ * ((D.a + D.b + 2 * D.c : ℕ) : ℝ) ≤ Real.log d)
    (hlogDeriv : ∀ σ : ℝ, 1 < σ → σ ≤ 5 / 4 →
      (logDeriv D.f σ).re ≤ 1 / σ + 1 / (σ - 1) + c₁ * Real.log D.α)
    (hS_unique : {s ∈ starkZeroRegion d | D.f s = 0}.Subsingleton)
    (hS_simple : ∀ s ∈ starkZeroRegion d, D.f s = 0 → deriv D.f s ≠ 0) :
    (starkConst c₁ c₂)⁻¹ * starkZeroFactor D.f d *
        (D.f ((1 + (4 * Real.log d)⁻¹ : ℝ) : ℂ)).re <
      (D.f 1).re := by
  classical
  let σ₀ : ℝ := 1 + (4 * Real.log d)⁻¹
  have hlog : 1 < Real.log d := Cslib.ForMathlib.Real.one_lt_log_of_three_le hd3
  have hσ₀_gt1 : 1 < σ₀ := lt_add_of_pos_right _ (by positivity)
  let K : ℝ := 2 / σ₀ + 2 / (σ₀ - 1) + (2 * c₁ + 1 / 2) * Real.log D.α -
    (((D.a + D.b + 2 * D.c : ℕ) : ℝ) / 2) * (deriv Real.Gamma (1 / 2) / Real.Gamma (1 / 2))
  let B : ℝ → ℝ := fun σ =>
    if h : ∃ s ∈ starkZeroRegion d, D.f s = 0 then 1 / (σ - h.choose.re) else 0
  obtain ⟨hB_cont, hB_int, hE_pos⟩ := starkZeroB_props D hd3 hS_unique
  have hcont_f : ContinuousOn (fun t : ℝ => (logDeriv D.f (t : ℂ)).re) (Set.uIcc 1 σ₀) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    refine (((D.f_entire.contDiff (n := 1)).continuous_deriv le_rfl).comp
      Complex.continuous_ofReal).continuousOn.div
      (D.f_entire.continuous.comp Complex.continuous_ofReal).continuousOn fun t ht h0 => ?_
    have hp := (D.f_pos_of_one_le (Set.uIcc_of_le hσ₀_gt1.le ▸ ht).1).2
    rw [h0] at hp
    simp at hp
  have hf_int : ∫ σ in (1 : ℝ)..σ₀, (logDeriv D.f (σ : ℂ)).re =
      Real.log (D.f (σ₀ : ℂ)).re - Real.log (D.f (1 : ℂ)).re :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hasDerivAt_log_re_f D ((Set.uIcc_of_le hσ₀_gt1.le ▸ hx).1))
      hcont_f.intervalIntegrable
  have hint_le : ∫ σ in (1 : ℝ)..σ₀, (logDeriv D.f (σ : ℂ)).re ≤
      ∫ σ in (1 : ℝ)..σ₀, (B σ + K) :=
    intervalIntegral.integral_mono_on hσ₀_gt1.le hcont_f.intervalIntegrable
      (hB_cont.add continuousOn_const).intervalIntegrable fun σ hσ =>
        stark_logDeriv_f_le_of_mem_Icc D hd3 hlogDeriv hS_unique hS_simple hσ.1 hσ.2
  rw [intervalIntegral.integral_add hB_cont.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm (σ₀ - 1) K, hB_int, hf_int] at hint_le
  have hlt : K * (σ₀ - 1) < Real.log (starkConst c₁ c₂) :=
    bracket_mul_lt_log_const hc₁ hc₂ hd3 hdα D.α_pos hlogd
  have hc3_pos : 0 < starkConst c₁ c₂ := starkConst_pos c₁ c₂
  have hfσ₀_pos : 0 < (D.f (σ₀ : ℂ)).re := (D.f_pos_of_one_le hσ₀_gt1.le).2
  have hf1_pos : 0 < (D.f (1 : ℂ)).re := (D.f_pos_of_one_le le_rfl).2
  have hlog_ineq : Real.log ((starkConst c₁ c₂)⁻¹ * starkZeroFactor D.f d * (D.f (σ₀ : ℂ)).re) <
      Real.log (D.f (1 : ℂ)).re := by
    rw [Real.log_mul (mul_pos (inv_pos.mpr hc3_pos) hE_pos).ne' hfσ₀_pos.ne',
      Real.log_mul (inv_pos.mpr hc3_pos).ne' hE_pos.ne', Real.log_inv]
    linarith
  exact (Real.log_lt_log_iff (mul_pos (mul_pos (inv_pos.mpr hc3_pos) hE_pos) hfσ₀_pos)
    hf1_pos).mp hlog_ineq

end Cslib.NumberTheory.StarkSiegelZero
