/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.GowersNorm
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card

import CslibFrontier.Foundations.Analysis.Fourier.GowersProperties
import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.DicksonNormalForm
import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.AdditiveEnergy
import CslibFrontier.Foundations.Combinatorics.Additive.BalogSzemerediGowers
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Global and Affine-Subspace `U³` Inverse Theorems over `𝔽₂ⁿ`

This module proves the unconditional Samorodnitsky–Green–Tao `U³` inverse theorem over `𝔽₂ⁿ` and
its transfer to arbitrary affine subspaces `t + V ⊆ 𝔽₂ⁿ`, in five self-contained steps:

1. **Large derivative Fourier spectrum:** large `‖f‖_{U³} ≥ ε` yields a dense set `H ⊆ 𝔽₂ⁿ` and
   frequency map `φ : 𝔽₂ⁿ → 𝔽₂ⁿ` with `‖f̂_{Δ_h}(φ h)‖² ≥ ε⁸ / 2`.
2. **Gowers fourth-moment Cauchy–Schwarz:**
   `(∑_{h ∈ H} ‖f̂_{Δ_h}(φ h)‖²)⁴ ≤ 2ⁿ · E^+(graph(φ|_H))`.
3. **BSG + Ruzsa torsion Freiman + linear section:** extracts a global linear map
   `M : 𝔽₂ⁿ →ₗ 𝔽₂ⁿ` and shift `b` with large average derivative correlation
   `𝔼_h ‖f̂_{Δ_h}(M h + b)‖² ≥ c₁(ε) = 2^{-Ω(ε^{-640})}`.
4. **Symmetry argument:** forces `W = ker(M + Mᵀ)` (using `DicksonBent.dualLinearMap`) to satisfy
   `c₁² ≤ (|W| / 2ⁿ) · 𝔼_{d ∈ W} ‖f̂_{Δ_d}(M d)‖²`.
5. **Symmetric-bilinear integration, classicalization, and coset extension (`u3_inverse_f2`,
   `u3_inverse_affineSubspace`):** lifts `M|_W` to a classical quadratic plus rank-1 quarter phase,
   classicalizes, and averages over `Cslib.BitString.orthogonal W` to obtain a global degree-`≤ 2`
   polynomial correlating with `f` by at least `u3InverseBound ε = 2^{-Ω(ε^{-640})} > 0`,
   independently of `n`.

Note that the Ruzsa torsion Freiman bound yields an exponential dependence `2^{-Ω(ε^{-640})}`
rather than the polynomial Tulsiani–Wolf bound; upgrading to polynomial `U³` inverse bounds is
tracked in #18399.

## Main definitions

* `Cslib.BooleanAnalysis.QuadraticBogolyubov.quarterPhase`: non-classical quarter phase
  `0 ↦ 1, 1 ↦ i` (also consumed by downstream quantum worst-case to average-case reductions).
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.u3InverseBound`: explicit `n`-independent exponential
  correlation lower bound `2^{-Ω(ε^{-640})}` for `u3_inverse_f2`.

## Main results

* `u3_inverse_f2`: unconditional global `U³` inverse theorem over `𝔽₂ⁿ` (exponential bound).
* `u3_inverse_affineSubspace`: unconditional `U³` inverse theorem on any affine subspace
  `t + V ⊆ 𝔽₂ⁿ` (exponential bound).
* `extend_quad_corr_from_coset`: lifts quadratic correlation from a coset `t₀ + W` to `𝔽₂ⁿ` by
  averaging over `W^⊥`.

## References

* A. Samorodnitsky, *Low-degree tests at large distances*, STOC 2007.
* B. Green and T. Tao, *An inverse theorem for the Gowers `U³(G)` norm*, Proc. Edinb. Math. Soc.
  51(1):73–153, 2008.
* D. Castro-Silva, A. Golovnev, T. Gur, and J. Wolf, *A Quadratic Bogolyubov Theorem and Quantum
  Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000 (Dec 2026), Appendix F.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate Pointwise

/-! ### Step 1: Large Derivative Fourier Spectrum -/

/-- Step 1 of the `U³` inverse theorem: large `‖f‖_{U³} ≥ ε` yields a dense set `H ⊆ 𝔽₂ⁿ` and
frequency map `φ : 𝔽₂ⁿ → 𝔽₂ⁿ` with large derivative Fourier coefficients
`‖f̂_{Δ_h}(φ h)‖² ≥ ε⁸ / 2`. -/
private theorem exists_large_deriv_fourier_set {n : ℕ} {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) (hu3 : ε ≤ gowersNorm 3 f) :
    ∃ (H : Finset (Fin n → ZMod 2)) (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)),
      (ε ^ 8 / 2) * (2 : ℝ) ^ n ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, ε ^ 8 / 2 ≤ ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 := by
  classical
  have hpow8 : ε ^ 8 ≤ 𝔼 h : Fin n → ZMod 2, gowersNorm 2 (mulDeriv h f) ^ 4 := by
    have h1 : ε ^ 8 ≤ ‖gowersNormPow 3 f‖ := by
      have h := gowersNorm_pow_two_pow 3 f
      rw [show (2 : ℕ) ^ 3 = 8 by decide] at h
      rw [← h]; exact pow_le_pow_left₀ hε.le hu3 8
    have havg := gowersNormPow_succ_eq_avg_mulDeriv 2 f
    have hre : ‖gowersNormPow 3 f‖ =
        𝔼 h : Fin n → ZMod 2, gowersNorm 2 (mulDeriv h f) ^ 4 := by
      have heq_each : ∀ h : Fin n → ZMod 2,
          gowersNormPow 2 (mulDeriv h f) =
            ((gowersNorm 2 (mulDeriv h f) ^ 4 : ℝ) : ℂ) := fun h => by
        rw [gowersNormPow_eq_ofReal_norm (by decide : 1 ≤ 2), ← gowersNorm_pow_two_pow 2]
        norm_num
      rw [havg, Fintype.expect_eq_sum_div_card]
      simp_rw [heq_each]
      rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rwa [← hre]
  have hφ_ex : ∀ h : Fin n → ZMod 2,
      ∃ α : Fin n → ZMod 2,
        gowersNorm 2 (mulDeriv h f) ^ 4 ≤
          ‖fourierCoeff (mulDeriv h f) (zmodPiChar α)‖ ^ 2 := fun h => by
    obtain ⟨χ, hχ⟩ := exists_addChar_gowersNorm_two_pow_four_le (mulDeriv h f)
    refine ⟨zmodPiChar.symm χ, ?_⟩
    rw [AddEquiv.apply_symm_apply]
    have hL2 : 𝔼 x : Fin n → ZMod 2, ‖mulDeriv h f x‖ ^ 2 ≤ 1 := by
      calc 𝔼 x : Fin n → ZMod 2, ‖mulDeriv h f x‖ ^ 2
          ≤ 𝔼 _x : Fin n → ZMod 2, (1 : ℝ) := Finset.expect_le_expect fun x _ => by
            have hb := norm_mulDeriv_le_one hf h x; nlinarith [norm_nonneg (mulDeriv h f x)]
        _ = 1 := by simp
    exact hχ.trans (mul_le_of_le_one_right (sq_nonneg _) hL2)
  choose φ hφ using hφ_ex
  let P : (Fin n → ZMod 2) → Prop :=
    fun h => ε ^ 8 / 2 ≤ ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2
  let H := univ.filter P
  refine ⟨H, φ, ?_, fun h hh => (mem_filter.mp hh).right⟩
  have hle1 : ∀ h : Fin n → ZMod 2,
      ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 ≤ 1 := fun h => by
    have h1 := norm_fourierCoeff_le (norm_mulDeriv_le_one hf h) (zmodPiChar (φ h))
    nlinarith [norm_nonneg (fourierCoeff (mulDeriv h f) (zmodPiChar (φ h)))]
  have hsum_ge : ε ^ 8 * (2 : ℝ) ^ n ≤
      ∑ h : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 := by
    have h2 : ε ^ 8 ≤
        𝔼 h : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 :=
      hpow8.trans (Finset.expect_le_expect fun h _ => hφ h)
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, ZMod.card] at h2
    push_cast at h2; exact (le_div_iff₀ (by positivity)).mp h2
  have hsplit := (Finset.sum_filter_add_sum_filter_not univ P
    (fun h => ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2)).symm
  have hA : ∑ h ∈ H, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 ≤ (H.card : ℝ) :=
    (Finset.sum_le_sum fun h _ => hle1 h).trans (by simp)
  have hB : ∑ h ∈ univ.filter (fun h => ¬ P h),
      ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 ≤ (ε ^ 8 / 2) * (2 : ℝ) ^ n := by
    calc _ ≤ ∑ _h ∈ univ.filter (fun h => ¬ P h), (ε ^ 8 / 2) :=
            Finset.sum_le_sum fun h hh => le_of_not_ge (mem_filter.mp hh).right
      _ ≤ ∑ _h : Fin n → ZMod 2, (ε ^ 8 / 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = (ε ^ 8 / 2) * (2 : ℝ) ^ n := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              ZMod.card, nsmul_eq_mul]; push_cast; ring
  linarith

/-! ### Step 2: Gowers Fourth-Moment Cauchy–Schwarz and Additive Energy -/

/-- Plancherel identity for derivative Fourier squares:
`‖f̂_{Δ_h}(α)‖² = 𝔼_u (∑_ξ ‖(g_u)̂(ξ)‖² (-1)^{ξ·h}) (-1)^{α·u}`
where `g_u(x) = f(x) conj(f(x+u))`. -/
private theorem norm_sq_fourierCoeff_mulDeriv_eq_expect {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (h α : Fin n → ZMod 2) :
    ((‖fourierCoeff (mulDeriv h f) (zmodPiChar α)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 u : Fin n → ZMod 2,
        (∑ ξ : Fin n → ZMod 2,
          ((‖fourierCoeff (fun x => f x * conj (f (x + u))) (zmodPiChar ξ)‖ ^ 2 : ℝ) : ℂ) *
            zmod2SignC (dotProduct ξ h)) * zmod2SignC (dotProduct α u) := by
  have hsq : ((‖fourierCoeff (mulDeriv h f) (zmodPiChar α)‖ ^ 2 : ℝ) : ℂ) =
      fourierCoeff (mulDeriv h f) (zmodPiChar α) *
        conj (fourierCoeff (mulDeriv h f) (zmodPiChar α)) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq, fourierCoeff_zmod2_eq]
  have hconj : conj (𝔼 y : Fin n → ZMod 2, mulDeriv h f y * zmod2SignC (dotProduct α y)) =
      𝔼 y : Fin n → ZMod 2, conj (mulDeriv h f y) * zmod2SignC (dotProduct α y) := by
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, map_natCast,
      zmod2SignC_conj]
  rw [hconj, Finset.expect_mul]
  simp_rw [Finset.mul_expect]
  have hshift : ∀ x : Fin n → ZMod 2,
      (𝔼 y : Fin n → ZMod 2,
        mulDeriv h f x * zmod2SignC (dotProduct α x) *
          (conj (mulDeriv h f y) * zmod2SignC (dotProduct α y))) =
      𝔼 u : Fin n → ZMod 2,
        (f (x + h) * conj (f (x + h + u))) * conj (f x * conj (f (x + u))) *
          zmod2SignC (dotProduct α u) := fun x => by
    refine (Fintype.expect_equiv (Equiv.addLeft x) _ _ fun u => ?_).symm
    simp only [Equiv.coe_addLeft, mulDeriv_apply, map_mul, Complex.conj_conj,
      dotProduct_add, zmod2SignC_add]
    have heq1 : x + u + h = x + h + u := by abel
    rw [heq1]
    have hsq' : zmod2SignC (dotProduct α x) * zmod2SignC (dotProduct α x) = 1 := by
      simpa [sq] using zmod2SignC_sq (dotProduct α x)
    linear_combination (f (x + h) * conj (f x) * conj (f (x + h + u)) * f (x + u) *
      zmod2SignC (dotProduct α u)) * hsq'.symm
  simp_rw [hshift]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun u _ => ?_
  rw [← Finset.expect_mul]
  congr 1
  have hpl := expect_translate_mul_conj_zmodPiChar (fun x => f x * conj (f (x + u))) h 0
  simpa [zmodPiChar_zmod2_apply] using hpl

/-- Weighted fourth-moment Cauchy–Schwarz inequality: if `0 ≤ w p ≤ M` and `∑ p, w p ≤ 1`, then
`(∑ p, w p * ‖S p‖)⁴ ≤ M * ∑ p, ‖S p‖⁴`. -/
private theorem sum_weighted_norm_pow_four_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (S : ι → ℂ) {M : ℝ}
    (hw0 : ∀ p, 0 ≤ w p) (hwM : ∀ p, w p ≤ M) (hwSum : ∑ p : ι, w p ≤ 1) :
    (∑ p : ι, w p * ‖S p‖) ^ 4 ≤ M * ∑ p : ι, ‖S p‖ ^ 4 := by
  have hcs1 : (∑ p : ι, w p * ‖S p‖) ^ 2 ≤ (∑ p : ι, w p) * (∑ p : ι, w p * ‖S p‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun p : ι => Real.sqrt (w p))
      (fun p : ι => Real.sqrt (w p) * ‖S p‖)
    have hL : ∀ p, Real.sqrt (w p) * (Real.sqrt (w p) * ‖S p‖) = w p * ‖S p‖ := fun p => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw0 p)]
    have hR1 : ∀ p, Real.sqrt (w p) ^ 2 = w p := fun p => Real.sq_sqrt (hw0 p)
    have hR2 : ∀ p, (Real.sqrt (w p) * ‖S p‖) ^ 2 = w p * ‖S p‖ ^ 2 := fun p => by
      rw [mul_pow, Real.sq_sqrt (hw0 p)]
    simpa only [hL, hR1, hR2] using h
  have hcs2 : (∑ p : ι, w p * ‖S p‖ ^ 2) ^ 2 ≤ (∑ p : ι, w p) * (∑ p : ι, w p * ‖S p‖ ^ 4) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun p : ι => Real.sqrt (w p))
      (fun p : ι => Real.sqrt (w p) * ‖S p‖ ^ 2)
    have hL : ∀ p, Real.sqrt (w p) * (Real.sqrt (w p) * ‖S p‖ ^ 2) = w p * ‖S p‖ ^ 2 := fun p => by
      rw [← mul_assoc, Real.mul_self_sqrt (hw0 p)]
    have hR1 : ∀ p, Real.sqrt (w p) ^ 2 = w p := fun p => Real.sq_sqrt (hw0 p)
    have hR2 : ∀ p, (Real.sqrt (w p) * ‖S p‖ ^ 2) ^ 2 = w p * ‖S p‖ ^ 4 := fun p => by
      rw [mul_pow, Real.sq_sqrt (hw0 p)]; ring
    simpa only [hL, hR1, hR2] using h
  have h1 : (∑ p : ι, w p * ‖S p‖) ^ 2 ≤ ∑ p : ι, w p * ‖S p‖ ^ 2 :=
    hcs1.trans ((mul_le_mul_of_nonneg_right hwSum
      (Finset.sum_nonneg fun p _ => mul_nonneg (hw0 p) (sq_nonneg _))).trans (one_mul _).le)
  calc (∑ p : ι, w p * ‖S p‖) ^ 4
      = ((∑ p : ι, w p * ‖S p‖) ^ 2) ^ 2 := by ring
    _ ≤ (∑ p : ι, w p * ‖S p‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ (∑ p : ι, w p) * (∑ p : ι, w p * ‖S p‖ ^ 4) := hcs2
    _ ≤ 1 * (∑ p : ι, w p * ‖S p‖ ^ 4) :=
        mul_le_mul_of_nonneg_right hwSum (Finset.sum_nonneg fun p _ => by
          exact mul_nonneg (hw0 p) (by positivity))
    _ = ∑ p : ι, w p * ‖S p‖ ^ 4 := one_mul _
    _ ≤ ∑ p : ι, M * ‖S p‖ ^ 4 :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hwM p) (by positivity)
    _ = M * ∑ p : ι, ‖S p‖ ^ 4 := by rw [← Finset.mul_sum]

/-- Bijection identifying the additive energy of `graph(φ|_H)` with additive quadruples in `H⁴`
that simultaneously preserve `φ`. -/
private theorem card_graph_addEnergy_eq {n : ℕ} (H : Finset (Fin n → ZMod 2))
    (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun ((a, b), (c, d)) =>
        a + b = c + d ∧ φ a + φ b = φ c + φ d).card =
      Finset.addEnergy (H.image fun h => (h, φ h)) (H.image fun h => (h, φ h)) := by
  classical
  rw [Finset.addEnergy_eq_card_filter]
  refine Finset.card_bij
    (fun ((a, b), (c, d)) _ => (((a, φ a), (b, φ b)), ((c, φ c), (d, φ d))))
    (fun ((a, b), (c, d)) ht => by
      rcases mem_filter.mp ht with ⟨hmem, h1, h2⟩
      rcases mem_product.mp hmem with ⟨hm1, hm2⟩
      rcases mem_product.mp hm1 with ⟨ha, hb⟩
      rcases mem_product.mp hm2 with ⟨hc, hd⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ ha,
        mem_image_of_mem _ hb⟩, mem_product.mpr ⟨mem_image_of_mem _ hc,
        mem_image_of_mem _ hd⟩⟩, Prod.ext h1 h2⟩)
    (fun _ _ _ _ heq => by
      rcases Prod.mk.inj heq with ⟨hL, hR⟩
      rcases Prod.mk.inj hL with ⟨ha, hb⟩
      rcases Prod.mk.inj hR with ⟨hc, hd⟩
      exact Prod.ext (Prod.ext (Prod.mk.inj ha).left (Prod.mk.inj hb).left)
        (Prod.ext (Prod.mk.inj hc).left (Prod.mk.inj hd).left))
    (fun q hq => by
      rcases q with ⟨⟨q11, q12⟩, ⟨q21, q22⟩⟩
      rcases mem_filter.mp hq with ⟨hmem, heq⟩
      rcases mem_product.mp hmem with ⟨hm1, hm2⟩
      rcases mem_product.mp hm1 with ⟨ha, hb⟩
      rcases mem_product.mp hm2 with ⟨hc, hd⟩
      rcases mem_image.mp ha with ⟨a, haH, rfl⟩
      rcases mem_image.mp hb with ⟨b, hbH, rfl⟩
      rcases mem_image.mp hc with ⟨c, hcH, rfl⟩
      rcases mem_image.mp hd with ⟨d, hdH, rfl⟩
      exact ⟨((a, b), (c, d)), mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨haH, hbH⟩,
        mem_product.mpr ⟨hcH, hdH⟩⟩, (Prod.ext_iff.mp heq).left, (Prod.ext_iff.mp heq).right⟩,
        rfl⟩)

/-- Fourth-moment character expansion of the additive energy of `graph(φ|_H)` over `𝔽₂ⁿ × 𝔽₂ⁿ`. -/
private theorem sum_phase_sum_pow_four_eq_addEnergy {n : ℕ} (H : Finset (Fin n → ZMod 2))
    (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    (∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      ‖∑ h ∈ H, zmod2SignC (dotProduct (φ h) p.fst + dotProduct p.snd h)‖ ^ 4) =
      (2 : ℝ) ^ (2 * n) * (Finset.addEnergy (H.image fun h => (h, φ h))
        (H.image fun h => (h, φ h)) : ℝ) := by
  classical
  let S : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℂ :=
    fun p => ∑ h ∈ H, zmod2SignC (dotProduct (φ h) p.fst + dotProduct p.snd h)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have hnorm4 : ∀ p, ((‖S p‖ ^ 4 : ℝ) : ℂ) = S p ^ 4 := fun p => by
    have him : (S p).im = 0 := by simp [S, zmod2SignC]
    have hre : S p = ((S p).re : ℂ) := Complex.ext rfl (by simp [him])
    conv_rhs => rw [hre]
    rw [← Complex.ofReal_pow]
    congr 1
    have hn : ‖S p‖ = |(S p).re| := by
      conv_lhs => rw [hre]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hn, show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  simp_rw [show ∀ p,
    ((‖∑ h ∈ H, zmod2SignC (dotProduct (φ h) p.fst + dotProduct p.snd h)‖ ^ 4 : ℝ) : ℂ) =
      S p ^ 4 from hnorm4]
  have hexpand : ∀ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      S p ^ 4 = ∑ t ∈ (H ×ˢ H) ×ˢ (H ×ˢ H),
        zmod2SignC (dotProduct (φ t.fst.fst + φ t.fst.snd + φ t.snd.fst + φ t.snd.snd) p.fst) *
          zmod2SignC (dotProduct (t.fst.fst + t.fst.snd + t.snd.fst + t.snd.snd) p.snd) :=
    fun p => by
      have h2 : S p ^ 2 = ∑ q ∈ H ×ˢ H,
          zmod2SignC (dotProduct (φ q.fst + φ q.snd) p.fst) *
            zmod2SignC (dotProduct (q.fst + q.snd) p.snd) := by
        dsimp only [S]
        rw [sq, Finset.sum_mul_sum, Finset.sum_product]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [← zmod2SignC_add, add_dotProduct, dotProduct_comm p.snd]
        congr 1
        ring
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq, h2, Finset.sum_mul_sum]
      conv_rhs => rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
      simp only [← zmod2SignC_add, add_dotProduct]
      congr 1
      ring
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have horth : ∀ v : Fin n → ZMod 2,
      (∑ u : Fin n → ZMod 2, zmod2SignC (dotProduct v u)) =
        if v = 0 then ((2 : ℝ) ^ n : ℂ) else 0 := fun v => by
    have h := expect_zmod2SignC_linComb v
    rw [Fintype.expect_eq_sum_div_card, div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
      Fintype.card_fun, Fintype.card_fin, ZMod.card] at h
    have hsum_eq : (∑ u : Fin n → ZMod 2, zmod2SignC (dotProduct v u)) =
        ∑ u : Fin n → ZMod 2, zmod2SignC (∑ j, u j * v j) :=
      Finset.sum_congr rfl fun _ _ => by
        rw [dotProduct_comm]
        rfl
    rw [hsum_eq, h]
    have hv0 : (∀ j, v j = 0) ↔ v = 0 := funext_iff.symm
    simp [hv0]
  have hquad :
      ∀ t : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) × ((Fin n → ZMod 2) × (Fin n → ZMod 2)),
      (∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2),
        zmod2SignC (dotProduct (φ t.fst.fst + φ t.fst.snd + φ t.snd.fst + φ t.snd.snd) p.fst) *
          zmod2SignC (dotProduct (t.fst.fst + t.fst.snd + t.snd.fst + t.snd.snd) p.snd)) =
      if (match t with | ((a, b), (c, d)) => a + b = c + d ∧ φ a + φ b = φ c + φ d)
        then ((2 : ℝ) ^ (2 * n) : ℂ) else 0 := fun ((a, b), (c, d)) => by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, horth, horth]
    have h1 : φ a + φ b + φ c + φ d = 0 ↔ φ a + φ b = φ c + φ d := by
      rw [add_assoc (φ a + φ b), funext_iff, funext_iff]
      refine forall_congr' fun _ => ?_
      simp only [Pi.add_apply]
      exact CharTwo.add_eq_zero
    have h2 : a + b + c + d = 0 ↔ a + b = c + d := by
      rw [add_assoc (a + b), funext_iff, funext_iff]
      refine forall_congr' fun _ => ?_
      simp only [Pi.add_apply]
      exact CharTwo.add_eq_zero
    simp only [h1, h2]
    by_cases ha : φ a + φ b = φ c + φ d <;> by_cases hb : a + b = c + d <;>
      simp [ha, hb, ← pow_add, two_mul]
  simp_rw [hquad, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    mul_comm, ← card_graph_addEnergy_eq H φ]

/-- Step 2 of the `U³` inverse theorem (Gowers 4th-moment Cauchy–Schwarz):
`(∑_{h ∈ H} ‖f̂_{Δ_h}(φ h)‖²)⁴ ≤ 2ⁿ · E^+(graph(φ|_H))`. -/
private theorem sum_deriv_fourier_pow_four_le_addEnergy {n : ℕ} {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (H : Finset (Fin n → ZMod 2))
    (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    (∑ h ∈ H, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2) ^ 4 ≤
      (2 : ℝ) ^ n * (Finset.addEnergy (H.image fun h => (h, φ h))
        (H.image fun h => (h, φ h)) : ℝ) := by
  classical
  let g : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℂ := fun u x => f x * conj (f (x + u))
  let w : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℝ :=
    fun p => ((2 : ℝ) ^ n)⁻¹ * ‖fourierCoeff (g p.fst) (zmodPiChar p.snd)‖ ^ 2
  let S : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℂ :=
    fun p => ∑ h ∈ H, zmod2SignC (dotProduct (φ h) p.fst + dotProduct p.snd h)
  have hid : ((∑ h ∈ H, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2), (w p : ℂ) * S p := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_sq_fourierCoeff_mulDeriv_eq_expect, Fintype.expect_eq_sum_div_card,
      Finset.sum_div]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [w, S, g, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Finset.mul_sum, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_pow, Nat.cast_ofNat, div_eq_inv_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [zmod2SignC_add]
    ring
  have hw0 : ∀ p, 0 ≤ w p := fun p => by positivity
  have hg1 : ∀ u x, ‖g u x‖ ≤ 1 := fun u x => by
    simp only [g, norm_mul, RCLike.norm_conj]
    calc ‖f x‖ * ‖f (x + u)‖ ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hw_le : ∀ p, w p ≤ ((2 : ℝ) ^ n)⁻¹ := fun p => by
    have hfc := norm_fourierCoeff_le (hg1 p.fst) (zmodPiChar p.snd)
    exact mul_le_of_le_one_right (by positivity)
      (by nlinarith [norm_nonneg (fourierCoeff (g p.fst) (zmodPiChar p.snd))])
  have hw_sum : ∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2), w p ≤ 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u, ∑ ξ : Fin n → ZMod 2, w (u, ξ) ≤ ((2 : ℝ) ^ n)⁻¹ := fun u => by
      simp only [w, ← Finset.mul_sum, sum_norm_sq_fourierCoeff_zmodPiChar]
      refine mul_le_of_le_one_right (by positivity) ?_
      calc 𝔼 x : Fin n → ZMod 2, ‖g u x‖ ^ 2
          ≤ 𝔼 _x : Fin n → ZMod 2, (1 : ℝ) := Finset.expect_le_expect fun x _ => by
            nlinarith [hg1 u x, norm_nonneg (g u x)]
        _ = 1 := by simp
    calc ∑ u : Fin n → ZMod 2, ∑ ξ : Fin n → ZMod 2, w (u, ξ)
        ≤ ∑ _u : Fin n → ZMod 2, ((2 : ℝ) ^ n)⁻¹ := Finset.sum_le_sum fun u _ => hinner u
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact mul_inv_cancel₀ (by positivity)
  have h1 : ∑ h ∈ H, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 ≤
      ∑ p, w p * ‖S p‖ := by
    have hnorm : ‖((∑ h ∈ H, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 : ℝ) : ℂ)‖ =
        ∑ h ∈ H, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← hnorm, hid]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 p)]
  have hcs := (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1 4).trans
    (sum_weighted_norm_pow_four_le w S hw0 hw_le hw_sum)
  rw [sum_phase_sum_pow_four_eq_addEnergy H φ] at hcs
  refine hcs.trans_eq ?_
  have hpow : ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (2 * n) = (2 : ℝ) ^ n := by
    rw [two_mul, pow_add, inv_mul_cancel_left₀ (by positivity)]
  rw [← mul_assoc, hpow]

/-! ### Step 3: BSG, Ruzsa Torsion Freiman, and Linear Derivative Approximation -/

/-- Explicit linear-approximation density constant extracted by BSG + Ruzsa torsion Freiman from
a `U³` norm lower bound `ε`. -/
private noncomputable def u3LinearApproxConst (ε : ℝ) : ℝ :=
  let ξ := ε ^ 40 / 32
  let K := 16384 * ξ⁻¹ ^ 4
  (ε ^ 16 / 16) * ξ / (K * (2 : ℝ) ^ Nat.floor (K ^ 4))

/-- Positivity of `u3LinearApproxConst ε` for `ε > 0`. -/
private theorem u3LinearApproxConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < u3LinearApproxConst ε := by
  unfold u3LinearApproxConst
  dsimp only
  positivity

/-- Linear section and vertical-kernel size bound for a subspace `U ≤ 𝔽₂ⁿ × 𝔽₂ⁿ` containing a
graph-like subset `A₀` on which the first projection is injective. -/
private theorem exists_linear_section_and_kernel_bound {n : ℕ}
    (U : Submodule (ZMod 2) ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    [DecidablePred fun p => p ∈ U]
    (A₀ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hA₀_sub : ∀ p ∈ A₀, p ∈ U)
    (hA₀_inj : ∀ p ∈ A₀, ∀ q ∈ A₀, p.fst = q.fst → p = q) :
    ∃ (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
      (K₀ : Finset (Fin n → ZMod 2)),
      (∀ p ∈ U, p.snd + M p.fst ∈ K₀) ∧
      K₀.card * A₀.card ≤ (univ.filter fun p => p ∈ U).card := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let π₁ : U →ₗ[ZMod 2] (Fin n → ZMod 2) := (LinearMap.fst (ZMod 2) _ _).comp U.subtype
  let U₁ : Submodule (ZMod 2) (Fin n → ZMod 2) := LinearMap.range π₁
  let π₁' : U →ₗ[ZMod 2] U₁ := LinearMap.rangeRestrict π₁
  have hsurj : Function.Surjective π₁' := LinearMap.surjective_rangeRestrict π₁
  obtain ⟨s, hs⟩ := π₁'.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  obtain ⟨U₁c, hU₁c⟩ := Submodule.exists_isCompl U₁
  let p₁ : (Fin n → ZMod 2) →ₗ[ZMod 2] U₁ := Submodule.projectionOnto U₁ U₁c hU₁c
  let M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    (LinearMap.snd (ZMod 2) _ _).comp (U.subtype.comp (s.comp p₁))
  let K₀ : Finset (Fin n → ZMod 2) := univ.filter fun y : Fin n → ZMod 2 => ((0, y) : _ × _) ∈ U
  refine ⟨M, K₀, ?_, ?_⟩
  · intro p hp
    have hp1 : p.fst ∈ U₁ := ⟨⟨p, hp⟩, rfl⟩
    have hp_proj : p₁ p.fst = ⟨p.fst, hp1⟩ :=
      Submodule.projectionOnto_apply_left hU₁c ⟨p.fst, hp1⟩
    let u := s ⟨p.fst, hp1⟩
    have hu_fst : u.val.fst = p.fst := by
      simpa [u, π₁', π₁] using congrArg Subtype.val (DFunLike.congr_fun hs ⟨p.fst, hp1⟩)
    have hu_snd : u.val.snd = M p.fst := by simp [M, u, hp_proj]
    have hsum : p + u.val = (0, p.snd + M p.fst) := by
      refine Prod.ext ?_ (by simp only [Prod.snd_add, hu_snd])
      simp only [Prod.fst_add, hu_fst]
      exact funext fun i => CharTwo.add_self_eq_zero (p.fst i)
    exact mem_filter.mpr ⟨mem_univ _, hsum ▸ U.add_mem hp u.property⟩
  · have hcardU : (univ.filter fun p => p ∈ U).card = 2 ^ Module.finrank (ZMod 2) U :=
      (Fintype.card_subtype _).symm.trans (card_submodule_zmod2 (V := U))
    have hcardU₁ : (univ.filter fun x => x ∈ U₁).card = 2 ^ Module.finrank (ZMod 2) U₁ :=
      (Fintype.card_subtype _).symm.trans (card_submodule_zmod2 (V := U₁))
    have hcardK₀ : K₀.card = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker π₁) := by
      have hbij : K₀.card = Fintype.card (LinearMap.ker π₁) := by
        refine Finset.card_bij
          (fun y hy => ⟨⟨(0, y), (mem_filter.mp hy).right⟩, rfl⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => congrArg (fun z => z.val.val.snd) h)
          (fun z _ => ⟨z.val.val.snd, mem_filter.mpr ⟨mem_univ _, by
            have hz0 : z.val.val.fst = 0 := LinearMap.mem_ker.mp z.property
            exact (Prod.ext hz0.symm rfl : (0, z.val.val.snd) = z.val.val) ▸ z.val.property⟩,
            Subtype.ext (Subtype.ext (Prod.ext (LinearMap.mem_ker.mp z.property).symm rfl))⟩)
      exact hbij.trans (card_submodule_zmod2 (V := LinearMap.ker π₁))
    have hA₀_le : A₀.card ≤ (univ.filter fun x => x ∈ U₁).card := by
      have hsub : A₀.image Prod.fst ⊆ univ.filter fun x => x ∈ U₁ := fun x hx => by
        rcases mem_image.mp hx with ⟨p, hp, rfl⟩
        exact mem_filter.mpr ⟨mem_univ _, ⟨⟨p, hA₀_sub p hp⟩, rfl⟩⟩
      have hinj : (A₀.image Prod.fst).card = A₀.card :=
        Finset.card_image_of_injOn fun p hp q hq h => hA₀_inj p hp q hq h
      exact hinj ▸ Finset.card_le_card hsub
    have hrn := LinearMap.finrank_range_add_finrank_ker π₁
    calc K₀.card * A₀.card
        ≤ K₀.card * (univ.filter fun x => x ∈ U₁).card := Nat.mul_le_mul_left _ hA₀_le
      _ = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker π₁) * 2 ^ Module.finrank (ZMod 2) U₁ := by
          rw [hcardK₀, hcardU₁]
      _ = 2 ^ Module.finrank (ZMod 2) U := by rw [← pow_add, add_comm, hrn]
      _ = (univ.filter fun p => p ∈ U).card := hcardU.symm

/-- Translating a finite subset of an `𝔽₂`-vector space turns its sumset into its difference set:
`(g₀ +ᵥ Γ') + (g₀ +ᵥ Γ') = Γ' - Γ'`. -/
private theorem vadd_add_vadd_eq_sub_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [DecidableEq E] (g₀ : E) (Γ' : Finset E) :
    (g₀ +ᵥ Γ') + (g₀ +ᵥ Γ') = Γ' - Γ' := by
  have hself : ∀ z : E, z + z = 0 := fun z => by
    have h := add_smul (1 : ZMod 2) (1 : ZMod 2) z
    simpa [show (1 : ZMod 2) + 1 = 0 by decide] using h.symm
  have hneg : ∀ z : E, -z = z := fun z => by
    calc -z = -z + (z + z) := by rw [hself z, add_zero]
      _ = (-z + z) + z := by abel
      _ = z := by rw [neg_add_cancel, zero_add]
  ext p
  simp only [Finset.mem_add, Finset.mem_sub, mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨x, hx, y, hy, ?_⟩
    rw [sub_eq_add_neg, hneg]
    calc x + y = (g₀ + g₀) + (x + y) := by rw [hself g₀, zero_add]
      _ = (g₀ + x) + (g₀ + y) := by abel
  · rintro ⟨x, hx, y, hy, rfl⟩
    refine ⟨g₀ + x, ⟨x, hx, rfl⟩, g₀ + y, ⟨y, hy, rfl⟩, ?_⟩
    rw [sub_eq_add_neg, hneg]
    calc (g₀ + x) + (g₀ + y) = (g₀ + g₀) + (x + y) := by abel
      _ = x + y := by rw [hself g₀, zero_add]

/-- Pigeonhole extraction of a dense affine fiber `p.snd = M p.fst + b` from a graph subset `Γ'`
whose translated `𝔽₂`-span has bounded doubling `K`. -/
private theorem exists_affine_graph_fiber {n : ℕ}
    (Γ' : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
    (hΓ'_ne : Γ'.Nonempty)
    (hΓ'_inj : ∀ p ∈ Γ', ∀ q ∈ Γ', p.fst = q.fst → p = q)
    {K : ℝ} (hK0 : 0 < K) (hΓ'_dbl : ((Γ' - Γ').card : ℝ) ≤ K * (Γ'.card : ℝ)) :
    ∃ (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2),
      (Γ'.card : ℝ) / (K * (2 : ℝ) ^ Nat.floor (K ^ 4)) ≤
        ((Γ'.filter fun p => p.snd = M p.fst + b).card : ℝ) := by
  classical
  obtain ⟨g₀, hg₀⟩ := hΓ'_ne
  let A₀ := g₀ +ᵥ Γ'
  have h0A₀ : (0 : (Fin n → ZMod 2) × (Fin n → ZMod 2)) ∈ A₀ :=
    mem_vadd_finset.mpr ⟨g₀, hg₀, Prod.ext
      (funext fun i => CharTwo.add_self_eq_zero (g₀.fst i))
      (funext fun i => CharTwo.add_self_eq_zero (g₀.snd i))⟩
  have hA₀_card : A₀.card = Γ'.card := by
    refine Finset.card_bij (fun y _ => y - g₀)
      (fun y hy => by
        rcases mem_vadd_finset.mp hy with ⟨x, hx, rfl⟩
        simpa [vadd_eq_add] using hx)
      (fun _ _ _ _ h => sub_left_injective h)
      (fun x hx => ⟨g₀ +ᵥ x, vadd_mem_vadd_finset hx, by simp [vadd_eq_add]⟩)
  have hA₀_dbl : ((A₀ + A₀).card : ℝ) ≤ K * (A₀.card : ℝ) := by
    rw [vadd_add_vadd_eq_sub_zmod2, hA₀_card]
    exact hΓ'_dbl
  let U := Submodule.span (ZMod 2) (A₀ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
  have hU_card := card_submodule_span_le_of_doubling A₀ h0A₀ hA₀_dbl
  have hA₀_inj : ∀ p ∈ A₀, ∀ q ∈ A₀, p.fst = q.fst → p = q := by
    intro p hp q hq hfst
    rcases mem_vadd_finset.mp hp with ⟨x, hx, rfl⟩
    rcases mem_vadd_finset.mp hq with ⟨y, hy, rfl⟩
    have hxy : x = y := hΓ'_inj x hx y hy (add_left_cancel hfst)
    rw [hxy]
  obtain ⟨M, K₀, hK₀_mem, hK₀_card⟩ :=
    exists_linear_section_and_kernel_bound U A₀ (fun _ hp => Submodule.subset_span hp) hA₀_inj
  have hK₀_le : (K₀.card : ℝ) ≤ K * (2 : ℝ) ^ Nat.floor (K ^ 4) := by
    have h1 : (K₀.card : ℝ) * (A₀.card : ℝ) ≤ K * (2 : ℝ) ^ Nat.floor (K ^ 4) * (A₀.card : ℝ) :=
      (by exact_mod_cast hK₀_card : _ ≤ ((univ.filter fun p => p ∈ U).card : ℝ)).trans hU_card
    have hΓ'_pos : 0 < Γ'.card := Finset.Nonempty.card_pos ⟨g₀, hg₀⟩
    exact le_of_mul_le_mul_right h1 (Nat.cast_pos.mpr (hA₀_card ▸ hΓ'_pos))
  let fiber : (Fin n → ZMod 2) → Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
    fun v => Γ'.filter fun p => p.snd = M p.fst + (M g₀.fst + g₀.snd + v)
  have hcover : ∀ p ∈ Γ', ∃ v ∈ K₀, p ∈ fiber v := fun p hp => by
    have hgp : g₀ + p ∈ U := Submodule.subset_span (mem_vadd_finset.mpr ⟨p, hp, rfl⟩)
    refine ⟨(g₀ + p).snd + M (g₀ + p).fst, hK₀_mem _ hgp, mem_filter.mpr ⟨hp, ?_⟩⟩
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    ext i
    simp only [Pi.add_apply]
    linear_combination -(CharTwo.add_self_eq_zero (M p.fst i) +
      CharTwo.add_self_eq_zero (M g₀.fst i) + CharTwo.add_self_eq_zero (g₀.snd i))
  have hK₀_ne : K₀.Nonempty := by
    obtain ⟨v, hv, _⟩ := hcover g₀ hg₀
    exact ⟨v, hv⟩
  have hsum_fib : (Γ'.card : ℝ) ≤ ∑ v ∈ K₀, ((fiber v).card : ℝ) := by
    have hsub : Γ' ⊆ K₀.biUnion fiber := fun p hp => by
      obtain ⟨v, hv, hpf⟩ := hcover p hp
      exact mem_biUnion.mpr ⟨v, hv, hpf⟩
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image K₀ (fun v => (fiber v).card) hK₀_ne
  refine ⟨M, M g₀.fst + g₀.snd + v₀, ?_⟩
  have h1 : (Γ'.card : ℝ) ≤ (K₀.card : ℝ) * ((fiber v₀).card : ℝ) :=
    hsum_fib.trans ((Finset.sum_le_sum fun v hv => (Nat.cast_le (α := ℝ)).mpr (hv₀_max v hv)).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]))
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h1.trans (mul_le_mul_of_nonneg_right hK₀_le (Nat.cast_nonneg _))

/-- Step 3 of the `U³` inverse theorem: BSG + Ruzsa's torsion Freiman + linear section +
pigeonhole produces a linear map `M : 𝔽₂ⁿ →ₗ 𝔽₂ⁿ` and shift `b` with large average derivative
correlation `𝔼_h ‖f̂_{Δ_h}(M h + b)‖² ≥ u3LinearApproxConst ε`. -/
private theorem exists_linear_deriv_approx_of_u3 {n : ℕ} {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hu3 : ε ≤ gowersNorm 3 f) :
    ∃ (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2),
      u3LinearApproxConst ε ≤
        𝔼 h : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 := by
  classical
  obtain ⟨H, φ, hH_card, hH_fourier⟩ := exists_large_deriv_fourier_set hf hε0 hu3
  let Γ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) := H.image fun h => (h, φ h)
  have hΓ_card : Γ.card = H.card :=
    Finset.card_image_of_injective H fun _ _ h => (Prod.mk.inj h).left
  set ξ : ℝ := ε ^ 40 / 32
  set K : ℝ := 16384 * ξ⁻¹ ^ 4
  have hξ_pos : 0 < ξ := by positivity
  have hK0 : 0 < K := by positivity
  have hE : ξ * (Γ.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ Γ : ℝ) := by
    have hsum_lo : (ε ^ 8 / 2) * (H.card : ℝ) ≤
        ∑ h ∈ H, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 := by
      calc (ε ^ 8 / 2) * (H.card : ℝ) = ∑ _h ∈ H, (ε ^ 8 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ _ := Finset.sum_le_sum hH_fourier
    have h4 := (pow_le_pow_left₀ (by positivity) hsum_lo 4).trans
      (sum_deriv_fourier_pow_four_le_addEnergy hf H φ)
    have hmul : (2 : ℝ) ^ n * (ξ * (Γ.card : ℝ) ^ 3) ≤
        (2 : ℝ) ^ n * (Finset.addEnergy Γ Γ : ℝ) := by
      rw [hΓ_card]
      calc (2 : ℝ) ^ n * (ξ * (H.card : ℝ) ^ 3)
          = (ε ^ 32 / 16) * ((ε ^ 8 / 2) * (2 : ℝ) ^ n) * (H.card : ℝ) ^ 3 := by
              dsimp only [ξ]
              ring
        _ ≤ (ε ^ 32 / 16) * (H.card : ℝ) * (H.card : ℝ) ^ 3 := by gcongr
        _ = ((ε ^ 8 / 2) * (H.card : ℝ)) ^ 4 := by ring
        _ ≤ (2 : ℝ) ^ n * (Finset.addEnergy Γ Γ : ℝ) := h4
    exact le_of_mul_le_mul_left hmul (by positivity)
  obtain ⟨Γ', hΓ'_sub, hΓ'_size, hΓ'_dbl⟩ := Cslib.balog_szemeredi_gowers_explicit Γ hξ_pos hE
  have hΓ'_ne : Γ'.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hpos : (0 : ℝ) < (1 / 4) * ξ * (Γ.card : ℝ) := by
      rw [hΓ_card]
      have hHp : (0 : ℝ) < (H.card : ℝ) := lt_of_lt_of_le (by positivity) hH_card
      positivity
    rw [hemp, Finset.card_empty, Nat.cast_zero] at hΓ'_size
    linarith
  have hΓ'_inj : ∀ p ∈ Γ', ∀ q ∈ Γ', p.fst = q.fst → p = q := by
    intro p hp q hq hfst
    rcases mem_image.mp (hΓ'_sub hp) with ⟨x, _, rfl⟩
    rcases mem_image.mp (hΓ'_sub hq) with ⟨y, _, rfl⟩
    cases hfst
    rfl
  obtain ⟨M, b, hfib_ge⟩ := exists_affine_graph_fiber Γ' hΓ'_ne hΓ'_inj hK0 hΓ'_dbl
  refine ⟨M, b, ?_⟩
  let fib := Γ'.filter fun p => p.snd = M p.fst + b
  let S : Finset (Fin n → ZMod 2) := fib.image Prod.fst
  have hS_card : S.card = fib.card := Finset.card_image_of_injOn fun p hp q hq hfst =>
    hΓ'_inj p (mem_filter.mp hp).left q (mem_filter.mp hq).left hfst
  have hS_good : ∀ h ∈ S,
      ε ^ 8 / 2 ≤ ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 := by
    intro h hh
    rcases mem_image.mp hh with ⟨p, hp, rfl⟩
    rcases mem_filter.mp hp with ⟨hpΓ', hpeq⟩
    rcases mem_image.mp (hΓ'_sub hpΓ') with ⟨h', hh'H, rfl⟩
    change φ h' = M h' + b at hpeq
    rw [← hpeq]
    exact hH_fourier h' hh'H
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  push_cast
  have hsum_S : (S.card : ℝ) * (ε ^ 8 / 2) ≤
      ∑ h : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 := by
    calc (S.card : ℝ) * (ε ^ 8 / 2) = ∑ _h ∈ S, (ε ^ 8 / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ S, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 :=
          Finset.sum_le_sum hS_good
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [le_div_iff₀ (by positivity)]
  calc u3LinearApproxConst ε * (2 : ℝ) ^ n
      = ((1 / 4) * ξ * ((ε ^ 8 / 2) * (2 : ℝ) ^ n)) / (K * (2 : ℝ) ^ Nat.floor (K ^ 4)) *
          (ε ^ 8 / 2) := by
          unfold u3LinearApproxConst
          dsimp only [ξ, K]
          ring
    _ ≤ ((1 / 4) * ξ * (Γ.card : ℝ)) / (K * (2 : ℝ) ^ Nat.floor (K ^ 4)) * (ε ^ 8 / 2) := by
        rw [hΓ_card]
        gcongr
    _ ≤ (Γ'.card : ℝ) / (K * (2 : ℝ) ^ Nat.floor (K ^ 4)) * (ε ^ 8 / 2) := by gcongr
    _ ≤ (S.card : ℝ) * (ε ^ 8 / 2) := by
        rw [hS_card]
        gcongr
    _ ≤ _ := hsum_S

/-! ### Step 4: Symmetry Argument and Rank Bound for `M + Mᵀ` -/

/-- Symmetry kernel `W = ker(M + Mᵀ)` of a linear map `M : 𝔽₂ⁿ →ₗ 𝔽₂ⁿ`, using
`Cslib.BooleanAnalysis.DicksonBent.dualLinearMap`. -/
private def symKer {n : ℕ} (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.ker (M + dualLinearMap M)

/-- Membership in `symKer M` is symmetry of `(M d) ⬝ᵥ u` against `(M u) ⬝ᵥ d`. -/
private theorem mem_symKer_iff {n : ℕ} (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2))
    (d : Fin n → ZMod 2) :
    d ∈ symKer M ↔ ∀ u : Fin n → ZMod 2, dotProduct (M d) u = dotProduct (M u) d := by
  rw [symKer, LinearMap.mem_ker, LinearMap.add_apply]
  constructor
  · intro h0 u
    have h := congrArg (fun v => dotProduct v u) h0
    rw [add_dotProduct, dotProduct_comm (dualLinearMap M d) u, dotProduct_dualLinearMap,
      zero_dotProduct] at h
    exact CharTwo.add_eq_zero.mp h
  · intro hsym
    ext i
    simp only [Pi.add_apply, Pi.zero_apply]
    have h1 : dotProduct (Pi.single i (1 : ZMod 2)) (M d) = M d i := by
      simp [dotProduct, Pi.single_apply]
    have h2 : dotProduct (Pi.single i (1 : ZMod 2)) (dualLinearMap M d) =
        dualLinearMap M d i := by
      simp [dotProduct, Pi.single_apply]
    rw [← h1, ← h2, dotProduct_dualLinearMap, dotProduct_comm (Pi.single i 1)]
    exact CharTwo.add_eq_zero.mpr (hsym (Pi.single i 1))

/-- Pointwise squared-norm expansion used inside the symmetry argument. -/
private theorem symmetry_argument_pointwise_sq {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (b x z : Fin n → ZMod 2) :
    ((‖𝔼 h : Fin n → ZMod 2, f (x + h) * f (z + h) *
        zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 h₁ : Fin n → ZMod 2, 𝔼 d : Fin n → ZMod 2,
        f (x + h₁) * f (z + h₁) * conj (f (x + h₁ + d)) * conj (f (z + h₁ + d)) *
          zmod2SignC (dotProduct ((M + dualLinearMap M) d) h₁ +
            dotProduct (M d) (x + z) + (dotProduct (M d) d + dotProduct b d)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have hconj :
      conj (𝔼 h : Fin n → ZMod 2, f (x + h) * f (z + h) *
        zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h)) =
      𝔼 h : Fin n → ZMod 2, conj (f (x + h)) * conj (f (z + h)) *
        zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h) := by
    simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, map_natCast,
      zmod2SignC_conj]
  rw [hconj, Finset.expect_mul]
  refine Finset.expect_congr rfl fun h₁ _ => ?_
  rw [Finset.mul_expect]
  refine (Fintype.expect_equiv (Equiv.addLeft h₁) _ _ fun d => ?_).symm
  simp only [Equiv.coe_addLeft]
  have hx : x + (h₁ + d) = x + h₁ + d := by abel
  have hz : z + (h₁ + d) = z + h₁ + d := by abel
  rw [hx, hz]
  have hphase :
      (dotProduct (M h₁) (x + z + h₁) + dotProduct b h₁) +
        (dotProduct (M (h₁ + d)) (x + z + (h₁ + d)) + dotProduct b (h₁ + d)) =
      dotProduct ((M + dualLinearMap M) d) h₁ +
        dotProduct (M d) (x + z) + (dotProduct (M d) d + dotProduct b d) := by
    simp only [map_add, LinearMap.add_apply, add_dotProduct, dotProduct_add]
    rw [dotProduct_comm (dualLinearMap M d) h₁, dotProduct_dualLinearMap]
    have h2z : (2 : ZMod 2) = 0 := by decide
    linear_combination (dotProduct (M h₁) x + dotProduct (M h₁) z + dotProduct (M h₁) h₁ +
      dotProduct b h₁) * h2z
  rw [← hphase, zmod2SignC_add]
  ring

/-- Exact algebraic identity behind the Green–Tao / Samorodnitsky symmetry argument. -/
private theorem symmetry_argument_identity {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2)
    [DecidablePred fun d => d ∈ symKer M] :
    (𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2,
      ((‖𝔼 h : Fin n → ZMod 2, f (x + h) * f (z + h) *
        zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h)‖ ^ 2 : ℝ) : ℂ)) =
    𝔼 d : Fin n → ZMod 2,
      (if d ∈ symKer M then (1 : ℂ) else 0) *
        zmod2SignC (dotProduct (M d) d + dotProduct b d) *
        conj (fourierCoeff (mulDeriv d f) (zmodPiChar (M d))) ^ 2 := by
  classical
  simp_rw [symmetry_argument_pointwise_sq]
  let F : (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → ℂ :=
    fun x z h₁ d =>
      f (x + h₁) * f (z + h₁) * conj (f (x + h₁ + d)) * conj (f (z + h₁ + d)) *
        zmod2SignC (dotProduct ((M + dualLinearMap M) d) h₁ +
          dotProduct (M d) (x + z) + (dotProduct (M d) d + dotProduct b d))
  calc (𝔼 x, 𝔼 z, 𝔼 h₁, 𝔼 d, F x z h₁ d)
      = 𝔼 x, 𝔼 h₁, 𝔼 z, 𝔼 d, F x z h₁ d :=
          Finset.expect_congr rfl fun _ _ => by rw [Finset.expect_comm]
    _ = 𝔼 h₁, 𝔼 x, 𝔼 z, 𝔼 d, F x z h₁ d := by rw [Finset.expect_comm]
    _ = 𝔼 h₁, 𝔼 x, 𝔼 d, 𝔼 z, F x z h₁ d :=
          Finset.expect_congr rfl fun _ _ =>
            Finset.expect_congr rfl fun _ _ => by rw [Finset.expect_comm]
    _ = 𝔼 h₁, 𝔼 d, 𝔼 x, 𝔼 z, F x z h₁ d :=
          Finset.expect_congr rfl fun _ _ => by rw [Finset.expect_comm]
    _ = 𝔼 d, 𝔼 h₁, zmod2SignC (dotProduct ((M + dualLinearMap M) d) h₁) *
          (zmod2SignC (dotProduct (M d) d + dotProduct b d) *
            conj (fourierCoeff (mulDeriv d f) (zmodPiChar (M d))) ^ 2) := by
        rw [Finset.expect_comm]
        refine Finset.expect_congr rfl fun d _ => Finset.expect_congr rfl fun h₁ _ => ?_
        have hshift_xz :
            (𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, F x z h₁ d) =
            𝔼 x' : Fin n → ZMod 2, 𝔼 z' : Fin n → ZMod 2,
              f x' * f z' * conj (f (x' + d)) * conj (f (z' + d)) *
                zmod2SignC (dotProduct ((M + dualLinearMap M) d) h₁ +
                  dotProduct (M d) (x' + z') + (dotProduct (M d) d + dotProduct b d)) := by
          refine Fintype.expect_equiv (Equiv.addRight h₁) _ _ fun x => ?_
          refine Fintype.expect_equiv (Equiv.addRight h₁) _ _ fun z => ?_
          have hxz : x + h₁ + (z + h₁) = x + z := funext fun i => by
            simp only [Pi.add_apply]
            linear_combination CharTwo.add_self_eq_zero (h₁ i)
          simp only [F, Equiv.coe_addRight, hxz]
        rw [hshift_xz]
        have hconj_fc : conj (fourierCoeff (mulDeriv d f) (zmodPiChar (M d))) =
            𝔼 x : Fin n → ZMod 2, f x * conj (f (x + d)) * zmod2SignC (dotProduct (M d) x) := by
          rw [fourierCoeff_zmod2_eq]
          simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, map_natCast,
            mulDeriv_apply, Complex.conj_conj, zmod2SignC_conj]
          exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => by ring)
        rw [hconj_fc, sq, Finset.expect_mul, Finset.mul_expect, Finset.mul_expect]
        refine Finset.expect_congr rfl fun x' _ => ?_
        rw [Finset.mul_expect, Finset.mul_expect, Finset.mul_expect]
        refine Finset.expect_congr rfl fun z' _ => ?_
        simp only [dotProduct_add, zmod2SignC_add]
        ring
    _ = _ := by
        refine Finset.expect_congr rfl fun d _ => ?_
        rw [← Finset.expect_mul, ← mul_assoc]
        refine congrArg (· * _) (congrArg (· * _) ?_)
        have horth := expect_zmod2SignC_linComb ((M + dualLinearMap M) d)
        have hsum_eq :
            (𝔼 h₁ : Fin n → ZMod 2, zmod2SignC (dotProduct ((M + dualLinearMap M) d) h₁)) =
            𝔼 h₁ : Fin n → ZMod 2, zmod2SignC (∑ j, h₁ j * (M + dualLinearMap M) d j) :=
          Finset.expect_congr rfl fun _ _ => by
            rw [dotProduct_comm]
            rfl
        rw [hsum_eq, horth]
        refine if_congr ?_ rfl rfl
        exact funext_iff.symm

/-- Algebraic rewriting of `𝔼_h ‖f̂_{Δ_h}(M h + b)‖²` separating the `(x, z)`-dependent factor
from the inner `h`-expectation. -/
private theorem expect_fourierCoeff_mulDeriv_rewrite {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    ((𝔼 h : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 : ℝ) : ℂ) =
      𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2,
        (conj (f x) * conj (f z) * zmod2SignC (dotProduct b (x + z))) *
          (𝔼 h : Fin n → ZMod 2, f (x + h) * f (z + h) *
            zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h)) := by
  have hterm : ∀ h : Fin n → ZMod 2,
      ((‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 : ℝ) : ℂ) =
      𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2,
        (conj (f x) * conj (f z) * zmod2SignC (dotProduct b (x + z))) *
          (f (x + h) * f (z + h) *
            zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h)) := fun h => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, fourierCoeff_zmod2_eq]
    have hconj :
        conj (𝔼 y : Fin n → ZMod 2, mulDeriv h f y * zmod2SignC (dotProduct (M h + b) y)) =
        𝔼 y : Fin n → ZMod 2, conj (mulDeriv h f y) * zmod2SignC (dotProduct (M h + b) y) := by
      simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_mul, map_natCast,
        zmod2SignC_conj]
    rw [hconj, Finset.expect_mul]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [Finset.mul_expect]
    refine (Fintype.expect_equiv (Equiv.addRight h) _ _ fun z => ?_).symm
    simp only [Equiv.coe_addRight, mulDeriv_apply, map_mul, Complex.conj_conj]
    have hzh : z + h + h = z := by
      ext i; simp only [Pi.add_apply]; linear_combination CharTwo.add_self_eq_zero (h i)
    rw [hzh]
    have hph : dotProduct (M h + b) x + dotProduct (M h + b) (z + h) =
        dotProduct b (x + z) + (dotProduct (M h) (x + z + h) + dotProduct b h) := by
      simp only [add_dotProduct, dotProduct_add]; ring
    exact (calc
      f (x + h) * conj (f x) * zmod2SignC (dotProduct (M h + b) x) *
          (conj (f z) * f (z + h) * zmod2SignC (dotProduct (M h + b) (z + h)))
        = conj (f x) * conj (f z) * (f (x + h) * f (z + h)) *
            (zmod2SignC (dotProduct (M h + b) x) * zmod2SignC (dotProduct (M h + b) (z + h))) := by
            ring
      _ = (conj (f x) * conj (f z) * zmod2SignC (dotProduct b (x + z))) *
            (f (x + h) * f (z + h) *
              zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h)) := by
            rw [← zmod2SignC_add, hph, zmod2SignC_add, zmod2SignC_add]; ring).symm
  rw [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, ← Fintype.expect_eq_sum_div_card]
  simp_rw [hterm]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun z _ => ?_
  rw [Finset.mul_expect]

/-- Step 4 of the `U³` inverse theorem (symmetry argument): large average correlation with a
linear map `M h + b` forces `W = symKer M` to satisfy
`c₁² ≤ (|W| / 2ⁿ) · 𝔼_{d ∈ W} ‖f̂_{Δ_d}(M d)‖²`. -/
private theorem symmetry_argument_rank_bound {n : ℕ} {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) [Fintype (symKer M)] (b : Fin n → ZMod 2)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hcorr : c₁ ≤ 𝔼 h : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2) :
    c₁ ^ 2 ≤ ((Fintype.card (symKer M) : ℝ) / (2 : ℝ) ^ n) *
      𝔼 d : symKer M, ‖fourierCoeff (mulDeriv d.val f) (zmodPiChar (M d.val))‖ ^ 2 := by
  classical
  let A : (Fin n → ZMod 2) × (Fin n → ZMod 2) → ℂ := fun p =>
    𝔼 h : Fin n → ZMod 2, f (p.fst + h) * f (p.snd + h) *
      zmod2SignC (dotProduct (M h) (p.fst + p.snd + h) + dotProduct b h)
  have hc₁_le_A : c₁ ≤ 𝔼 p : (Fin n → ZMod 2) × (Fin n → ZMod 2), ‖A p‖ := by
    have h1 : ‖((𝔼 h : Fin n → ZMod 2,
        ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 : ℝ) : ℂ)‖ =
        𝔼 h : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
    calc c₁ ≤ ‖((𝔼 h : Fin n → ZMod 2,
            ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 : ℝ) : ℂ)‖ := h1.symm ▸ hcorr
      _ ≤ 𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, ‖A (x, z)‖ := by
          rw [expect_fourierCoeff_mulDeriv_rewrite]
          refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun x _ => ?_)
          refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun z _ => ?_)
          rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, norm_zmod2SignC,
            mul_one]
          have hfxz : ‖f x‖ * ‖f z‖ ≤ 1 := by
            calc ‖f x‖ * ‖f z‖ ≤ 1 * 1 := mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact mul_le_of_le_one_left (norm_nonneg _) hfxz
      _ = 𝔼 p : (Fin n → ZMod 2) × (Fin n → ZMod 2), ‖A p‖ := by
          simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
            Nat.cast_mul, Finset.sum_div, div_div]
  have hcs : c₁ ^ 2 ≤ 𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, ‖A (x, z)‖ ^ 2 := by
    have hsq : (∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2), ‖A p‖) ^ 2 ≤
        (Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ) *
          ∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2), ‖A p‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq
        (univ : Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2))) (fun _ => (1 : ℝ)) (fun p => ‖A p‖)
    have hexp : (𝔼 p : (Fin n → ZMod 2) × (Fin n → ZMod 2), ‖A p‖) ^ 2 ≤
        𝔼 p : (Fin n → ZMod 2) × (Fin n → ZMod 2), ‖A p‖ ^ 2 := by
      simp only [Fintype.expect_eq_sum_div_card, div_pow]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (∑ p, ‖A p‖) ^ 2 * (Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ)
          ≤ ((Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ) * ∑ p, ‖A p‖ ^ 2) *
              (Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ) := by gcongr
        _ = (∑ p, ‖A p‖ ^ 2) *
              (Fintype.card ((Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℝ) ^ 2 := by ring
    refine (pow_le_pow_left₀ hc₁ hc₁_le_A 2).trans (hexp.trans_eq ?_)
    simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
      Nat.cast_mul, Finset.sum_div, div_div]
  have hnorm_id : (𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, ‖A (x, z)‖ ^ 2) ≤
      𝔼 d : Fin n → ZMod 2, (if d ∈ symKer M then (1 : ℝ) else 0) *
        ‖fourierCoeff (mulDeriv d f) (zmodPiChar (M d))‖ ^ 2 := by
    have hreal : ((𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, ‖A (x, z)‖ ^ 2 : ℝ) : ℂ) =
        𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, ((‖A (x, z)‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]
    have hnn : 0 ≤ 𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, ‖A (x, z)‖ ^ 2 :=
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
    rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hreal, symmetry_argument_identity]
    refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun d _ => ?_)
    rw [norm_mul, norm_mul, norm_zmod2SignC, mul_one, norm_pow, RCLike.norm_conj]
    split_ifs <;> simp
  refine (hcs.trans hnorm_id).trans_eq ?_
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [div_mul_div_comm, mul_comm ((2 : ℝ) ^ n),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  congr 1
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (univ.filter fun d => d ∈ symKer M)
    (fun d => by simp)
    (fun d => ‖fourierCoeff (mulDeriv d f) (zmodPiChar (M d))‖ ^ 2)

/-! ### Step 5: Symmetric-Bilinear Integration, Classicalization, and Global `U³` Inverse -/

/-- Non-classical quarter phase `i ^ |a|` (`0 ↦ 1`, `1 ↦ i`) on `ZMod 2`.
Kept public for downstream quantum worst-case to average-case reductions. -/
def quarterPhase (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else Complex.I

/-- Unit complex norm of `quarterPhase`. -/
@[simp, scoped grind =]
theorem norm_quarterPhase (a : ZMod 2) : ‖quarterPhase a‖ = 1 := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp [quarterPhase]

/-- Multiplicative derivative identity for `quarterPhase`:
`ψ (a + b) · conj(ψ a) = ψ b · (-1) ^ (a * b)`. -/
theorem quarterPhase_mul_conj (a b : ZMod 2) :
    quarterPhase (a + b) * conj (quarterPhase a) = quarterPhase b * zmod2SignC (a * b) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one b with rfl | rfl <;>
    simp [quarterPhase, h11]

/-- Classicalization decomposition of `quarterPhase` into linear characters `1` and `(-1)^a`. -/
theorem quarterPhase_eq_classical (a : ZMod 2) :
    quarterPhase a = ((1 + Complex.I) / 2) + ((1 - Complex.I) / 2) * zmod2SignC a := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp [quarterPhase] <;> ring

/-- Integrating a symmetric bilinear map on `W = symKer M`: there exist a global quadratic `q₀`
(`boolAlgDeg q₀ ≤ 2`) and diagonal vector `c` with
`quadPolarForm q₀ u v = (M u) ⬝ᵥ v + (c ⬝ᵥ u) * (c ⬝ᵥ v)` for all `u, v ∈ W`. -/
private theorem exists_quad_diagonal_lift_on_symKer {n : ℕ}
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    ∃ (q₀ : (Fin n → ZMod 2) → ZMod 2) (c : Fin n → ZMod 2),
      boolAlgDeg q₀ ≤ 2 ∧
      ∀ u ∈ symKer M, ∀ v ∈ symKer M,
        quadPolarForm q₀ u v = dotProduct (M u) v + dotProduct c u * dotProduct c v := by
  classical
  let W := symKer M
  have hdiag_add : ∀ u v : W, dotProduct (M (u.val + v.val)) (u.val + v.val) =
      dotProduct (M u.val) u.val + dotProduct (M v.val) v.val := fun u v => by
    have hsym := (mem_symKer_iff M u.val).mp u.property v.val
    simp only [map_add, add_dotProduct, dotProduct_add, hsym]
    linear_combination CharTwo.add_self_eq_zero (dotProduct (M v.val) u.val)
  let D : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u => dotProduct (M u.val) u.val
      map_add' := fun u v => hdiag_add u v
      map_smul' := fun a u => by rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp }
  obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl W
  let pW : (Fin n → ZMod 2) →ₗ[ZMod 2] W := Submodule.projectionOnto W Wc hWc
  let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := D.comp pW
  let c : Fin n → ZMod 2 := fun i => ℓ (Pi.single i 1)
  have hc_dot : ∀ x : Fin n → ZMod 2, dotProduct c x = ℓ x := fun x => by
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
      ext k
      simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    simp [dotProduct, c, mul_comm]
  have hc_diag : ∀ u ∈ W, dotProduct c u = dotProduct (M u) u := fun u hu => by
    rw [hc_dot u]
    simp [ℓ, pW, Submodule.projectionOnto_apply_left hWc ⟨u, hu⟩, D]
  let B' : (Fin n → ZMod 2) → (Fin n → ZMod 2) → ZMod 2 :=
    fun u v => dotProduct (M u) v + dotProduct c u * dotProduct c v
  have hB' : IsAltSymBilinOn W B' :=
    { add_right := fun u _ v₁ _ v₂ _ => by simp only [B', dotProduct_add]; ring
      symm := fun u hu v _ => by
        simp only [B', (mem_symKer_iff M u).mp hu v, mul_comm (dotProduct c u)]
      self_zero := fun u hu => by
        have hsq : dotProduct c u * dotProduct c u = dotProduct c u := by
          rcases ZMod.eq_zero_or_one (dotProduct c u) with h | h <;> simp [h]
        simp only [B']
        rw [hsq, hc_diag u hu, CharTwo.add_self_eq_zero] }
  obtain ⟨q₀, hq₀_deg, _, hq₀_pol, _⟩ := exists_quadLift_of_isAltSymBilinOn W hB'
  exact ⟨q₀, c, hq₀_deg, hq₀_pol⟩

/-- Integrating `g_t(u) = f(t + u) (-1)^{q₀ u} ψ(c · u)` on `W = symKer M` yields average `U²(W)⁴`
norm at least `𝔼_{d ∈ W} ‖f̂_{Δ_d}(M d)‖²`. -/
private theorem expect_gowersNorm_two_pow_four_ge_symKer {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) [Fintype (symKer M)]
    (q₀ : (Fin n → ZMod 2) → ZMod 2) (c : Fin n → ZMod 2)
    (hq₀ : ∀ u ∈ symKer M, ∀ v ∈ symKer M,
      quadPolarForm q₀ u v = dotProduct (M u) v + dotProduct c u * dotProduct c v) :
    (𝔼 d : symKer M, ‖fourierCoeff (mulDeriv d.val f) (zmodPiChar (M d.val))‖ ^ 2) ≤
      𝔼 t : Fin n → ZMod 2,
        gowersNorm 2 (fun u : symKer M =>
          f (t + u.val) * zmod2SignC (q₀ u.val) * quarterPhase (dotProduct c u.val)) ^ 4 := by
  classical
  let g : (Fin n → ZMod 2) → symKer M → ℂ :=
    fun t u => f (t + u.val) * zmod2SignC (q₀ u.val) * quarterPhase (dotProduct c u.val)
  have hnorm_deriv : ∀ (t : Fin n → ZMod 2) (d : symKer M),
      ‖𝔼 u : symKer M, mulDeriv d (g t) u‖ =
        ‖𝔼 u : symKer M,
          mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val))‖ := by
    intro t d
    let α : ℂ :=
      zmod2SignC (q₀ d.val + q₀ 0 + dotProduct (M d.val) t) * quarterPhase (dotProduct c d.val)
    have hα : ‖α‖ = 1 := by simp [α]
    have hpt : ∀ u : symKer M,
        mulDeriv d (g t) u = α * (mulDeriv d.val f (t + u.val) *
          zmod2SignC (dotProduct (M d.val) (t + u.val))) := fun u => by
      simp only [mulDeriv_apply, g, map_mul, zmod2SignC_conj, Submodule.coe_add, dotProduct_add]
      have hq : q₀ (u.val + d.val) + q₀ u.val =
          q₀ d.val + q₀ 0 + dotProduct (M d.val) u.val +
            dotProduct c d.val * dotProduct c u.val := by
        rw [quad_add_eq q₀ u.val d.val, hq₀ u.val u.property d.val d.property,
          (mem_symKer_iff M u.val).mp u.property d.val]
        linear_combination CharTwo.add_self_eq_zero (q₀ u.val)
      have hqp := quarterPhase_mul_conj (dotProduct c u.val) (dotProduct c d.val)
      have hsqt :
          zmod2SignC (dotProduct (M d.val) t) * zmod2SignC (dotProduct (M d.val) t) = 1 := by
        simpa [sq] using zmod2SignC_sq (dotProduct (M d.val) t)
      have hsqc : zmod2SignC (dotProduct c d.val * dotProduct c u.val) *
          zmod2SignC (dotProduct c u.val * dotProduct c d.val) = 1 := by
        rw [mul_comm (dotProduct c d.val)]; simpa [sq] using zmod2SignC_sq _
      have hadd_t : t + (u.val + d.val) = t + u.val + d.val := by abel
      rw [hadd_t]
      calc f (t + u.val + d.val) * zmod2SignC (q₀ (u.val + d.val)) *
              quarterPhase (dotProduct c u.val + dotProduct c d.val) *
              (conj (f (t + u.val)) * zmod2SignC (q₀ u.val) *
                conj (quarterPhase (dotProduct c u.val)))
          = (f (t + u.val + d.val) * conj (f (t + u.val))) *
              zmod2SignC (q₀ (u.val + d.val) + q₀ u.val) *
              (quarterPhase (dotProduct c u.val + dotProduct c d.val) *
                conj (quarterPhase (dotProduct c u.val))) := by rw [zmod2SignC_add]; ring
        _ = (f (t + u.val + d.val) * conj (f (t + u.val))) *
              zmod2SignC (q₀ d.val + q₀ 0 + dotProduct (M d.val) u.val +
                dotProduct c d.val * dotProduct c u.val) *
              (quarterPhase (dotProduct c d.val) *
                zmod2SignC (dotProduct c u.val * dotProduct c d.val)) := by rw [hq, hqp]
        _ = α * (f (t + u.val + d.val) * conj (f (t + u.val)) *
              (zmod2SignC (dotProduct (M d.val) t) * zmod2SignC (dotProduct (M d.val) u.val))) := by
              simp only [α, zmod2SignC_add]
              linear_combination
                (f (t + u.val + d.val) * conj (f (t + u.val)) * zmod2SignC (q₀ d.val) *
                  zmod2SignC (q₀ 0) * zmod2SignC (dotProduct (M d.val) u.val) *
                  quarterPhase (dotProduct c d.val)) * (hsqc - hsqt)
        _ = α * (f (t + u.val + d.val) * conj (f (t + u.val)) *
              zmod2SignC (dotProduct (M d.val) t + dotProduct (M d.val) u.val)) := by
              rw [zmod2SignC_add]
    simp_rw [hpt, ← Finset.mul_expect, norm_mul, hα, one_mul]
  change _ ≤ 𝔼 t : Fin n → ZMod 2, gowersNorm 2 (g t) ^ 4
  simp_rw [show ∀ t, gowersNorm 2 (g t) ^ 4 =
      𝔼 d : symKer M, ‖𝔼 u : symKer M, mulDeriv d (g t) u‖ ^ 2 from
    fun t => gowersNorm_two_pow_four_eq_expect_mulDeriv (g t), hnorm_deriv]
  rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun d _ => ?_
  have havg : fourierCoeff (mulDeriv d.val f) (zmodPiChar (M d.val)) =
      𝔼 t : Fin n → ZMod 2, 𝔼 u : symKer M,
        mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val)) := by
    rw [Finset.expect_comm, fourierCoeff_zmod2_eq]
    have hshift : ∀ u : symKer M,
        (𝔼 t : Fin n → ZMod 2, mulDeriv d.val f (t + u.val) *
          zmod2SignC (dotProduct (M d.val) (t + u.val))) =
        𝔼 x : Fin n → ZMod 2, mulDeriv d.val f x * zmod2SignC (dotProduct (M d.val) x) :=
      fun u => Fintype.expect_equiv (Equiv.addRight u.val) _ _ fun _ => rfl
    simp_rw [hshift]
    exact (Finset.expect_const (s := (univ : Finset (symKer M)))
      (a := 𝔼 x : Fin n → ZMod 2,
        mulDeriv d.val f x * zmod2SignC (dotProduct (M d.val) x))
      Finset.univ_nonempty).symm
  have hnorm_le : ‖fourierCoeff (mulDeriv d.val f) (zmodPiChar (M d.val))‖ ≤
      𝔼 t : Fin n → ZMod 2, ‖𝔼 u : symKer M,
        mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val))‖ := by
    rw [havg]; exact RCLike.norm_expect_le (K := ℝ)
  have hsq : (∑ t : Fin n → ZMod 2, ‖𝔼 u : symKer M,
      mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val))‖) ^ 2 ≤
      (Fintype.card (Fin n → ZMod 2) : ℝ) * ∑ t : Fin n → ZMod 2, ‖𝔼 u : symKer M,
        mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val))‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → ZMod 2))
      (fun _ => (1 : ℝ)) (fun t => ‖𝔼 u : symKer M,
        mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val))‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (∑ t, ‖𝔼 u : symKer M, mulDeriv d.val f (t + u.val) *
          zmod2SignC (dotProduct (M d.val) (t + u.val))‖) ^ 2 *
        (Fintype.card (Fin n → ZMod 2) : ℝ)
      ≤ ((Fintype.card (Fin n → ZMod 2) : ℝ) * ∑ t, ‖𝔼 u : symKer M,
          mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val))‖ ^ 2) *
        (Fintype.card (Fin n → ZMod 2) : ℝ) := by gcongr
    _ = _ := by ring

/-- Every complex additive character on a subspace `W ≤ 𝔽₂ⁿ` lifts to a global `𝔽₂`-linear
functional `ℓ : 𝔽₂ⁿ →ₗ 𝔽₂` satisfying `χ u = (-1) ^ ℓ(u)` for all `u ∈ W`. -/
private theorem exists_linearMap_of_addChar_zmod2 {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (χ : AddChar W ℂ) :
    ∃ ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ∀ u : W, χ u = zmod2SignC (ℓ u.val) := by
  classical
  have hpm : ∀ u : W, χ u = 1 ∨ χ u = -1 := fun u => by
    have hsq : χ u * χ u = 1 := by
      rw [← AddChar.map_add_eq_mul]
      have hu0 : u + u = 0 := Subtype.ext (funext fun i => CharTwo.add_self_eq_zero (u.val i))
      rw [hu0, AddChar.map_zero_eq_one]
    exact mul_self_eq_one_iff.mp hsq
  let φ_fun : W → ZMod 2 := fun u => if χ u = 1 then 0 else 1
  have hφ_eq : ∀ u : W, χ u = zmod2SignC (φ_fun u) := fun u => by
    rcases hpm u with h | h
    · simp [φ_fun, h]
    · have hne : χ u ≠ 1 := by rw [h]; norm_num
      rw [show φ_fun u = 1 by simp [φ_fun, hne]]
      simp [h]
  let φ : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := φ_fun
      map_add' := fun u v => zmod2SignC_injective (by
        rw [zmod2SignC_add, ← hφ_eq, ← hφ_eq, ← hφ_eq, AddChar.map_add_eq_mul])
      map_smul' := fun c u => by
        rcases ZMod.eq_zero_or_one c with rfl | rfl
        · simp [φ_fun, AddChar.map_zero_eq_one]
        · simp }
  obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl W
  let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := φ.comp (Submodule.projectionOnto W Wc hWc)
  refine ⟨ℓ, fun u => ?_⟩
  simp [ℓ, Submodule.projectionOnto_apply_left hWc u, φ, hφ_eq]

/-- Indicator formula for a subspace `W ≤ 𝔽₂ⁿ` via averaging characters over
`Cslib.BitString.orthogonal W`. -/
private theorem expect_zmod2SignC_orthogonal {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    [Fintype (Cslib.BitString.orthogonal W)] [DecidablePred fun y => y ∈ W] (y : Fin n → ZMod 2) :
    (𝔼 r : Cslib.BitString.orthogonal W, zmod2SignC (dotProduct r.val y)) =
      if y ∈ W then (1 : ℂ) else 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ψ : Cslib.BitString.orthogonal W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun r => dotProduct r.val y
      map_add' := fun r₁ r₂ => add_dotProduct r₁.val r₂.val y
      map_smul' := fun c r => smul_dotProduct c r.val y }
  rw [show (𝔼 r : Cslib.BitString.orthogonal W, zmod2SignC (dotProduct r.val y)) =
      𝔼 r : Cslib.BitString.orthogonal W, zmod2SignC (ψ r) from rfl,
    expect_zmod2SignC_linearMap ψ]
  refine if_congr ⟨fun hψ => ?_, fun hyW => ?_⟩ rfl rfl
  · rw [← Cslib.BitString.orthogonal_orthogonal W, Cslib.BitString.mem_orthogonal]
    exact fun r hr => DFunLike.congr_fun hψ ⟨r, hr⟩
  · exact LinearMap.ext fun r => by
      change dotProduct r.val y = 0
      rw [dotProduct_comm]
      exact (Cslib.BitString.mem_orthogonal.mp r.property) y hyW

/-- Extending a quadratic correlation from a coset `t₀ + W` of a subspace `W ≤ 𝔽₂ⁿ` to the whole
space `𝔽₂ⁿ` by averaging over `Cslib.BitString.orthogonal W`. -/
theorem extend_quad_corr_from_coset {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype W]
    (f : (Fin n → ZMod 2) → ℂ) (t₀ : Fin n → ZMod 2)
    {q₁ : (Fin n → ZMod 2) → ZMod 2} (hq₁ : boolAlgDeg q₁ ≤ 2) {δ : ℝ}
    (hcorr : δ ≤ ‖𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val)‖) :
    ∃ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 ∧
      ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * δ ≤
        ‖𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q x)‖ := by
  classical
  let q₂ : (Fin n → ZMod 2) → ZMod 2 := fun x => q₁ (x + t₀)
  have hcancel : ∀ v : Fin n → ZMod 2, t₀ + v + t₀ = v := fun v => funext fun i => by
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (t₀ i)
  have havg :
      𝔼 r : Cslib.BitString.orthogonal W, zmod2SignC (dotProduct r.val t₀) *
        (𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q₂ x + dotProduct r.val x)) =
      (((Fintype.card W : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) *
        𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val) := by
    simp_rw [Finset.mul_expect]
    rw [Finset.expect_comm]
    have hpt : ∀ x : Fin n → ZMod 2,
        (𝔼 r : Cslib.BitString.orthogonal W, zmod2SignC (dotProduct r.val t₀) *
          (f x * zmod2SignC (q₂ x + dotProduct r.val x))) =
        if x + t₀ ∈ W then f x * zmod2SignC (q₂ x) else 0 := fun x => by
      have h1 : ∀ r : Cslib.BitString.orthogonal W, zmod2SignC (dotProduct r.val t₀) *
          (f x * zmod2SignC (q₂ x + dotProduct r.val x)) =
          (f x * zmod2SignC (q₂ x)) * zmod2SignC (dotProduct r.val (x + t₀)) := fun r => by
        simp only [dotProduct_add, zmod2SignC_add]
        ring
      simp_rw [h1, ← Finset.mul_expect, expect_zmod2SignC_orthogonal]
      split_ifs <;> simp
    simp_rw [hpt, Fintype.expect_eq_sum_div_card]
    have hsum_eq : (∑ x : Fin n → ZMod 2, if x + t₀ ∈ W then f x * zmod2SignC (q₂ x) else 0) =
        ∑ u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x hx => ⟨x + t₀, (mem_filter.mp hx).right⟩)
        (fun _ _ => mem_univ _)
        (fun x₁ _ x₂ _ h => add_right_cancel (congrArg Subtype.val h))
        (fun u _ => ⟨t₀ + u.val, mem_filter.mpr ⟨mem_univ _, (hcancel u.val).symm ▸ u.property⟩,
          Subtype.ext (hcancel u.val)⟩)
        (fun x _ => by
          have h1 : t₀ + (x + t₀) = x := by
            rw [← add_assoc]
            exact hcancel x
          simp [q₂, h1])
    rw [hsum_eq, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    push_cast
    rw [← Finset.mul_sum, mul_div_assoc, div_mul_div_comm, mul_comm ((2 : ℂ) ^ n),
      mul_div_mul_left _ _ ((Nat.cast_ne_zero (R := ℂ)).mpr Fintype.card_ne_zero)]
  have hle_avg : ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * δ ≤
      𝔼 r : Cslib.BitString.orthogonal W,
        ‖𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q₂ x + dotProduct r.val x)‖ := by
    calc ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * δ
        ≤ ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) *
            ‖𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val)‖ :=
          mul_le_mul_of_nonneg_left hcorr (by positivity)
      _ = ‖(((Fintype.card W : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) *
            𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = ‖𝔼 r : Cslib.BitString.orthogonal W, zmod2SignC (dotProduct r.val t₀) *
            (𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q₂ x + dotProduct r.val x))‖ := by
          rw [← havg]
      _ ≤ 𝔼 r : Cslib.BitString.orthogonal W, ‖zmod2SignC (dotProduct r.val t₀) *
            (𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q₂ x + dotProduct r.val x))‖ :=
          RCLike.norm_expect_le (K := ℝ)
      _ = _ := Finset.expect_congr rfl fun r _ => by rw [norm_mul, norm_zmod2SignC, one_mul]
  obtain ⟨r₀, _, hr₀_max⟩ := Finset.exists_max_image (univ : Finset (Cslib.BitString.orthogonal W))
    (fun r => ‖𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q₂ x + dotProduct r.val x)‖) univ_nonempty
  refine ⟨fun x => q₂ x + dotProduct r₀.val x, ?_, ?_⟩
  · refine (boolAlgDeg_add_le _ _).trans (max_le ((boolAlgDeg_translate_le q₁ t₀).trans hq₁) ?_)
    have hdot : (fun x => dotProduct r₀.val x) = fun x => dotProduct x r₀.val :=
      funext fun x => dotProduct_comm r₀.val x
    change boolAlgDeg (fun x => dotProduct r₀.val x) ≤ 2
    rw [hdot]
    exact (boolAlgDeg_dotProduct_le_one r₀.val).trans (by decide)
  · exact hle_avg.trans ((Finset.expect_le_expect fun r hr => hr₀_max r hr).trans_eq
      (Finset.expect_const Finset.univ_nonempty _))

/-- Explicit `n`-independent exponential correlation lower bound `2^{-Ω(ε^{-640})}` for the
unconditional global `U³` inverse theorem over `𝔽₂ⁿ` (derived via Ruzsa's torsion Freiman
theorem rather than Tulsiani–Wolf's polynomial bound). -/
noncomputable def u3InverseBound (ε : ℝ) : ℝ :=
  (u3LinearApproxConst ε) ^ 3 / 2

/-- Positivity of `u3InverseBound ε` for `ε > 0`. -/
theorem u3InverseBound_pos {ε : ℝ} (hε : 0 < ε) : 0 < u3InverseBound ε := by
  unfold u3InverseBound
  have hc := u3LinearApproxConst_pos hε
  positivity

/-- **Unconditional Global `U³` Inverse Theorem over `𝔽₂ⁿ` (exponential Ruzsa bound)**
(Samorodnitsky 2007 / Green–Tao 2008): every `1`-bounded function `f : 𝔽₂ⁿ → ℂ` with
`‖f‖_{U³} ≥ ε` (`0 < ε`) correlates with a classical quadratic phase `(-1) ^ q(x)`
(`boolAlgDeg q ≤ 2`) by at least `u3InverseBound ε = 2^{-Ω(ε^{-640})} > 0`, independently of `n`. -/
theorem u3_inverse_f2 {n : ℕ} {f : (Fin n → ZMod 2) → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε) (hu3 : ε ≤ gowersNorm 3 f) :
    ∃ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 ∧
      u3InverseBound ε ≤ ‖𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q x)‖ := by
  classical
  set c₁ : ℝ := u3LinearApproxConst ε
  have hc₁_pos : 0 < c₁ := u3LinearApproxConst_pos hε0
  obtain ⟨M, b, hcorrM⟩ := exists_linear_deriv_approx_of_u3 hf hε0 hu3
  have hsym := symmetry_argument_rank_bound hf M b hc₁_pos.le hcorrM
  set W := symKer M
  set pW : ℝ := (Fintype.card W : ℝ) / (2 : ℝ) ^ n
  have havg_le1 : 𝔼 d : W, ‖fourierCoeff (mulDeriv d.val f) (zmodPiChar (M d.val))‖ ^ 2 ≤ 1 := by
    calc _ ≤ 𝔼 _d : W, (1 : ℝ) := Finset.expect_le_expect fun d _ => by
          have h1 := norm_fourierCoeff_le (norm_mulDeriv_le_one hf d.val) (zmodPiChar (M d.val))
          nlinarith [norm_nonneg (fourierCoeff (mulDeriv d.val f) (zmodPiChar (M d.val)))]
      _ = 1 := by simp
  have hpW_le1 : pW ≤ 1 := (div_le_one (by positivity)).mpr (by
    have hle : Fintype.card W ≤ Fintype.card (Fin n → ZMod 2) := Fintype.card_subtype_le _
    simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using (Nat.cast_le (α := ℝ)).mpr hle)
  have hpW_ge : c₁ ^ 2 ≤ pW := hsym.trans (mul_le_of_le_one_right (by positivity) havg_le1)
  have havg_ge : c₁ ^ 2 ≤ 𝔼 d : W, ‖fourierCoeff (mulDeriv d.val f) (zmodPiChar (M d.val))‖ ^ 2 :=
    hsym.trans (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) hpW_le1)
  obtain ⟨q₀, c, hq₀_deg, hq₀_pol⟩ := exists_quad_diagonal_lift_on_symKer M
  have hu2_avg := havg_ge.trans (expect_gowersNorm_two_pow_four_ge_symKer f M q₀ c hq₀_pol)
  let g : (Fin n → ZMod 2) → W → ℂ :=
    fun t u => f (t + u.val) * zmod2SignC (q₀ u.val) * quarterPhase (dotProduct c u.val)
  obtain ⟨t₀, _, ht₀_max⟩ := Finset.exists_max_image (univ : Finset (Fin n → ZMod 2))
    (fun t => gowersNorm 2 (g t) ^ 4) univ_nonempty
  have ht₀_ge : c₁ ^ 2 ≤ gowersNorm 2 (g t₀) ^ 4 :=
    hu2_avg.trans ((Finset.expect_le_expect fun t ht => ht₀_max t ht).trans_eq
      (Finset.expect_const Finset.univ_nonempty _))
  obtain ⟨χ, hχ⟩ := exists_addChar_gowersNorm_two_pow_four_le (g t₀)
  have hL2 : 𝔼 u : W, ‖g t₀ u‖ ^ 2 ≤ 1 := by
    calc _ ≤ 𝔼 _u : W, (1 : ℝ) := Finset.expect_le_expect fun u _ => by
          have hg1 : ‖g t₀ u‖ ≤ 1 := by
            simp only [g, norm_mul, norm_zmod2SignC, norm_quarterPhase, mul_one]
            exact hf _
          nlinarith [norm_nonneg (g t₀ u)]
      _ = 1 := by simp
  have hfc_ge : c₁ ≤ ‖fourierCoeff (g t₀) χ‖ := by
    have hsq : c₁ ^ 2 ≤ ‖fourierCoeff (g t₀) χ‖ ^ 2 :=
      ht₀_ge.trans (hχ.trans (mul_le_of_le_one_right (sq_nonneg _) hL2))
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_of_addChar_zmod2 W χ
  let S0 : ℂ := 𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₀ u.val + ℓ u.val)
  let S1 : ℂ := 𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₀ u.val + ℓ u.val + dotProduct c u.val)
  have hsplit :
      fourierCoeff (g t₀) χ = ((1 + Complex.I) / 2) * S0 + ((1 - Complex.I) / 2) * S1 := by
    rw [fourierCoeff_apply]
    simp only [S0, S1, Finset.mul_expect, ← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun u _ => ?_
    simp only [g, hℓ u, zmod2SignC_conj, quarterPhase_eq_classical, zmod2SignC_add]
    ring
  have hcoeff_le1 : ‖(1 + Complex.I) / 2‖ ≤ 1 ∧ ‖(1 - Complex.I) / 2‖ ≤ 1 := by
    constructor <;> (
      rw [norm_div, Complex.norm_ofNat, div_le_one (by positivity)]
      have hsq : ‖(1 + Complex.I : ℂ)‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        norm_num
      have hsq' : ‖(1 - Complex.I : ℂ)‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply]
        norm_num
      nlinarith [norm_nonneg (1 + Complex.I), norm_nonneg (1 - Complex.I)])
  have hsum_norm : c₁ ≤ ‖S0‖ + ‖S1‖ := by
    calc c₁ ≤ ‖fourierCoeff (g t₀) χ‖ := hfc_ge
      _ ≤ ‖((1 + Complex.I) / 2) * S0‖ + ‖((1 - Complex.I) / 2) * S1‖ := by
          rw [hsplit]
          exact norm_add_le _ _
      _ = ‖(1 + Complex.I) / 2‖ * ‖S0‖ + ‖(1 - Complex.I) / 2‖ * ‖S1‖ := by rw [norm_mul, norm_mul]
      _ ≤ 1 * ‖S0‖ + 1 * ‖S1‖ := add_le_add
          (mul_le_mul_of_nonneg_right hcoeff_le1.left (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hcoeff_le1.right (norm_nonneg _))
      _ = ‖S0‖ + ‖S1‖ := by ring
  have hdeg0 : boolAlgDeg (fun x => q₀ x + ℓ x) ≤ 2 :=
    (boolAlgDeg_add_le _ _).trans
      (max_le hq₀_deg ((boolAlgDeg_linearMap_le_one ℓ).trans (by decide)))
  have hdeg1 : boolAlgDeg (fun x => q₀ x + ℓ x + dotProduct c x) ≤ 2 :=
    (boolAlgDeg_add_le _ _).trans (max_le hdeg0 (by
      have hdot : (fun x => dotProduct c x) = fun x => dotProduct x c :=
        funext fun x => dotProduct_comm c x
      change boolAlgDeg (fun x => dotProduct c x) ≤ 2
      rw [hdot]
      exact (boolAlgDeg_dotProduct_le_one c).trans (by decide)))
  have hex_q1 : ∃ q₁ : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q₁ ≤ 2 ∧
      c₁ / 2 ≤ ‖𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val)‖ := by
    by_cases h0 : c₁ / 2 ≤ ‖S0‖
    · exact ⟨fun x => q₀ x + ℓ x, hdeg0, h0⟩
    · exact ⟨fun x => q₀ x + ℓ x + dotProduct c x, hdeg1, by linarith⟩
  obtain ⟨q₁, hq₁_deg, hq₁_corr⟩ := hex_q1
  obtain ⟨q, hq_deg, hq_corr⟩ := extend_quad_corr_from_coset W f t₀ hq₁_deg hq₁_corr
  refine ⟨q, hq_deg, ?_⟩
  have hbound : u3InverseBound ε ≤ pW * (c₁ / 2) := by
    unfold u3InverseBound
    dsimp only [c₁]
    nlinarith [hpW_ge, hc₁_pos]
  exact hbound.trans hq_corr

/-- **Unconditional `U³` Inverse Theorem on any affine subspace `t + V ⊆ 𝔽₂ⁿ` (exponential Ruzsa
bound)**: if `f : 𝔽₂ⁿ → ℂ` is `1`-bounded on `t + V` and the restricted function `v ↦ f (t + v)`
on `V` satisfies `‖f|_{t+V}‖_{U³(V)} ≥ ε` (`0 < ε`), then there exists a global quadratic
polynomial `q : 𝔽₂ⁿ → 𝔽₂` (`boolAlgDeg q ≤ 2`) with
`u3InverseBound ε ≤ ‖𝔼_{v ∈ V} f(t + v) (-1)^{q(t + v)}‖`. -/
theorem u3_inverse_affineSubspace {n : ℕ} (V : Submodule (ZMod 2) (Fin n → ZMod 2)) [Fintype V]
    (t : Fin n → ZMod 2) {f : (Fin n → ZMod 2) → ℂ} (hf : ∀ v : V, ‖f (t + v.val)‖ ≤ 1)
    {ε : ℝ} (hε0 : 0 < ε)
    (hu3 : ε ≤ gowersNorm 3 (fun v : V => f (t + v.val))) :
    ∃ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 ∧
      u3InverseBound ε ≤ ‖𝔼 v : V, f (t + v.val) * zmod2SignC (q (t + v.val))‖ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k := Module.finrank (ZMod 2) V
  let b : Basis (Fin k) (ZMod 2) V := Module.finBasis (ZMod 2) V
  let e : (Fin k → ZMod 2) ≃ₗ[ZMod 2] V := b.equivFun.symm
  let f' : (Fin k → ZMod 2) → ℂ := fun y => f (t + (e y).val)
  have hf' : ∀ y, ‖f' y‖ ≤ 1 := fun y => hf (e y)
  have hu3_eq : gowersNorm 3 f' = gowersNorm 3 (fun v : V => f (t + v.val)) := by
    rw [gowersNorm_eq, gowersNorm_eq]
    congr 1
    congr 1
    rw [gowersNormPow_eq, gowersNormPow_eq]
    have hcard : Fintype.card (Fin k → ZMod 2) = Fintype.card V := Fintype.card_congr e.toEquiv
    rw [hcard]
    congr 1
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 3)) e.toEquiv) _ _ fun h => ?_
    refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
    have hiter : ∀ (m : ℕ) (hs : Fin m → (Fin k → ZMod 2)) (y : Fin k → ZMod 2),
        iterMulDeriv hs f' y =
          iterMulDeriv (fun i => e (hs i)) (fun v : V => f (t + v.val)) (e y) := by
      intro m
      induction m with
      | zero =>
        intro _ y
        simp [iterMulDeriv_zero, f']
      | succ m ih =>
        intro hs y
        rw [iterMulDeriv_succ, iterMulDeriv_succ, mulDeriv_apply, mulDeriv_apply, ← map_add]
        exact congrArg₂ (· * conj ·) (ih (fun i => hs i.succ) (y + hs 0))
          (ih (fun i => hs i.succ) y)
    exact hiter 3 h x
  obtain ⟨q', hq'_deg, hq'_corr⟩ := u3_inverse_f2 hf' hε0 (hu3_eq.symm ▸ hu3)
  obtain ⟨Vc, hVc⟩ := Submodule.exists_isCompl V
  let pV : (Fin n → ZMod 2) →ₗ[ZMod 2] V := Submodule.projectionOnto V Vc hVc
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) := e.symm.toLinearMap.comp pV
  let q : (Fin n → ZMod 2) → ZMod 2 := fun x => q' (L x + L t)
  refine ⟨q, (boolAlgDeg_affine_le q' L (L t)).trans hq'_deg, ?_⟩
  refine hq'_corr.trans_eq ?_
  congr 1
  refine Fintype.expect_equiv e.toEquiv _ _ fun y => ?_
  have hLy : L (t + (e y).val) + L t = y := by
    have h1 : L (t + (e y).val) + L t = L (e y).val := by
      rw [map_add]
      ext i
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (L t i)
    rw [h1]
    dsimp only [L, pV]
    rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_left hVc (e y)]
    exact e.symm_apply_apply y
  change f (t + (e y).val) * zmod2SignC (q' y) =
    f (t + (e y).val) * zmod2SignC (q' (L (t + (e y).val) + L t))
  rw [hLy]

end Cslib.BooleanAnalysis.QuadraticBogolyubov
