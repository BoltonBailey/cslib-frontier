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
import CslibFrontier.Foundations.Data.Finset.Expect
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

/-! ### Shared Local Helpers -/

/-- Cardinality of `Fin n → ZMod 2` equals `2 ^ n`. -/
private theorem card_zmod2_fun (n : ℕ) : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
  simp [ZMod.card]

/-- Self-cancellation `x + x = 0` in any `ZMod 2`-module. -/
private theorem add_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) :
    x + x = 0 := by
  simpa [show (1 : ZMod 2) + 1 = 0 by decide] using (add_smul (1 : ZMod 2) 1 x).symm

/-- Negation is the identity in any `ZMod 2`-module. -/
private theorem neg_eq_self_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] (x : E) :
    -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_zmod2 x)

/-- Complex conjugation commutes with uniform finite expectations. -/
private theorem conj_expect {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    conj (𝔼 i : ι, g i) = 𝔼 i : ι, conj (g i) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

/-- Pointwise `1`-boundedness implies `L²`-average at most `1`. -/
private theorem expect_norm_sq_le_one {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ 1) : 𝔼 x : ι, ‖g x‖ ^ 2 ≤ 1 :=
  (Finset.expect_le_expect fun x _ => by nlinarith [hg x, norm_nonneg (g x)]).trans_eq
    (Fintype.expect_const 1)

/-- Averaging: if `c ≤ 𝔼 i, g i` on a nonempty finite type, some point achieves `c ≤ g i`. -/
private theorem exists_ge_of_le_expect {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℝ} {c : ℝ}
    (h : c ≤ 𝔼 i : ι, g i) : ∃ i : ι, c ≤ g i := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image univ g univ_nonempty
  exact ⟨i₀, h.trans ((Finset.expect_le_expect fun i hi => hi₀ i hi).trans_eq
    (Fintype.expect_const _))⟩

/-- Adding a linear dot-product term `c ⬝ᵥ x` preserves `boolAlgDeg ≤ 2`. -/
private theorem boolAlgDeg_add_dotProduct_le_two {n : ℕ} {q : (Fin n → ZMod 2) → ZMod 2}
    (hq : boolAlgDeg q ≤ 2) (c : Fin n → ZMod 2) :
    boolAlgDeg (fun x => q x + dotProduct c x) ≤ 2 :=
  (boolAlgDeg_add_le _ _).trans (max_le hq
    ((by simpa only [dotProduct_comm] using boolAlgDeg_dotProduct_le_one c :
      boolAlgDeg (fun x => dotProduct c x) ≤ 1).trans (by decide)))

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
      simpa only [show (2 : ℕ) ^ 3 = 8 by decide, ← gowersNorm_pow_two_pow 3] using
        pow_le_pow_left₀ hε.le hu3 8
    have hre : gowersNormPow 3 f =
        ((𝔼 h : Fin n → ZMod 2, gowersNorm 2 (mulDeriv h f) ^ 4 : ℝ) : ℂ) := by
      rw [gowersNormPow_succ_eq_avg_mulDeriv 2 f, ← Fintype.expect_eq_sum_div_card,
        Complex.ofReal_expect]
      refine Finset.expect_congr rfl fun h _ => ?_
      rw [gowersNormPow_eq_ofReal_norm (by decide : 1 ≤ 2), ← gowersNorm_pow_two_pow 2]
      norm_num
    rwa [hre, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h1
  have hφ_ex (h : Fin n → ZMod 2) :
      ∃ α : Fin n → ZMod 2,
        gowersNorm 2 (mulDeriv h f) ^ 4 ≤ ‖fourierCoeff (mulDeriv h f) (zmodPiChar α)‖ ^ 2 := by
    obtain ⟨χ, hχ⟩ := exists_addChar_gowersNorm_two_pow_four_le (mulDeriv h f)
    refine ⟨zmodPiChar.symm χ, ?_⟩
    rw [AddEquiv.apply_symm_apply]
    exact hχ.trans (mul_le_of_le_one_right (sq_nonneg _)
      (expect_norm_sq_le_one (norm_mulDeriv_le_one hf h)))
  choose φ hφ using hφ_ex
  let P : (Fin n → ZMod 2) → Prop :=
    fun h => ε ^ 8 / 2 ≤ ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2
  let H := univ.filter P
  refine ⟨H, φ, ?_, fun h hh => (mem_filter.mp hh).right⟩
  have hpt (h : Fin n → ZMod 2) :
      ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 ≤
        (if P h then (1 : ℝ) else 0) + ε ^ 8 / 2 := by
    split_ifs with hp
    · have h1 := norm_fourierCoeff_le (norm_mulDeriv_le_one hf h) (zmodPiChar (φ h))
      nlinarith [norm_nonneg (fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))), pow_nonneg hε.le 8]
    · rw [zero_add]
      exact le_of_not_ge hp
  have havg : ε ^ 8 ≤ (H.card : ℝ) / (2 : ℝ) ^ n + ε ^ 8 / 2 :=
    (hpow8.trans (Finset.expect_le_expect fun h _ => (hφ h).trans (hpt h))).trans_eq
      (by simp [Finset.expect_add_distrib, Fintype.expect_eq_sum_div_card, H])
  exact (le_div_iff₀ (by positivity)).mp (by linarith)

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
  rw [fourierCoeff_zmod2_eq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, conj_expect,
    Finset.expect_mul]
  simp_rw [Finset.mul_expect]
  trans 𝔼 x : Fin n → ZMod 2, 𝔼 u : Fin n → ZMod 2,
      (f (x + h) * conj (f (x + h + u))) * conj (f x * conj (f (x + u))) *
        zmod2SignC (dotProduct α u)
  · refine Finset.expect_congr rfl fun x _ =>
      (Fintype.expect_equiv (Equiv.addLeft x) _ _ fun u => ?_).symm
    simp only [Equiv.coe_addLeft, mulDeriv_apply, map_mul, Complex.conj_conj, zmod2SignC_conj,
      dotProduct_add, add_right_comm x u h]
    have hz : zmod2SignC (dotProduct α x) * zmod2SignC (dotProduct α x + dotProduct α u) =
        zmod2SignC (dotProduct α u) := by
      rw [← zmod2SignC_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    linear_combination (f (x + h) * conj (f x) * conj (f (x + h + u)) * f (x + u)) * hz.symm
  · rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun u _ => ?_
    rw [← Finset.expect_mul]
    congr 1
    simpa [zmodPiChar_zmod2_apply] using
      expect_translate_mul_conj_zmodPiChar (fun x => f x * conj (f (x + u))) h 0

/-- Weighted fourth-moment Cauchy–Schwarz inequality: if `0 ≤ w p ≤ M` and `∑ p, w p ≤ 1`, then
`(∑ p, w p * ‖S p‖)⁴ ≤ M * ∑ p, ‖S p‖⁴`. -/
private theorem sum_weighted_norm_pow_four_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (S : ι → ℂ) {M : ℝ}
    (hw0 : ∀ p, 0 ≤ w p) (hwM : ∀ p, w p ≤ M) (hwSum : ∑ p : ι, w p ≤ 1) :
    (∑ p : ι, w p * ‖S p‖) ^ 4 ≤ M * ∑ p : ι, ‖S p‖ ^ 4 := by
  have hcs (g : ι → ℝ) : (∑ p : ι, w p * g p) ^ 2 ≤ ∑ p : ι, w p * g p ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun p => √(w p)) (fun p => √(w p) * g p)
    simp only [← mul_assoc, mul_pow, Real.mul_self_sqrt (hw0 _), Real.sq_sqrt (hw0 _)] at h
    exact h.trans ((mul_le_mul_of_nonneg_right hwSum
      (Finset.sum_nonneg fun p _ => mul_nonneg (hw0 p) (sq_nonneg _))).trans_eq (one_mul _))
  calc (∑ p : ι, w p * ‖S p‖) ^ 4
      = ((∑ p : ι, w p * ‖S p‖) ^ 2) ^ 2 := by ring
    _ ≤ (∑ p : ι, w p * ‖S p‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hcs _) 2
    _ ≤ ∑ p : ι, w p * (‖S p‖ ^ 2) ^ 2 := hcs _
    _ ≤ ∑ p : ι, M * ‖S p‖ ^ 4 := Finset.sum_le_sum fun p _ => by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_right (hwM p) (by positivity)
    _ = M * ∑ p : ι, ‖S p‖ ^ 4 := (Finset.mul_sum ..).symm

/-- Bijection identifying the additive energy of `graph(φ|_H)` with additive quadruples in `H⁴`
that simultaneously preserve `φ`. -/
private theorem card_graph_addEnergy_eq {n : ℕ} (H : Finset (Fin n → ZMod 2))
    (φ : (Fin n → ZMod 2) → (Fin n → ZMod 2)) :
    (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun ((a, b), (c, d)) =>
        a + b = c + d ∧ φ a + φ b = φ c + φ d).card =
      Finset.addEnergy (H.image fun h => (h, φ h)) (H.image fun h => (h, φ h)) := by
  classical
  rw [Finset.addEnergy_eq_card_filter]
  refine Finset.card_bij (fun ((a, b), (c, d)) _ => (((a, φ a), (b, φ b)), ((c, φ c), (d, φ d))))
    ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
    simp only [mem_filter, mem_product] at ht ⊢
    exact ⟨⟨⟨mem_image_of_mem _ ht.1.1.1, mem_image_of_mem _ ht.1.1.2⟩,
      ⟨mem_image_of_mem _ ht.1.2.1, mem_image_of_mem _ ht.1.2.2⟩⟩, Prod.ext ht.2.1 ht.2.2⟩
  · intro _ _ _ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.1.1 h.1.2.1) (Prod.ext h.2.1.1 h.2.2.1)
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq
    simp only [mem_filter, mem_product, mem_image] at hq
    obtain ⟨⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, ⟨⟨c, hc, rfl⟩, ⟨d, hd, rfl⟩⟩⟩, heq⟩ := hq
    exact ⟨((a, b), (c, d)), by simpa [ha, hb, hc, hd] using Prod.ext_iff.mp heq, rfl⟩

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
  have hnorm4 (p) : ((‖S p‖ ^ 4 : ℝ) : ℂ) = S p ^ 4 := by
    have h2 : ((‖S p‖ ^ 2 : ℝ) : ℂ) = S p ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, show conj (S p) = S p by simp [S], sq]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.ofReal_pow, h2, pow_mul]
  have hexpand (p : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
      S p ^ 4 = ∑ t ∈ (H ×ˢ H) ×ˢ (H ×ˢ H),
        zmod2SignC (dotProduct (φ t.fst.fst + φ t.fst.snd + φ t.snd.fst + φ t.snd.snd) p.fst) *
          zmod2SignC (dotProduct (t.fst.fst + t.fst.snd + t.snd.fst + t.snd.snd) p.snd) := by
    have h2 : S p ^ 2 = ∑ q ∈ H ×ˢ H,
        zmod2SignC (dotProduct (φ q.fst + φ q.snd) p.fst) *
          zmod2SignC (dotProduct (q.fst + q.snd) p.snd) := by
      rw [sq, Finset.sum_mul_sum, Finset.sum_product]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
      simp only [← zmod2SignC_add, add_dotProduct, dotProduct_comm p.snd, add_add_add_comm]
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq, h2, Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp only [← zmod2SignC_add, add_dotProduct]
    exact congrArg zmod2SignC (by ring)
  rw [Finset.sum_congr rfl fun p _ => (hnorm4 p).trans (hexpand p), Finset.sum_comm]
  have horth (v : Fin n → ZMod 2) :
      (∑ u : Fin n → ZMod 2, zmod2SignC (dotProduct v u)) = if v = 0 then (2 : ℂ) ^ n else 0 := by
    simpa [card_zmod2_fun] using sum_zmodPiChar v
  trans ∑ t ∈ (H ×ˢ H) ×ˢ (H ×ˢ H),
      if (match t with | ((a, b), (c, d)) => a + b = c + d ∧ φ a + φ b = φ c + φ d)
        then (2 : ℂ) ^ (2 * n) else 0
  · refine Finset.sum_congr rfl fun ((a, b), (c, d)) _ => ?_
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, horth, horth]
    simp only [add_assoc (φ a + φ b), add_assoc (a + b), add_eq_zero_iff_eq_neg, neg_eq_self_zmod2]
    by_cases ha : φ a + φ b = φ c + φ d <;> by_cases hb : a + b = c + d <;>
      simp [ha, hb, ← pow_add, two_mul]
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_natCast, mul_comm,
      ← card_graph_addEnergy_eq H φ]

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
      Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [w, S, g, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Finset.mul_sum, card_zmod2_fun, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_inv_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [zmod2SignC_add]
    ring
  have hw0 (p) : 0 ≤ w p := by positivity
  have hg1 (u x) : ‖g u x‖ ≤ 1 := by
    simpa [g] using (mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (hf (x + u))
  have hw_le (p) : w p ≤ ((2 : ℝ) ^ n)⁻¹ :=
    mul_le_of_le_one_right (by positivity)
      (by nlinarith [norm_fourierCoeff_le (hg1 p.fst) (zmodPiChar p.snd),
        norm_nonneg (fourierCoeff (g p.fst) (zmodPiChar p.snd))])
  have hw_sum : ∑ p : (Fin n → ZMod 2) × (Fin n → ZMod 2), w p ≤ 1 := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_le_sum (g := fun _ => ((2 : ℝ) ^ n)⁻¹) fun u _ => ?_).trans_eq (by simp)
    simp only [w, ← Finset.mul_sum, sum_norm_sq_fourierCoeff_zmodPiChar]
    exact mul_le_of_le_one_right (by positivity) (expect_norm_sq_le_one (hg1 u))
  have h1 : ∑ h ∈ H, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 ≤
      ∑ p, w p * ‖S p‖ := by
    rw [← Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Complex.norm_real, hid]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 p)]
  have hcs := (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) h1 4).trans
    (sum_weighted_norm_pow_four_le w S hw0 hw_le hw_sum)
  rw [sum_phase_sum_pow_four_eq_addEnergy H φ, ← mul_assoc, two_mul, pow_add,
    inv_mul_cancel_left₀ (by positivity)] at hcs
  exact hcs

/-! ### Step 3: BSG, Ruzsa Torsion Freiman, and Linear Derivative Approximation -/

/-- Explicit linear-approximation density constant extracted by BSG + Ruzsa torsion Freiman from
a `U³` norm lower bound `ε`. -/
private noncomputable def u3LinearApproxConst (ε : ℝ) : ℝ :=
  let ξ := ε ^ 40 / 32
  let K := 16384 * ξ⁻¹ ^ 4
  (ε ^ 16 / 16) * ξ / (K * (2 : ℝ) ^ Nat.floor (K ^ 4))

/-- Positivity of `u3LinearApproxConst ε` for `ε > 0`. -/
private theorem u3LinearApproxConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < u3LinearApproxConst ε := by
  dsimp only [u3LinearApproxConst]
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
  obtain ⟨s, hs⟩ := (LinearMap.rangeRestrict π₁).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict π₁))
  obtain ⟨U₁c, hU₁c⟩ := Submodule.exists_isCompl U₁
  let M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    (LinearMap.snd (ZMod 2) _ _).comp
      (U.subtype.comp (s.comp (Submodule.projectionOnto U₁ U₁c hU₁c)))
  let K₀ : Finset (Fin n → ZMod 2) := univ.filter fun y : Fin n → ZMod 2 => ((0, y) : _ × _) ∈ U
  refine ⟨M, K₀, ?_, ?_⟩
  · intro p hp
    let u := s ⟨p.fst, ⟨⟨p, hp⟩, rfl⟩⟩
    have hu_fst : u.val.fst = p.fst := by
      simpa [u, π₁] using congrArg Subtype.val (DFunLike.congr_fun hs ⟨p.fst, ⟨⟨p, hp⟩, rfl⟩⟩)
    have hsum : p + u.val = (0, p.snd + M p.fst) := Prod.ext
      (by simp only [Prod.fst_add, hu_fst, add_self_zmod2])
      (by simp [M, u, Submodule.projectionOnto_apply_left hU₁c ⟨p.fst, ⟨⟨p, hp⟩, rfl⟩⟩])
    exact mem_filter.mpr ⟨mem_univ _, hsum ▸ U.add_mem hp u.property⟩
  · have hcardK₀ : K₀.card = 2 ^ Module.finrank (ZMod 2) (LinearMap.ker π₁) :=
      (Finset.card_bij (fun y hy => ⟨⟨(0, y), (mem_filter.mp hy).right⟩, rfl⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg (fun z => z.val.val.snd) h)
        (fun z _ => ⟨z.val.val.snd, mem_filter.mpr ⟨mem_univ _,
          (Prod.ext (LinearMap.mem_ker.mp z.property).symm rfl :
            (0, z.val.val.snd) = z.val.val) ▸ z.val.property⟩,
          Subtype.ext (Subtype.ext (Prod.ext (LinearMap.mem_ker.mp z.property).symm rfl))⟩)).trans
        (card_submodule_zmod2 (V := LinearMap.ker π₁))
    have hA₀_le : A₀.card ≤ 2 ^ Module.finrank (ZMod 2) U₁ := by
      rw [← Finset.card_image_of_injOn fun p hp q hq h => hA₀_inj p hp q hq h,
        ← card_submodule_zmod2 (V := U₁), Fintype.card_subtype]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_univ _, ⟨⟨p, hA₀_sub p hp⟩, rfl⟩⟩
    refine (Nat.mul_le_mul_left _ hA₀_le).trans_eq ?_
    rw [hcardK₀, ← pow_add, add_comm, LinearMap.finrank_range_add_finrank_ker π₁,
      ← card_submodule_zmod2 (V := U), Fintype.card_subtype]

/-- Translating a finite subset of an `𝔽₂`-vector space turns its sumset into its difference set:
`(g₀ +ᵥ Γ') + (g₀ +ᵥ Γ') = Γ' - Γ'`. -/
private theorem vadd_add_vadd_eq_sub_zmod2 {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [DecidableEq E] (g₀ : E) (Γ' : Finset E) :
    (g₀ +ᵥ Γ') + (g₀ +ᵥ Γ') = Γ' - Γ' := by
  ext p
  simp only [Finset.mem_add, Finset.mem_sub, mem_vadd_finset, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, by
      rw [sub_eq_add_neg, neg_eq_self_zmod2, add_add_add_comm, add_self_zmod2, zero_add]⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨g₀ + x, ⟨x, hx, rfl⟩, g₀ + y, ⟨y, hy, rfl⟩, by
      rw [sub_eq_add_neg, neg_eq_self_zmod2, add_add_add_comm, add_self_zmod2, zero_add]⟩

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
    mem_vadd_finset.mpr ⟨g₀, hg₀, add_self_zmod2 g₀⟩
  have hA₀_card : A₀.card = Γ'.card := Finset.card_image_of_injective Γ' (add_right_injective g₀)
  have hA₀_dbl : ((A₀ + A₀).card : ℝ) ≤ K * (A₀.card : ℝ) := by
    rwa [vadd_add_vadd_eq_sub_zmod2, hA₀_card]
  let U := Submodule.span (ZMod 2) (A₀ : Set ((Fin n → ZMod 2) × (Fin n → ZMod 2)))
  have hA₀_inj : ∀ p ∈ A₀, ∀ q ∈ A₀, p.fst = q.fst → p = q := by
    rintro _ hp _ hq hfst
    rcases mem_vadd_finset.mp hp with ⟨x, hx, rfl⟩
    rcases mem_vadd_finset.mp hq with ⟨y, hy, rfl⟩
    rw [hΓ'_inj x hx y hy (add_left_cancel hfst)]
  obtain ⟨M, K₀, hK₀_mem, hK₀_card⟩ :=
    exists_linear_section_and_kernel_bound U A₀ (fun _ hp => Submodule.subset_span hp) hA₀_inj
  have hK₀_le : (K₀.card : ℝ) ≤ K * (2 : ℝ) ^ Nat.floor (K ^ 4) :=
    le_of_mul_le_mul_right ((show (K₀.card : ℝ) * (A₀.card : ℝ) ≤
        ((univ.filter fun p => p ∈ U).card : ℝ) by exact_mod_cast hK₀_card).trans
      (card_submodule_span_le_of_doubling A₀ h0A₀ hA₀_dbl))
      (Nat.cast_pos.mpr (hA₀_card ▸ Finset.Nonempty.card_pos ⟨g₀, hg₀⟩))
  let fiber : (Fin n → ZMod 2) → Finset ((Fin n → ZMod 2) × (Fin n → ZMod 2)) :=
    fun v => Γ'.filter fun p => p.snd = M p.fst + (M g₀.fst + g₀.snd + v)
  have hcover (p : (Fin n → ZMod 2) × (Fin n → ZMod 2)) (hp : p ∈ Γ') :
      ∃ v ∈ K₀, p ∈ fiber v := by
    refine ⟨(g₀ + p).snd + M (g₀ + p).fst,
      hK₀_mem _ (Submodule.subset_span (mem_vadd_finset.mpr ⟨p, hp, rfl⟩)),
      mem_filter.mpr ⟨hp, ?_⟩⟩
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    have h0 : M p.fst + (M g₀.fst + g₀.snd + (g₀.snd + p.snd + (M g₀.fst + M p.fst))) =
        (M p.fst + M p.fst) + (M g₀.fst + M g₀.fst) + (g₀.snd + g₀.snd) + p.snd := by abel
    simp only [h0, add_self_zmod2, zero_add]
  have hK₀_ne : K₀.Nonempty := by
    obtain ⟨v, hv, _⟩ := hcover g₀ hg₀
    exact ⟨v, hv⟩
  obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_max_image K₀ (fun v => (fiber v).card) hK₀_ne
  refine ⟨M, M g₀.fst + g₀.snd + v₀, ?_⟩
  have hcard : Γ'.card ≤ K₀.card * (fiber v₀).card := by
    have hsub : Γ' ⊆ K₀.biUnion fiber := fun p hp => by
      obtain ⟨v, hv, hpf⟩ := hcover p hp
      exact mem_biUnion.mpr ⟨v, hv, hpf⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
      ((Finset.sum_le_card_nsmul K₀ _ _ fun v hv => hv₀_max v hv).trans_eq (by simp))
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (show (Γ'.card : ℝ) ≤ (K₀.card : ℝ) * ((fiber v₀).card : ℝ) by exact_mod_cast hcard).trans
    (mul_le_mul_of_nonneg_right hK₀_le (Nat.cast_nonneg _))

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
  have hE : ξ * (Γ.card : ℝ) ^ 3 ≤ (Finset.addEnergy Γ Γ : ℝ) := by
    have hsum_lo : (ε ^ 8 / 2) * (H.card : ℝ) ≤
        ∑ h ∈ H, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (φ h))‖ ^ 2 := by
      simpa [nsmul_eq_mul, mul_comm] using Finset.card_nsmul_le_sum H _ _ hH_fourier
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)
    rw [hΓ_card]
    calc (2 : ℝ) ^ n * (ξ * (H.card : ℝ) ^ 3)
        = (ε ^ 32 / 16) * ((ε ^ 8 / 2) * (2 : ℝ) ^ n) * (H.card : ℝ) ^ 3 := by
            dsimp only [ξ]
            ring
      _ ≤ (ε ^ 32 / 16) * (H.card : ℝ) * (H.card : ℝ) ^ 3 := by gcongr
      _ = ((ε ^ 8 / 2) * (H.card : ℝ)) ^ 4 := by ring
      _ ≤ (2 : ℝ) ^ n * (Finset.addEnergy Γ Γ : ℝ) :=
            (pow_le_pow_left₀ (by positivity) hsum_lo 4).trans
              (sum_deriv_fourier_pow_four_le_addEnergy hf H φ)
  obtain ⟨Γ', hΓ'_sub, hΓ'_size, hΓ'_dbl⟩ := Cslib.balog_szemeredi_gowers_explicit Γ hξ_pos hE
  have hΓ'_lo : (1 / 4) * ξ * ((ε ^ 8 / 2) * (2 : ℝ) ^ n) ≤ (Γ'.card : ℝ) :=
    (mul_le_mul_of_nonneg_left (hΓ_card ▸ hH_card) (by positivity)).trans hΓ'_size
  have hΓ'_ne : Γ'.Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos (α := ℝ).mp (lt_of_lt_of_le (by positivity) hΓ'_lo))
  have hΓ'_inj : ∀ p ∈ Γ', ∀ q ∈ Γ', p.fst = q.fst → p = q := fun p hp q hq hfst => by
    obtain ⟨x, _, rfl⟩ := mem_image.mp (hΓ'_sub hp)
    obtain ⟨y, _, rfl⟩ := mem_image.mp (hΓ'_sub hq)
    exact congrArg (fun z => (z, φ z)) hfst
  obtain ⟨M, b, hfib_ge⟩ := exists_affine_graph_fiber Γ' hΓ'_ne hΓ'_inj (by positivity) hΓ'_dbl
  refine ⟨M, b, ?_⟩
  let fib := Γ'.filter fun p => p.snd = M p.fst + b
  let S : Finset (Fin n → ZMod 2) := fib.image Prod.fst
  have hS_card : S.card = fib.card := Finset.card_image_of_injOn fun p hp q hq hfst =>
    hΓ'_inj p (mem_filter.mp hp).left q (mem_filter.mp hq).left hfst
  have hS_good : ∀ h ∈ S,
      ε ^ 8 / 2 ≤ ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 := by
    intro h hh
    obtain ⟨_, hp, rfl⟩ := mem_image.mp hh
    obtain ⟨hpΓ', hpeq⟩ := mem_filter.mp hp
    obtain ⟨h', hh'H, rfl⟩ := mem_image.mp (hΓ'_sub hpΓ')
    exact (hpeq : φ h' = M h' + b) ▸ hH_fourier h' hh'H
  rw [Fintype.expect_eq_sum_div_card, card_zmod2_fun, Nat.cast_pow, Nat.cast_ofNat,
    le_div_iff₀ (by positivity)]
  calc u3LinearApproxConst ε * (2 : ℝ) ^ n
      = ((1 / 4) * ξ * ((ε ^ 8 / 2) * (2 : ℝ) ^ n)) / (K * (2 : ℝ) ^ Nat.floor (K ^ 4)) *
          (ε ^ 8 / 2) := by
          dsimp only [u3LinearApproxConst, ξ, K]
          ring
    _ ≤ (S.card : ℝ) * (ε ^ 8 / 2) := by
        rw [hS_card]
        gcongr
        exact (div_le_div_of_nonneg_right hΓ'_lo (by positivity)).trans hfib_ge
    _ ≤ ∑ h ∈ S, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 := by
        simpa [nsmul_eq_mul] using Finset.card_nsmul_le_sum S _ _ hS_good
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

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
  refine ⟨fun h0 u => ?_, fun hsym => funext fun i => ?_⟩
  · have h := congrArg (fun v => dotProduct v u) h0
    rw [add_dotProduct, dotProduct_comm (dualLinearMap M d) u, dotProduct_dualLinearMap,
      zero_dotProduct] at h
    exact CharTwo.add_eq_zero.mp h
  · simp only [Pi.add_apply, Pi.zero_apply]
    have h1 := hsym (Pi.single i 1)
    rw [← dotProduct_dualLinearMap (L := M) (Pi.single i 1) d, dotProduct_comm (M d)] at h1
    simpa [dotProduct, Pi.single_apply] using CharTwo.add_eq_zero.mpr h1

/-- Pointwise squared-norm expansion used inside the symmetry argument. -/
private theorem symmetry_argument_pointwise_sq {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (b x z : Fin n → ZMod 2) :
    ((‖𝔼 h : Fin n → ZMod 2, f (x + h) * f (z + h) *
        zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h)‖ ^ 2 : ℝ) : ℂ) =
      𝔼 h₁ : Fin n → ZMod 2, 𝔼 d : Fin n → ZMod 2,
        f (x + h₁) * f (z + h₁) * conj (f (x + h₁ + d)) * conj (f (z + h₁ + d)) *
          zmod2SignC (dotProduct ((M + dualLinearMap M) d) h₁ +
            dotProduct (M d) (x + z) + (dotProduct (M d) d + dotProduct b d)) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, conj_expect, Finset.expect_mul]
  simp_rw [Finset.mul_expect]
  refine Finset.expect_congr rfl fun h₁ _ =>
    (Fintype.expect_equiv (Equiv.addLeft h₁) _ _ fun d => ?_).symm
  simp only [Equiv.coe_addLeft, map_mul, zmod2SignC_conj]
  rw [← add_assoc x, ← add_assoc z]
  have hphase :
      (dotProduct (M h₁) (x + z + h₁) + dotProduct b h₁) +
        (dotProduct (M (h₁ + d)) (x + z + (h₁ + d)) + dotProduct b (h₁ + d)) =
      dotProduct ((M + dualLinearMap M) d) h₁ +
        dotProduct (M d) (x + z) + (dotProduct (M d) d + dotProduct b d) := by
    simp only [map_add, LinearMap.add_apply, add_dotProduct, dotProduct_add]
    rw [dotProduct_comm (dualLinearMap M d) h₁, dotProduct_dualLinearMap]
    linear_combination (dotProduct (M h₁) x + dotProduct (M h₁) z + dotProduct (M h₁) h₁ +
      dotProduct b h₁) * (by decide : (2 : ZMod 2) = 0)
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
  have hcomm : (𝔼 x, 𝔼 z, 𝔼 h₁, 𝔼 d, F x z h₁ d) = 𝔼 d, 𝔼 h₁, 𝔼 x, 𝔼 z, F x z h₁ d := by
    trans 𝔼 x, 𝔼 h₁, 𝔼 d, 𝔼 z, F x z h₁ d
    · refine Finset.expect_congr rfl fun _ _ => ?_
      rw [Finset.expect_comm]
      exact Finset.expect_congr rfl fun _ _ => by rw [Finset.expect_comm]
    · rw [Finset.expect_comm]
      exact (Finset.expect_congr rfl fun _ _ => by rw [Finset.expect_comm]).trans
        (by rw [Finset.expect_comm])
  rw [hcomm]
  refine Finset.expect_congr rfl fun d _ => ?_
  have hinner (h₁ : Fin n → ZMod 2) :
      (𝔼 x, 𝔼 z, F x z h₁ d) =
        zmod2SignC (dotProduct ((M + dualLinearMap M) d) h₁) *
          (zmod2SignC (dotProduct (M d) d + dotProduct b d) *
            conj (fourierCoeff (mulDeriv d f) (zmodPiChar (M d))) ^ 2) := by
    rw [fourierCoeff_zmod2_eq, conj_expect, sq, Finset.expect_mul, Finset.mul_expect,
      Finset.mul_expect]
    refine Fintype.expect_equiv (Equiv.addRight h₁) _ _ fun x => ?_
    rw [Finset.mul_expect, Finset.mul_expect, Finset.mul_expect]
    refine Fintype.expect_equiv (Equiv.addRight h₁) _ _ fun z => ?_
    dsimp only [F, Equiv.coe_addRight]
    rw [show x + z = x + h₁ + (z + h₁) by rw [add_add_add_comm, add_self_zmod2, add_zero]]
    simp only [map_mul, mulDeriv_apply, Complex.conj_conj, zmod2SignC_conj, dotProduct_add,
      zmod2SignC_add]
    ring
  simp_rw [hinner, ← Finset.expect_mul, ← mul_assoc]
  congr 2
  simpa only [zmodPiChar_zmod2_apply, AddEquiv.map_eq_zero_iff, symKer, LinearMap.mem_ker] using
    AddChar.expect_eq_ite (zmodPiChar ((M + dualLinearMap M) d))

/-- Algebraic rewriting of `𝔼_h ‖f̂_{Δ_h}(M h + b)‖²` separating the `(x, z)`-dependent factor
from the inner `h`-expectation. -/
private theorem expect_fourierCoeff_mulDeriv_rewrite {n : ℕ} (f : (Fin n → ZMod 2) → ℂ)
    (M : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2) :
    ((𝔼 h : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 : ℝ) : ℂ) =
      𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2,
        (conj (f x) * conj (f z) * zmod2SignC (dotProduct b (x + z))) *
          (𝔼 h : Fin n → ZMod 2, f (x + h) * f (z + h) *
            zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h)) := by
  rw [Complex.ofReal_expect]
  have hterm (h : Fin n → ZMod 2) :
      ((‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 : ℝ) : ℂ) =
      𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2,
        (conj (f x) * conj (f z) * zmod2SignC (dotProduct b (x + z))) *
          (f (x + h) * f (z + h) *
            zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h)) := by
    rw [fourierCoeff_zmod2_eq, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, conj_expect,
      Finset.expect_mul]
    simp_rw [Finset.mul_expect]
    refine Finset.expect_congr rfl fun x _ =>
      (Fintype.expect_equiv (Equiv.addRight h) _ _ fun z => ?_).symm
    simp only [Equiv.coe_addRight, mulDeriv_apply, map_mul, Complex.conj_conj, zmod2SignC_conj,
      add_assoc z h h, add_self_zmod2, add_zero]
    have hph : dotProduct (M h + b) x + dotProduct (M h + b) (z + h) =
        dotProduct b (x + z) + (dotProduct (M h) (x + z + h) + dotProduct b h) := by
      simp only [add_dotProduct, dotProduct_add]
      ring
    have hz : zmod2SignC (dotProduct (M h + b) x) * zmod2SignC (dotProduct (M h + b) (z + h)) =
        zmod2SignC (dotProduct b (x + z)) *
          zmod2SignC (dotProduct (M h) (x + z + h) + dotProduct b h) := by
      rw [← zmod2SignC_add, hph, zmod2SignC_add]
    linear_combination (conj (f x) * conj (f z) * f (x + h) * f (z + h)) * hz.symm
  simp_rw [hterm]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun z _ => (Finset.mul_expect ..).symm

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
    rw [Fintype.expect_prod_type]
    have hnorm : ‖((𝔼 h : Fin n → ZMod 2,
        ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 : ℝ) : ℂ)‖ =
        𝔼 h : Fin n → ZMod 2, ‖fourierCoeff (mulDeriv h f) (zmodPiChar (M h + b))‖ ^ 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Finset.expect_nonneg fun _ _ => sq_nonneg _)]
    refine (hnorm.symm ▸ hcorr).trans ?_
    rw [expect_fourierCoeff_mulDeriv_rewrite]
    refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun x _ =>
      (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun z _ => ?_))
    rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, norm_zmod2SignC, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (norm_nonneg _) (hf x)).trans (hf z))
  have hcs : c₁ ^ 2 ≤ 𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, ‖A (x, z)‖ ^ 2 := by
    rw [← Fintype.expect_prod_type (fun p => ‖A p‖ ^ 2)]
    exact (pow_le_pow_left₀ hc₁ hc₁_le_A 2).trans (Finset.sq_expect_le_expect_sq univ _)
  have hnorm_id : (𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, ‖A (x, z)‖ ^ 2) ≤
      𝔼 d : Fin n → ZMod 2, (if d ∈ symKer M then (1 : ℝ) else 0) *
        ‖fourierCoeff (mulDeriv d f) (zmodPiChar (M d))‖ ^ 2 := by
    have hnn : 0 ≤ 𝔼 x : Fin n → ZMod 2, 𝔼 z : Fin n → ZMod 2, ‖A (x, z)‖ ^ 2 :=
      Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ => sq_nonneg _
    rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, Complex.ofReal_expect]
    simp_rw [Complex.ofReal_expect]
    rw [symmetry_argument_identity]
    refine (RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun d _ => ?_)
    rw [norm_mul, norm_mul, norm_zmod2SignC, mul_one, norm_pow, RCLike.norm_conj]
    split_ifs <;> simp
  refine (hcs.trans hnorm_id).trans_eq ?_
  simp only [Fintype.expect_eq_sum_div_card, card_zmod2_fun, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_mul_div_comm, mul_comm ((2 : ℝ) ^ n),
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  congr 1
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (univ.filter fun d => d ∈ symKer M) (fun _ => by simp) _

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
  let D : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun u => dotProduct (M u.val) u.val
      map_add' := fun u v => by
        simp only [Submodule.coe_add, map_add, add_dotProduct, dotProduct_add,
          (mem_symKer_iff M u.val).mp u.property v.val]
        linear_combination CharTwo.add_self_eq_zero (dotProduct (M v.val) u.val)
      map_smul' := fun a u => by rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp }
  obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl W
  let ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2 := D.comp (Submodule.projectionOnto W Wc hWc)
  let c : Fin n → ZMod 2 := fun i => ℓ (Pi.single i 1)
  have hc_dot (x : Fin n → ZMod 2) : dotProduct c x = ℓ x := by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp [dotProduct, c, mul_comm]
  have hB' : IsAltSymBilinOn W (fun u v => dotProduct (M u) v + dotProduct c u * dotProduct c v) :=
    { add_right := fun u _ v₁ _ v₂ _ => by
        simp only [dotProduct_add]
        ring
      symm := fun u hu v _ => by
        simp only [(mem_symKer_iff M u).mp hu v, mul_comm (dotProduct c u)]
      self_zero := fun u hu => by
        have hsq : dotProduct c u * dotProduct c u = dotProduct c u := by
          rcases ZMod.eq_zero_or_one (dotProduct c u) with h | h <;> simp [h]
        rw [hsq, hc_dot u]
        simp [ℓ, Submodule.projectionOnto_apply_left hWc ⟨u, hu⟩, D, CharTwo.add_self_eq_zero] }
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
  have hnorm_deriv (t : Fin n → ZMod 2) (d : symKer M) :
      ‖𝔼 u : symKer M, mulDeriv d (g t) u‖ =
        ‖𝔼 u : symKer M,
          mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val))‖ := by
    let α : ℂ :=
      zmod2SignC (q₀ d.val + q₀ 0 + dotProduct (M d.val) t) * quarterPhase (dotProduct c d.val)
    have hpt (u : symKer M) :
        mulDeriv d (g t) u = α * (mulDeriv d.val f (t + u.val) *
          zmod2SignC (dotProduct (M d.val) (t + u.val))) := by
      simp only [mulDeriv_apply, g, map_mul, zmod2SignC_conj, Submodule.coe_add, dotProduct_add,
        ← add_assoc t]
      have hph : q₀ (u.val + d.val) + q₀ u.val + dotProduct c u.val * dotProduct c d.val =
          (q₀ d.val + q₀ 0 + dotProduct (M d.val) t) +
            (dotProduct (M d.val) t + dotProduct (M d.val) u.val) := by
        rw [quad_add_eq q₀ u.val d.val, hq₀ u.val u.property d.val d.property,
          (mem_symKer_iff M u.val).mp u.property d.val, mul_comm (dotProduct c u.val)]
        linear_combination CharTwo.add_self_eq_zero (q₀ u.val) +
          CharTwo.add_self_eq_zero (dotProduct c d.val * dotProduct c u.val) -
          CharTwo.add_self_eq_zero (dotProduct (M d.val) t)
      have hz : zmod2SignC (q₀ (u.val + d.val)) * zmod2SignC (q₀ u.val) *
          (quarterPhase (dotProduct c u.val + dotProduct c d.val) *
            conj (quarterPhase (dotProduct c u.val))) =
          α * zmod2SignC (dotProduct (M d.val) t + dotProduct (M d.val) u.val) := by
        rw [quarterPhase_mul_conj, ← zmod2SignC_add, ← mul_assoc,
          mul_right_comm _ (quarterPhase _), ← zmod2SignC_add, hph, zmod2SignC_add, mul_right_comm]
      linear_combination (f (t + u.val + d.val) * conj (f (t + u.val))) * hz
    simp_rw [hpt, ← Finset.mul_expect, norm_mul, show ‖α‖ = 1 by simp [α], one_mul]
  change _ ≤ 𝔼 t : Fin n → ZMod 2, gowersNorm 2 (g t) ^ 4
  simp_rw [fun t => gowersNorm_two_pow_four_eq_expect_mulDeriv (g t), hnorm_deriv]
  rw [Finset.expect_comm]
  refine Finset.expect_le_expect fun d _ => ?_
  have havg : fourierCoeff (mulDeriv d.val f) (zmodPiChar (M d.val)) =
      𝔼 t : Fin n → ZMod 2, 𝔼 u : symKer M,
        mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val)) := by
    rw [Finset.expect_comm, fourierCoeff_zmod2_eq]
    simp_rw [fun u : symKer M => Fintype.expect_equiv (Equiv.addRight u.val)
      (fun t => mulDeriv d.val f (t + u.val) * zmod2SignC (dotProduct (M d.val) (t + u.val)))
      (fun x => mulDeriv d.val f x * zmod2SignC (dotProduct (M d.val) x)) fun _ => rfl]
    exact (Finset.expect_const Finset.univ_nonempty _).symm
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (havg ▸ RCLike.norm_expect_le (K := ℝ)) 2).trans (Finset.sq_expect_le_expect_sq univ _)

/-- Every complex additive character on a subspace `W ≤ 𝔽₂ⁿ` lifts to a global `𝔽₂`-linear
functional `ℓ : 𝔽₂ⁿ →ₗ 𝔽₂` satisfying `χ u = (-1) ^ ℓ(u)` for all `u ∈ W`. -/
private theorem exists_linearMap_of_addChar_zmod2 {n : ℕ} (W : Submodule (ZMod 2) (Fin n → ZMod 2))
    (χ : AddChar W ℂ) :
    ∃ ℓ : (Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2,
      ∀ u : W, χ u = zmod2SignC (ℓ u.val) := by
  classical
  have hpm (u : W) : χ u = 1 ∨ χ u = -1 := mul_self_eq_one_iff.mp (by
    rw [← AddChar.map_add_eq_mul, add_self_zmod2, AddChar.map_zero_eq_one])
  let φ_fun : W → ZMod 2 := fun u => if χ u = 1 then 0 else 1
  have hφ_eq (u : W) : χ u = zmod2SignC (φ_fun u) := by
    rcases hpm u with h | h
    · simp [φ_fun, h]
    · have hne : χ u ≠ 1 := by
        rw [h]
        norm_num
      rw [show φ_fun u = 1 from ite_eq_right hne, h, zmod2SignC_one]
  let φ : W →ₗ[ZMod 2] ZMod 2 :=
    { toFun := φ_fun
      map_add' := fun u v => zmod2SignC_injective (by
        rw [zmod2SignC_add, ← hφ_eq, ← hφ_eq, ← hφ_eq, AddChar.map_add_eq_mul])
      map_smul' := fun c u => by
        rcases ZMod.eq_zero_or_one c with rfl | rfl <;> simp [φ_fun, AddChar.map_zero_eq_one] }
  obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl W
  exact ⟨φ.comp (Submodule.projectionOnto W Wc hWc), fun u => by
    simp [Submodule.projectionOnto_apply_left hWc u, φ, hφ_eq]⟩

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
  refine if_congr ⟨fun hψ => ?_, fun hyW => LinearMap.ext fun r => ?_⟩ rfl rfl
  · rw [← Cslib.BitString.orthogonal_orthogonal W, Cslib.BitString.mem_orthogonal]
    exact fun r hr => DFunLike.congr_fun hψ ⟨r, hr⟩
  · simpa only [ψ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, dotProduct_comm r.val]
      using (Cslib.BitString.mem_orthogonal.mp r.property) y hyW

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
  have hcancel (v : Fin n → ZMod 2) : t₀ + v + t₀ = v := by
    rw [add_right_comm, add_self_zmod2, zero_add]
  have havg :
      𝔼 r : Cslib.BitString.orthogonal W, zmod2SignC (dotProduct r.val t₀) *
        (𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q₂ x + dotProduct r.val x)) =
      (((Fintype.card W : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) *
        𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val) := by
    simp_rw [Finset.mul_expect]
    rw [Finset.expect_comm]
    have hpt (x : Fin n → ZMod 2) :
        (𝔼 r : Cslib.BitString.orthogonal W, zmod2SignC (dotProduct r.val t₀) *
          (f x * zmod2SignC (q₂ x + dotProduct r.val x))) =
        if x + t₀ ∈ W then f x * zmod2SignC (q₂ x) else 0 := by
      rw [Finset.expect_congr rfl fun r _ => show _ =
          (f x * zmod2SignC (q₂ x)) * zmod2SignC (dotProduct r.val (x + t₀)) by
        simp only [dotProduct_add, zmod2SignC_add]
        ring, ← Finset.mul_expect, expect_zmod2SignC_orthogonal]
      split_ifs <;> simp
    simp_rw [hpt, Fintype.expect_eq_sum_div_card]
    have hsum_eq : (∑ x : Fin n → ZMod 2, if x + t₀ ∈ W then f x * zmod2SignC (q₂ x) else 0) =
        ∑ u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun x hx => ⟨x + t₀, (mem_filter.mp hx).right⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => add_right_cancel (congrArg Subtype.val h))
        (fun u _ => ⟨t₀ + u.val, mem_filter.mpr ⟨mem_univ _, (hcancel u.val).symm ▸ u.property⟩,
          Subtype.ext (hcancel u.val)⟩)
        (fun x _ => by simp [q₂, ← add_assoc, hcancel])
    rw [hsum_eq, card_zmod2_fun]
    push_cast
    rw [← Finset.mul_sum, mul_div_assoc, div_mul_div_comm, mul_comm ((2 : ℂ) ^ n),
      mul_div_mul_left _ _ ((Nat.cast_ne_zero (R := ℂ)).mpr Fintype.card_ne_zero)]
  have hle_avg : ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * δ ≤
      𝔼 r : Cslib.BitString.orthogonal W,
        ‖𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (q₂ x + dotProduct r.val x)‖ := by
    have h1 : ((Fintype.card W : ℝ) / (2 : ℝ) ^ n) * δ ≤
        ‖(((Fintype.card W : ℝ) / (2 : ℝ) ^ n : ℝ) : ℂ) *
          𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hcorr (by positivity)
    exact (h1.trans (havg ▸ RCLike.norm_expect_le (K := ℝ))).trans_eq
      (Finset.expect_congr rfl fun r _ => by rw [norm_mul, norm_zmod2SignC, one_mul])
  obtain ⟨r₀, hr₀⟩ := exists_ge_of_le_expect hle_avg
  exact ⟨fun x => q₂ x + dotProduct r₀.val x,
    boolAlgDeg_add_dotProduct_le_two ((boolAlgDeg_translate_le q₁ t₀).trans hq₁) r₀.val, hr₀⟩

/-- Explicit `n`-independent exponential correlation lower bound `2^{-Ω(ε^{-640})}` for the
unconditional global `U³` inverse theorem over `𝔽₂ⁿ` (derived via Ruzsa's torsion Freiman
theorem rather than Tulsiani–Wolf's polynomial bound). -/
noncomputable def u3InverseBound (ε : ℝ) : ℝ :=
  (u3LinearApproxConst ε) ^ 3 / 2

/-- Positivity of `u3InverseBound ε` for `ε > 0`. -/
theorem u3InverseBound_pos {ε : ℝ} (hε : 0 < ε) : 0 < u3InverseBound ε := by
  have hc := u3LinearApproxConst_pos hε
  exact div_pos (pow_pos hc 3) two_pos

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
  have hpW_ge : c₁ ^ 2 ≤ pW := hsym.trans (mul_le_of_le_one_right (by positivity)
    (expect_norm_sq_le_one fun d => norm_fourierCoeff_le (norm_mulDeriv_le_one hf d.val) _))
  have havg_ge : c₁ ^ 2 ≤ 𝔼 d : W, ‖fourierCoeff (mulDeriv d.val f) (zmodPiChar (M d.val))‖ ^ 2 :=
    hsym.trans (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _)
      ((div_le_one (by positivity)).mpr (by
        simpa [card_zmod2_fun] using (Nat.cast_le (α := ℝ)).mpr (Fintype.card_subtype_le (· ∈ W)))))
  obtain ⟨q₀, c, hq₀_deg, hq₀_pol⟩ := exists_quad_diagonal_lift_on_symKer M
  let g : (Fin n → ZMod 2) → W → ℂ :=
    fun t u => f (t + u.val) * zmod2SignC (q₀ u.val) * quarterPhase (dotProduct c u.val)
  obtain ⟨t₀, ht₀_ge⟩ := exists_ge_of_le_expect
    (havg_ge.trans (expect_gowersNorm_two_pow_four_ge_symKer f M q₀ c hq₀_pol))
  obtain ⟨χ, hχ⟩ := exists_fourierCoeff_ge_of_gowersNorm_two_of_l2_le_one (f := g t₀)
    (expect_norm_sq_le_one fun u => by simpa [g] using hf (t₀ + u.val))
  have hfc_ge : c₁ ≤ ‖fourierCoeff (g t₀) χ‖ :=
    (le_of_pow_le_pow_left₀ two_ne_zero (sq_nonneg _) (by rwa [← pow_mul])).trans hχ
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
  have hnorm_half (s : ℂ) (hs : ‖s‖ = 1) : ‖(1 + s) / 2‖ ≤ 1 := by
    rw [norm_div, Complex.norm_ofNat, div_le_one two_pos]
    exact (norm_add_le 1 s).trans (by norm_num [hs])
  have hsum_norm : c₁ ≤ ‖S0‖ + ‖S1‖ := by
    have htri : c₁ ≤ ‖(1 + Complex.I) / 2‖ * ‖S0‖ + ‖(1 - Complex.I) / 2‖ * ‖S1‖ := by
      rw [hsplit] at hfc_ge
      simpa only [norm_mul] using hfc_ge.trans (norm_add_le _ _)
    have h2 : ‖(1 - Complex.I) / 2‖ ≤ 1 := by
      simpa only [sub_eq_add_neg] using hnorm_half (-Complex.I) (by simp)
    nlinarith [hnorm_half Complex.I Complex.norm_I, norm_nonneg S0, norm_nonneg S1]
  have hdeg0 : boolAlgDeg (fun x => q₀ x + ℓ x) ≤ 2 :=
    (boolAlgDeg_add_le _ _).trans
      (max_le hq₀_deg ((boolAlgDeg_linearMap_le_one ℓ).trans (by decide)))
  obtain ⟨q₁, hq₁_deg, hq₁_corr⟩ : ∃ q₁ : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q₁ ≤ 2 ∧
      c₁ / 2 ≤ ‖𝔼 u : W, f (t₀ + u.val) * zmod2SignC (q₁ u.val)‖ := by
    by_cases h0 : c₁ / 2 ≤ ‖S0‖
    · exact ⟨fun x => q₀ x + ℓ x, hdeg0, h0⟩
    · exact ⟨fun x => q₀ x + ℓ x + dotProduct c x,
        boolAlgDeg_add_dotProduct_le_two hdeg0 c, by linarith⟩
  obtain ⟨q, hq_deg, hq_corr⟩ := extend_quad_corr_from_coset W f t₀ hq₁_deg hq₁_corr
  exact ⟨q, hq_deg, (show u3InverseBound ε ≤ pW * (c₁ / 2) by
    dsimp only [u3InverseBound, c₁]
    nlinarith [hpW_ge, hc₁_pos]).trans hq_corr⟩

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
  let e : (Fin k → ZMod 2) ≃ₗ[ZMod 2] V := (Module.finBasis (ZMod 2) V).equivFun.symm
  let f' : (Fin k → ZMod 2) → ℂ := fun y => f (t + (e y).val)
  let rec hiter : ∀ {m : ℕ} (hs : Fin m → (Fin k → ZMod 2)) (y : Fin k → ZMod 2),
      iterMulDeriv hs f' y =
        iterMulDeriv (fun i => e (hs i)) (fun v : V => f (t + v.val)) (e y)
    | 0, _, _ => by simp [iterMulDeriv_zero, f']
    | _ + 1, hs, y => by
        rw [iterMulDeriv_succ, iterMulDeriv_succ, mulDeriv_apply, mulDeriv_apply, ← map_add]
        exact congrArg₂ (· * conj ·) (hiter (fun i => hs i.succ) (y + hs 0))
          (hiter (fun i => hs i.succ) y)
  have hu3_eq : gowersNorm 3 f' = gowersNorm 3 (fun v : V => f (t + v.val)) := by
    rw [gowersNorm_eq, gowersNorm_eq, gowersNormPow_eq, gowersNormPow_eq,
      Fintype.card_congr e.toEquiv]
    congr 3
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 3)) e.toEquiv) _ _ fun h => ?_
    exact Fintype.sum_equiv e.toEquiv _ _ (hiter h)
  obtain ⟨q', hq'_deg, hq'_corr⟩ := u3_inverse_f2 (fun y => hf (e y)) hε0 (hu3_eq.symm ▸ hu3)
  obtain ⟨Vc, hVc⟩ := Submodule.exists_isCompl V
  let L : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
    e.symm.toLinearMap.comp (Submodule.projectionOnto V Vc hVc)
  refine ⟨fun x => q' (L x + L t), (boolAlgDeg_affine_le q' L (L t)).trans hq'_deg, ?_⟩
  refine hq'_corr.trans_eq (congrArg norm (Fintype.expect_equiv e.toEquiv _ _ fun y => ?_))
  have hLy : L (t + (e y).val) + L t = y := by
    rw [map_add, add_right_comm, add_self_zmod2, zero_add]
    simpa only [L, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hVc (e y),
      LinearEquiv.coe_toLinearMap] using e.symm_apply_apply y
  dsimp only [f', LinearEquiv.coe_toEquiv]
  rw [hLy]

end Cslib.BooleanAnalysis.QuadraticBogolyubov
