/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Foundations.Probability.Gaussian.Poisson
import CslibFrontier.Foundations.Probability.Gaussian.Transference
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# General-index Banaszczyk transference theorems

This module formalizes Banaszczyk's general-index transference theorem ([Banaszczyk1993],
Theorem 2.1, pp. 631–632) and its complementary elementary lower bound for every full-rank discrete
lattice `L` in a finite-dimensional real inner product space `E` of dimension `n = finrank ℝ E` and
every index `1 ≤ k ≤ n`:
* `Cslib.ForMathlib.ZLattice.one_le_successiveMinimum_mul_dual`:
  `1 ≤ λ_k(L) · λ_{n + 1 - k}(L*)`
* `Cslib.ForMathlib.ZLattice.successiveMinimum_mul_dual_le`:
  `λ_k(L) · λ_{n + 1 - k}(L*) ≤ n`

For `k = 1` and `k = n` (which covers all indices when `n ≤ 2`), the upper bound reduces via double
duality `(L*)* = L` (`ZLattice.dualSubmodule_dualSubmodule`) to the `i = 1` transference theorem
`Cslib.ForMathlib.ZLattice.minimum_mul_successiveMinimum_dual_le`. For `n ≥ 3`, the proof follows
[Banaszczyk1993], pp. 631–632: assuming `λ_k(L) · λ_{n + 1 - k}(L*) > n`, choose `s > 0` so that
`R₁ = (3 / 4) s √n < λ_k(L)` and `R₂ = (4 / 3) (1 / s) √n < λ_{n + 1 - k}(L*)`, pick a vector
`u` of norm `1 / (√3 s)` orthogonal to the subspaces `M` and `N` spanned by vectors of norm at most
`R₁` in `L` and `R₂` in `L*`, and compare the resulting Poisson-dual cosine lower bound (via
[Banaszczyk1993], Lemma 1.5(i) and Corollary 1.2) against the upper bound on `ρ_{1/s}(L* - u)`
(via `ZLattice.tsum_gaussianWeight_norm_sub_gt_sqrt_lt` and `exp (-π / 3)`).

## Main results

* `Cslib.ForMathlib.ZLattice.one_le_successiveMinimum_mul_dual`: general-index transference lower
  bound `1 ≤ λ_k(L) · λ_{n + 1 - k}(L*)` for `1 ≤ k ≤ n`.
* `Cslib.ForMathlib.ZLattice.successiveMinimum_mul_dual_le`: Banaszczyk's general-index
  transference upper bound `λ_k(L) · λ_{n + 1 - k}(L*) ≤ n` for `1 ≤ k ≤ n`
  ([Banaszczyk1993], Theorem 2.1, pp. 631–632).

## References

* [W. Banaszczyk, *New Bounds in Some Transference Theorems in the Geometry of
  Numbers*][Banaszczyk1993], *Mathematische Annalen* 296(4), 625–635, 1993 (Theorem 2.1,
  pp. 631–632; Lemma 1.5, p. 630; Corollary 1.2, p. 627).
-/

public section

noncomputable section

open Module MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

/-- Complementary elementary transference lower bound (matching
`Cslib.ForMathlib.ZLattice.one_le_minimum_mul_successiveMinimum_dual` at `k = 1`): for every
full-rank discrete lattice `L` in a finite-dimensional real inner product space `E` of dimension
`n = finrank ℝ E` and every `1 ≤ k ≤ n`, `1 ≤ λ_k(L) * λ_{n + 1 - k}(L*)`. -/
theorem one_le_successiveMinimum_mul_dual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ finrank ℝ E) :
    1 ≤ successiveMinimum L k *
      successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
        (finrank ℝ E + 1 - k) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  obtain ⟨v, hv_li, hvL, hv_norm⟩ := exists_linearIndependent_norm_le_successiveMinimum L hk
  obtain ⟨w, hw_li, hwD, hw_norm⟩ := exists_linearIndependent_norm_le_successiveMinimum D
    (show finrank ℝ E + 1 - k ≤ finrank ℝ E by omega)
  obtain ⟨i, j, hij⟩ : ∃ i j, ⟪w j, v i⟫ ≠ 0 := by
    by_contra! horth
    let V := Submodule.span ℝ (Set.range v)
    let W := Submodule.span ℝ (Set.range w)
    have hVW : V ≤ Wᗮ := Submodule.span_le.2 <| Set.range_subset_iff.2 fun i ↦
      (Submodule.mem_orthogonal W _).2 fun u hu ↦ by
        have hW : W ≤ (ℝ ∙ v i)ᗮ := Submodule.span_le.2 <| Set.range_subset_iff.2 fun j ↦
          Submodule.mem_orthogonal_singleton_iff_inner_left.2 (horth i j)
        exact Submodule.mem_orthogonal_singleton_iff_inner_left.1 (hW hu)
    have hfinV : finrank ℝ V = k := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    have hfinW : finrank ℝ W = finrank ℝ E + 1 - k := by
      rw [finrank_span_eq_card hw_li, Fintype.card_fin]
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    have hle := Submodule.finrank_mono hVW
    omega
  obtain ⟨m, hm⟩ := Submodule.mem_one.1 (hwD j (v i) (hvL i))
  have hm_eq : (m : ℝ) = ⟪w j, v i⟫ := by
    simpa only [innerₗ_apply_apply, algebraMap_int_eq, eq_intCast] using hm
  have hm0 : m ≠ 0 := fun h0 ↦ hij (by rw [← hm_eq, h0, Int.cast_zero])
  have h1m : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  calc
    (1 : ℝ) ≤ |⟪w j, v i⟫| := hm_eq ▸ h1m
    _ ≤ ‖w j‖ * ‖v i‖ := abs_real_inner_le_norm (w j) (v i)
    _ = ‖v i‖ * ‖w j‖ := mul_comm _ _
    _ ≤ successiveMinimum L k * successiveMinimum D (finrank ℝ E + 1 - k) :=
      mul_le_mul (hv_norm i) (hw_norm j) (norm_nonneg _) (successiveMinimum_nonneg L k)

/-- Lattice vectors of norm at most `R < λ_j(M)` span a real subspace of dimension strictly less
than `j`. -/
private theorem finrank_span_short_lt_of_lt_successiveMinimum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Submodule ℤ E) {j : ℕ} {R : ℝ} (hR0 : 0 ≤ R) (hR : R < successiveMinimum M j) :
    finrank ℝ (Submodule.span ℝ {v : E | v ∈ M ∧ ‖v‖ ≤ R}) < j := by
  by_contra! hle
  obtain ⟨B, hBA, hspB, hliB⟩ := exists_linearIndependent ℝ {v : E | v ∈ M ∧ ‖v‖ ≤ R}
  have := hliB.finite
  have : Fintype B := Fintype.ofFinite B
  have hjB : j ≤ Fintype.card B := by
    rwa [← finrank_span_eq_card hliB, Subtype.range_coe, hspB]
  let f : Fin j ↪ B := (Fin.castLEEmb hjB).trans (Fintype.equivFin B).symm.toEmbedding
  have hmin := successiveMinimum_le_of_linearIndependent (hliB.comp f f.injective)
    (fun i ↦ (hBA (f i).property).1) hR0 (fun i ↦ (hBA (f i).property).2)
  exact hR.not_ge hmin

/-- If `dim W₁ + dim W₂ < dim E`, then `W₁ᗮ ⊓ W₂ᗮ` contains a vector of any prescribed nonnegative
norm `r`. -/
private theorem exists_mem_orthogonal_inter_norm_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W₁ W₂ : Submodule ℝ E) (hdim : finrank ℝ W₁ + finrank ℝ W₂ < finrank ℝ E)
    {r : ℝ} (hr : 0 ≤ r) :
    ∃ u : E, u ∈ W₁ᗮ ∧ u ∈ W₂ᗮ ∧ ‖u‖ = r := by
  have ho₁ := Submodule.finrank_add_finrank_orthogonal W₁
  have ho₂ := Submodule.finrank_add_finrank_orthogonal W₂
  have hinter := Submodule.finrank_sup_add_finrank_inf_eq W₁ᗮ W₂ᗮ
  have hsup : finrank ℝ ↥(W₁ᗮ ⊔ W₂ᗮ) ≤ finrank ℝ E := Submodule.finrank_le _
  have hpos : 0 < finrank ℝ ↥(W₁ᗮ ⊓ W₂ᗮ) := by omega
  have hne : W₁ᗮ ⊓ W₂ᗮ ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  obtain ⟨u₀, hu₀, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨(r / ‖u₀‖) • u₀, W₁ᗮ.smul_mem _ hu₀.1, W₂ᗮ.smul_mem _ hu₀.2, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr (norm_nonneg u₀)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu₀0)]

private theorem one_div_sqrt_two_pi_lt_three_fourths :
    1 / Real.sqrt (2 * Real.pi) < (3 / 4 : ℝ) := by
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : (1 : ℝ) ^ 2 < ((3 / 4 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Real.pi_gt_three]
  nlinarith [Real.sqrt_nonneg (2 * Real.pi)]

private theorem banaszczyk_three_fourths_const_lt :
    (3 / 4 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * (3 / 4 : ℝ) ^ 2) <
      (3 / 5 : ℝ) := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hnum : ((25 / 8 : ℝ) * 3.15) ^ 2 < (2.7 : ℝ) ^ 5 := by norm_num
  real_log [hpi_gt, hpi_lt, he_gt, hnum]

private theorem banaszczyk_three_dim_sum_lt_one :
    2 * (3 / 5 : ℝ) ^ 3 + (1 / 4 : ℝ) ^ 3 + Real.exp (-Real.pi / 3) < 1 := by
  have hexp_lt : Real.exp (-Real.pi / 3) < 2 / 5 := by
    have hlt1 : Real.exp (-Real.pi / 3) < Real.exp (-1) :=
      Real.exp_lt_exp.mpr (by linarith [Real.pi_gt_three])
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hinv : (Real.exp 1)⁻¹ < (2.7 : ℝ)⁻¹ := inv_strictAnti₀ (by norm_num) he
    rw [Real.exp_neg] at hlt1
    linarith [hlt1, hinv, show (2.7 : ℝ)⁻¹ < 2 / 5 by norm_num]
  linarith

/-- Lower bound on `gaussianMass (L*) (1 / s) u` via Poisson summation and Banaszczyk's centered
tail bound ([Banaszczyk1993], Lemma 1.5(i) and Corollary 1.2), when `u` is orthogonal to all short
vectors of `L` up to radius `(3 / 4) s √n`. -/
private theorem gaussianMass_dual_gt_of_mem_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) {W₁ : Submodule ℝ E}
    (hW₁ : ∀ v ∈ L, ‖v‖ ≤ (3 / 4 : ℝ) * s * Real.sqrt (finrank ℝ E) → v ∈ W₁)
    {u : E} (hu : u ∈ W₁ᗮ) :
    (1 - 2 * ((3 / 4 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (3 / 4 : ℝ) ^ 2)) ^ finrank ℝ E) *
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 <
      gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) u := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have hs' : 0 < 1 / s := one_div_pos.mpr hs
  have hD_dual : LinearMap.BilinForm.dualSubmodule (innerₗ E) D = L := dualSubmodule_dualSubmodule L
  let S : Set L := {v : L | (3 / 4 : ℝ) * s * Real.sqrt (finrank ℝ E) < ‖(v : E) - 0‖}
  have hsumL : Summable (fun v : L ↦ gaussianWeight s (v : E)) := by
    simpa only [sub_zero] using summable_gaussianWeight L s hs 0
  let f : L → ℝ := fun v ↦ gaussianWeight s (v : E) * Real.cos (2 * Real.pi * ⟪u, (v : E)⟫)
  have hsumf : Summable f := Summable.of_norm_bounded hsumL fun v ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianWeight_pos _ _).le]
    exact mul_le_of_le_one_right (gaussianWeight_pos _ _).le (Real.abs_cos_le_one _)
  have hcompl : (∑' v : ↥(Sᶜ), f v) = ∑' v : ↥(Sᶜ), gaussianWeight s (v : E) := by
    refine tsum_congr fun ⟨v, hv⟩ ↦ ?_
    have hle : ‖(v : E)‖ ≤ (3 / 4 : ℝ) * s * Real.sqrt (finrank ℝ E) := by
      simpa only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, sub_zero, not_lt] using hv
    have huv : ⟪u, (v : E)⟫ = 0 :=
      real_inner_comm (v : E) u ▸ (Submodule.mem_orthogonal W₁ u).1 hu (v : E)
        (hW₁ (v : E) v.property hle)
    simp [f, huv]
  have htail_ge : -(∑' v : S, gaussianWeight s (v : E)) ≤ ∑' v : S, f v := by
    rw [← tsum_neg]
    exact Summable.tsum_le_tsum (fun v ↦ by
      have hc := Real.neg_one_le_cos (2 * Real.pi * ⟪u, (v.val : E)⟫)
      nlinarith [gaussianWeight_pos s (v.val : E)])
      (hsumL.subtype _).neg (hsumf.subtype _)
  have hsplit_w : (∑' v : S, gaussianWeight s (v : E)) +
      (∑' v : ↥(Sᶜ), gaussianWeight s (v : E)) = gaussianMass L s 0 := by
    simpa only [gaussianMass, sub_zero] using hsumL.tsum_subtype_add_tsum_subtype_compl S
  have hsplit_f : (∑' v : S, f v) + (∑' v : ↥(Sᶜ), f v) = ∑' v : L, f v :=
    hsumf.tsum_subtype_add_tsum_subtype_compl S
  have hcos_gt :
      (1 - 2 * ((3 / 4 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (3 / 4 : ℝ) ^ 2)) ^ finrank ℝ E) * gaussianMass L s 0 <
        ∑' v : L, f v := by
    have htail := tsum_gaussianWeight_norm_sub_gt_lt L s hs 0 (3 / 4 : ℝ)
      one_div_sqrt_two_pi_lt_three_fourths
    simp only [sub_zero] at htail
    change (1 - 2 * _) * gaussianMass L s 0 < ∑' v : L, f v
    linarith
  have hpois_u := gaussianMass_eq_tsum_dual_cos D (1 / s) hs' u
  have hpois_0 := gaussianMass_zero_poisson_eq D (1 / s) hs'
  let eDL : LinearMap.BilinForm.dualSubmodule (innerₗ E) D ≃ L :=
    (LinearEquiv.ofEq _ _ hD_dual).toEquiv
  have htsum_eq : (∑' w : LinearMap.BilinForm.dualSubmodule (innerₗ E) D,
      gaussianWeight (1 / (1 / s)) (w : E) * Real.cos (2 * Real.pi * ⟪u, (w : E)⟫)) =
      ∑' v : L, f v := by
    simp only [one_div_one_div]
    exact eDL.tsum_eq f
  have hfac : 0 < (1 / s) ^ finrank ℝ E / covolume D volume :=
    div_pos (pow_pos hs' _) (covolume_pos D volume)
  rw [hpois_u, hpois_0, htsum_eq, hD_dual, one_div_one_div]
  nlinarith

/-- Upper bound on `gaussianMass (L*) (1 / s) u` for `3 ≤ finrank ℝ E`, splitting along the
subspace `W₂` containing all vectors of `L*` of norm at most `(4 / 3) (1 / s) √n` when
`u ∈ W₂ᗮ` has norm `1 / (√3 s)`. -/
private theorem gaussianMass_dual_lt_of_mem_orthogonal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn3 : 3 ≤ finrank ℝ E) {s : ℝ} (hs : 0 < s) {W₂ : Submodule ℝ E}
    (hW₂ : ∀ w ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
      ‖w‖ ≤ (4 / 3 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) → w ∈ W₂)
    {u : E} (hu : u ∈ W₂ᗮ) (hu_norm : ‖u‖ = 1 / (Real.sqrt 3 * s)) :
    gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) u <
      ((1 / 4 : ℝ) ^ 3 + Real.exp (-Real.pi / 3)) *
        gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / s) 0 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have hs' : 0 < 1 / s := one_div_pos.mpr hs
  let T : Set D := {w : D | (4 / 3 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) < ‖(w : E)‖}
  have hsum_u := summable_gaussianWeight D (1 / s) hs' u
  have hsum_0 : Summable (fun w : D ↦ gaussianWeight (1 / s) (w : E)) := by
    simpa only [sub_zero] using summable_gaussianWeight D (1 / s) hs' 0
  have hsplit := hsum_u.tsum_subtype_add_tsum_subtype_compl T
  have hu_le : ‖u‖ ≤ (1 / 3 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) := by
    have hsq3 : (3 : ℝ) ≤ Real.sqrt 3 * Real.sqrt (finrank ℝ E) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by exact_mod_cast (by nlinarith : 3 ^ 2 ≤ 3 * finrank ℝ E))
    rw [hu_norm, div_le_iff₀ (by positivity : 0 < Real.sqrt 3 * s)]
    nlinarith [show (1 / 3 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) * (Real.sqrt 3 * s) =
      Real.sqrt 3 * Real.sqrt (finrank ℝ E) / 3 by field_simp [hs.ne']]
  let U : Set D := {w : D | (1 / s) * Real.sqrt (finrank ℝ E) < ‖(w : E) - u‖}
  have hTU : T ⊆ U := fun w hw ↦ show (1 / s) * Real.sqrt (finrank ℝ E) < ‖(w : E) - u‖ by
    linarith [norm_sub_norm_le (w : E) u,
      show (4 / 3 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) < ‖(w : E)‖ from hw]
  have htail_T : (∑' w : T, gaussianWeight (1 / s) ((w : E) - u)) <
      (1 / 4 : ℝ) ^ 3 * gaussianMass D (1 / s) 0 := by
    have hleU : (∑' w : T, gaussianWeight (1 / s) ((w : E) - u)) ≤
        ∑' w : U, gaussianWeight (1 / s) ((w : E) - u) :=
      (hsum_u.subtype (· ∈ T)).tsum_le_tsum_of_inj (Set.inclusion hTU) (Set.inclusion_injective hTU)
        (fun _ _ ↦ (gaussianWeight_pos _ _).le) (fun _ ↦ le_rfl) (hsum_u.subtype (· ∈ U))
    exact hleU.trans_lt ((tsum_gaussianWeight_norm_sub_gt_sqrt_lt D (1 / s) hs' u).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn3)
        (gaussianMass_pos D (1 / s) hs' 0).le))
  have hbody_Tc : (∑' w : ↥(Tᶜ), gaussianWeight (1 / s) ((w : E) - u)) ≤
      Real.exp (-Real.pi / 3) * gaussianMass D (1 / s) 0 := by
    have hpt (w : ↥(Tᶜ)) :
        gaussianWeight (1 / s) ((w : E) - u) =
          Real.exp (-Real.pi / 3) * gaussianWeight (1 / s) (w : E) := by
      have hle : ‖(w.val : E)‖ ≤ (4 / 3 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) := by
        simpa only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] using w.property
      have hwu : ⟪(w.val : E), u⟫ = 0 :=
        real_inner_comm u (w.val : E) ▸ (Submodule.mem_orthogonal W₂ u).1 hu (w.val : E)
          (hW₂ (w.val : E) w.val.property hle)
      have hnorm_sq : ‖(w.val : E) - u‖ ^ 2 = ‖(w.val : E)‖ ^ 2 + ‖u‖ ^ 2 := by
        rw [norm_sub_sq_real, hwu]
        ring
      have hexp : -Real.pi * (‖(w.val : E)‖ ^ 2 + ‖u‖ ^ 2) / (1 / s) ^ 2 =
          -Real.pi / 3 + -Real.pi * ‖(w.val : E)‖ ^ 2 / (1 / s) ^ 2 := by
        rw [hu_norm, div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        field_simp [hs.ne']
        ring
      simp only [gaussianWeight, hnorm_sq, hexp, Real.exp_add]
    rw [tsum_congr hpt, tsum_mul_left]
    gcongr
    simpa only [gaussianMass, sub_zero] using
      Summable.tsum_subtype_le _ (Tᶜ) (fun _ ↦ (gaussianWeight_pos _ _).le) hsum_0
  change (∑' w : D, gaussianWeight (1 / s) ((w : E) - u)) < _
  rw [← hsplit]
  linarith

private theorem successiveMinimum_mul_dual_le_of_three_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn3 : 3 ≤ finrank ℝ E) {k : ℕ} (hk : k ≤ finrank ℝ E) :
    successiveMinimum L k *
      successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
        (finrank ℝ E + 1 - k) ≤ (finrank ℝ E : ℝ) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  by_contra hlt
  push Not at hlt
  have hnpos : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have hLpos : 0 < successiveMinimum L k :=
    lt_of_le_of_ne (successiveMinimum_nonneg L k) fun h0 ↦ by
      rw [← h0, zero_mul] at hlt
      linarith
  have hDpos : 0 < successiveMinimum D (finrank ℝ E + 1 - k) :=
    lt_of_le_of_ne (successiveMinimum_nonneg D _) fun h0 ↦ by
      rw [← h0, mul_zero] at hlt
      linarith
  have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E) := Real.sqrt_pos.mpr hnpos
  have hgap : (4 / 3 : ℝ) * Real.sqrt (finrank ℝ E) /
      successiveMinimum D (finrank ℝ E + 1 - k) <
      successiveMinimum L k / ((3 / 4 : ℝ) * Real.sqrt (finrank ℝ E)) := by
    rw [div_lt_div_iff₀ hDpos (by positivity)]
    have hsq : ((4 / 3 : ℝ) * Real.sqrt (finrank ℝ E)) * ((3 / 4 : ℝ) * Real.sqrt (finrank ℝ E)) =
        finrank ℝ E := by
      rw [show ((4 / 3 : ℝ) * Real.sqrt (finrank ℝ E)) * ((3 / 4 : ℝ) * Real.sqrt (finrank ℝ E)) =
        (Real.sqrt (finrank ℝ E) * Real.sqrt (finrank ℝ E)) by ring, Real.mul_self_sqrt hnpos.le]
    nlinarith
  obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hgap
  have hs : 0 < s := (div_pos (by positivity) hDpos).trans hs_gt
  have hR₁ : (3 / 4 : ℝ) * s * Real.sqrt (finrank ℝ E) < successiveMinimum L k := by
    have := (lt_div_iff₀ (by positivity : 0 < (3 / 4 : ℝ) * Real.sqrt (finrank ℝ E))).mp hs_lt
    linarith
  have hR₂ : (4 / 3 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) <
      successiveMinimum D (finrank ℝ E + 1 - k) := by
    rw [mul_one_div, mul_comm _ (Real.sqrt _), ← mul_div_assoc, div_lt_iff₀ hs]
    linarith [(div_lt_iff₀ hDpos).mp hs_gt]
  let W₁ := Submodule.span ℝ {v : E | v ∈ L ∧ ‖v‖ ≤ (3 / 4 : ℝ) * s * Real.sqrt (finrank ℝ E)}
  let W₂ := Submodule.span ℝ
    {w : E | w ∈ D ∧ ‖w‖ ≤ (4 / 3 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E)}
  have hdim₁ : finrank ℝ W₁ < k :=
    finrank_span_short_lt_of_lt_successiveMinimum L (by positivity) hR₁
  have hdim₂ : finrank ℝ W₂ < finrank ℝ E + 1 - k :=
    finrank_span_short_lt_of_lt_successiveMinimum D (by positivity) hR₂
  obtain ⟨u, hu₁, hu₂, hu_norm⟩ := exists_mem_orthogonal_inter_norm_eq W₁ W₂ (by omega)
    (by positivity : 0 ≤ 1 / (Real.sqrt 3 * s))
  have hlow := gaussianMass_dual_gt_of_mem_orthogonal L hs
    (fun v hv hvn ↦ Submodule.subset_span (show v ∈ {v : E | v ∈ L ∧ ‖v‖ ≤ _} from ⟨hv, hvn⟩))
    hu₁
  have hupp := gaussianMass_dual_lt_of_mem_orthogonal L hn3 hs
    (fun w hw hwn ↦ Submodule.subset_span (show w ∈ {w : E | w ∈ D ∧ ‖w‖ ≤ _} from ⟨hw, hwn⟩))
    hu₂ hu_norm
  have hpow_le :
      ((3 / 4 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
          Real.exp (-Real.pi * (3 / 4 : ℝ) ^ 2)) ^ finrank ℝ E ≤ (3 / 5 : ℝ) ^ 3 :=
    (pow_le_pow_left₀ (by positivity) banaszczyk_three_fourths_const_lt.le _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn3)
  have hm_pos := gaussianMass_pos D (1 / s) (one_div_pos.mpr hs) 0
  have hcmp := lt_of_mul_lt_mul_right (hlow.trans hupp) hm_pos.le
  linarith [banaszczyk_three_dim_sum_lt_one]

/-- **Banaszczyk's general-index transference theorem** ([Banaszczyk1993], Theorem 2.1,
pp. 631–632): for every full-rank discrete lattice `L` in a finite-dimensional real inner product
space `E` of dimension `n = finrank ℝ E` and every index `1 ≤ k ≤ n`,
`λ_k(L) * λ_{n + 1 - k}(L*) ≤ n`. -/
theorem successiveMinimum_mul_dual_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ finrank ℝ E) :
    successiveMinimum L k *
      successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
        (finrank ℝ E + 1 - k) ≤ (finrank ℝ E : ℝ) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  rcases eq_or_lt_of_le hk1 with rfl | hk_gt1
  · rw [Nat.add_sub_cancel, successiveMinimum_one L (ne_bot L)]
    exact minimum_mul_successiveMinimum_dual_le L
  · rcases eq_or_lt_of_le hk with rfl | hk_ltn
    · rw [Nat.add_sub_cancel_left, successiveMinimum_one D (ne_bot D), mul_comm]
      simpa only [D, dualSubmodule_dualSubmodule L] using minimum_mul_successiveMinimum_dual_le D
    · exact successiveMinimum_mul_dual_le_of_three_le L (by omega) hk

section Witnesses

private example :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℤ (Set.range e.toBasis)
    let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 3))) L
    successiveMinimum L 2 ≤ 1 ∧
    (1 ≤ successiveMinimum L 2 * successiveMinimum D 2 ∧
      successiveMinimum L 2 * successiveMinimum D 2 ≤ 3) ∧
    (¬ 1 ≤ successiveMinimum L 0 * successiveMinimum D 4 ∧
      ¬ 1 ≤ successiveMinimum L 4 * successiveMinimum D 0) := by
  intro e L D
  have : DiscreteTopology L := inferInstance
  have : IsZLattice ℝ L := inferInstance
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have hL_le : successiveMinimum L 2 ≤ 1 := by
    refine successiveMinimum_le_of_linearIndependent (L := L)
      (e.toBasis.linearIndependent.comp (Fin.castLEEmb (by decide : 2 ≤ 3))
        (Fin.castLEEmb _).injective)
      (fun i ↦ Submodule.subset_span (Set.mem_range_self (Fin.castLEEmb _ i))) zero_le_one
      (fun i ↦ by simp [e, EuclideanSpace.basisFun_apply])
  have h1 := one_le_successiveMinimum_mul_dual L (k := 2) (by decide) (by simp)
  have h2 := successiveMinimum_mul_dual_le L (k := 2) (by decide) (by simp)
  simp only [finrank_euclideanSpace_fin] at h1 h2
  refine ⟨hL_le, ⟨h1, h2⟩, ?_, ?_⟩ <;> simp [successiveMinimum_zero]

end Witnesses

end Cslib.ForMathlib.ZLattice
