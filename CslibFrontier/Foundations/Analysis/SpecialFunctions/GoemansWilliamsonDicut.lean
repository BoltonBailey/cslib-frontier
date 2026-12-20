/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The Goemans–Williamson MAX-DICUT constant

The Goemans–Williamson approximation constant for MAX-DICUT is
`β = inf_{0 ≤ θ < arccos (-1 / 3)} (2 / π) · (2π - 3θ) / (1 + 3 cos θ)`
[GoemansWilliamson1995, Section 7.3]. Goemans and Williamson show `β > 0.79607` and prove
[GoemansWilliamson1995, Lemma 7.3.2]: for all `(a, b, c)` in the spherical-triangle angle set
`S = {(a, b, c) ∈ [0, π]³ | a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2π}`,
`1 - (a + b + c) / (2π) ≥ (β / 4) · (1 + cos a + cos b + cos c)`.

Here `β` is `Cslib.ForMathlib.Real.goemansWilliamsonDicutConstant`. The bounds
`0.79607 < β < 0.79608` use the degree-ten Taylor bounds `Real.cos_bound_ten` and
`Real.sin_bound_ten` at `θ₀ = π / 2 - 0.6439956` (and at `0.8`, `1.0` for the boundary case of
Lemma 7.3.2), together with Mathlib's twenty-digit bounds on `π`. For the interior case of
Lemma 7.3.2, `cos x ≥ 0` follows directly from the midpoint identity
`g(x + δ) + g(x - δ) - 2 g(x) = (β / 2) (1 - cos δ) cos x ≥ 0`, without a Hessian calculation.

## Main definitions

* `Cslib.ForMathlib.Real.goemansWilliamsonDicutConstant`: the constant `β`.
* `Cslib.ForMathlib.Real.DicutAngleSet`: the spherical-triangle angle polytope `S ⊆ ℝ × ℝ × ℝ`.

## Main results

* `Cslib.ForMathlib.Real.goemansWilliamsonDicutConstant_nonneg`: `0 ≤ β`.
* `Cslib.ForMathlib.Real.goemansWilliamsonDicutConstant_mul_one_add_three_cos_le`:
  `β · (1 + 3 cos θ) ≤ (2 / π) · (2π - 3θ)` for `0 ≤ θ < arccos (-1 / 3)`.
* `Cslib.ForMathlib.Real.lt_goemansWilliamsonDicutConstant`: `0.79607 < β`
  [GoemansWilliamson1995, Section 7.3].
* `Cslib.ForMathlib.Real.goemansWilliamsonDicutConstant_lt`: `β < 0.79608`.
* `Cslib.ForMathlib.Real.goemansWilliamsonDicutConstant_mul_add_cos_le`:
  `(β / 4) · (1 + cos a + cos b + cos c) ≤ 1 - (a + b + c) / (2π)` on `DicutAngleSet`
  [GoemansWilliamson1995, Lemma 7.3.2].

## References

* [GoemansWilliamson1995]
-/

public section

open Set Real

namespace Cslib.ForMathlib.Real

private theorem pi_div_two_lt_arccos_neg_third : π / 2 < arccos (-1 / 3) :=
  pi_div_two_lt_arccos.2 (by norm_num)

private theorem arccos_neg_third_lt_two_pi_div_three : arccos (-1 / 3) < 2 * π / 3 := by
  rw [← arccos_cos (by positivity : (0 : ℝ) ≤ 2 * π / 3) (by linarith [pi_pos]),
    show (2 * π / 3 : ℝ) = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  exact arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

private theorem one_add_three_cos_pos {θ : ℝ} (h0 : 0 ≤ θ) (hθ : θ < arccos (-1 / 3)) :
    0 < 1 + 3 * cos θ := by
  have hlt := cos_lt_cos_of_nonneg_of_le_pi h0 (arccos_le_pi _) hθ
  rw [cos_arccos (by norm_num) (by norm_num)] at hlt
  linarith

/-- **The Goemans–Williamson MAX-DICUT constant**
`β = inf_{0 ≤ θ < arccos (-1 / 3)} (2 / π) · (2π - 3θ) / (1 + 3 cos θ)`
[GoemansWilliamson1995, Section 7.3]. The minimum is attained near `θ ≈ 0.92680`, where
`β ≈ 0.79607015`. -/
noncomputable def goemansWilliamsonDicutConstant : ℝ :=
  ⨅ θ : Ico (0 : ℝ) (arccos (-1 / 3)), 2 / π * (2 * π - 3 * θ) / (1 + 3 * cos θ)

private theorem dicut_term_nonneg (θ : Ico (0 : ℝ) (arccos (-1 / 3))) :
    0 ≤ 2 / π * (2 * π - 3 * (θ : ℝ)) / (1 + 3 * cos θ) :=
  div_nonneg (mul_nonneg (by positivity)
    (by linarith [θ.property.2.trans arccos_neg_third_lt_two_pi_div_three]))
    (one_add_three_cos_pos θ.property.1 θ.property.2).le

private theorem dicut_bddBelow :
    BddBelow (range fun θ : Ico (0 : ℝ) (arccos (-1 / 3)) =>
      2 / π * (2 * π - 3 * (θ : ℝ)) / (1 + 3 * cos θ)) :=
  ⟨0, fun _ ⟨θ, h⟩ => h ▸ dicut_term_nonneg θ⟩

/-- The Goemans–Williamson MAX-DICUT constant is nonnegative. -/
theorem goemansWilliamsonDicutConstant_nonneg : 0 ≤ goemansWilliamsonDicutConstant :=
  Real.iInf_nonneg dicut_term_nonneg

/-- Defining inequality of `goemansWilliamsonDicutConstant`:
`β · (1 + 3 cos θ) ≤ (2 / π) · (2π - 3θ)` for `0 ≤ θ < arccos (-1 / 3)`. -/
theorem goemansWilliamsonDicutConstant_mul_one_add_three_cos_le {θ : ℝ} (h0 : 0 ≤ θ)
    (hθ : θ < arccos (-1 / 3)) :
    goemansWilliamsonDicutConstant * (1 + 3 * cos θ) ≤ 2 / π * (2 * π - 3 * θ) := by
  rw [← le_div_iff₀ (one_add_three_cos_pos h0 hθ)]
  exact ciInf_le dicut_bddBelow (⟨θ, h0, hθ⟩ : Ico (0 : ℝ) (arccos (-1 / 3)))

/-! ### Numerical bounds `0.79607 < β < 0.79608` -/

/-- Taylor interval for `cos x` on `[0, 1]` from `Real.cos_bound_ten`. -/
private theorem cos_interval_ten {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let p := 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320
    let e := x ^ 10 * (11 / 36288000)
    p - e ≤ cos x ∧ cos x ≤ p + e := by
  have h := abs_sub_le_iff.mp (cos_bound_ten (x := x) (by rwa [abs_of_nonneg hx0]))
  rw [abs_of_nonneg hx0] at h
  exact ⟨sub_le_comm.mp h.2, sub_le_iff_le_add'.mp h.1⟩

/-- Taylor interval for `sin x` on `[0, 1]` from `Real.sin_bound_ten`. -/
private theorem sin_interval_ten {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let p := x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880
    let e := x ^ 10 * (11 / 36288000)
    p - e ≤ sin x ∧ sin x ≤ p + e := by
  have h := abs_sub_le_iff.mp (sin_bound_ten (x := x) (by rwa [abs_of_nonneg hx0]))
  rw [abs_of_nonneg hx0] at h
  exact ⟨sub_le_comm.mp h.2, sub_le_iff_le_add'.mp h.1⟩

private noncomputable def dicutD0 : ℝ := 1609989 / 2500000

private theorem sin_dicutD0_bounds :
    (6003955160 : ℝ) / 10000000000 ≤ sin dicutD0 ∧
      sin dicutD0 ≤ 6003955240 / 10000000000 := by
  have h := sin_interval_ten (x := dicutD0) (by norm_num [dicutD0]) (by norm_num [dicutD0])
  dsimp only [dicutD0] at h ⊢
  norm_num at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The Goemans–Williamson MAX-DICUT constant is strictly less than `0.79608`. -/
theorem goemansWilliamsonDicutConstant_lt : goemansWilliamsonDicutConstant < 0.79608 := by
  have hd0 : 0 < dicutD0 := by norm_num [dicutD0]
  have hmem : π / 2 - dicutD0 ∈ Ico (0 : ℝ) (arccos (-1 / 3)) :=
    ⟨by dsimp only [dicutD0]; linarith only [pi_gt_d20],
     by linarith only [hd0, pi_div_two_lt_arccos_neg_third]⟩
  refine lt_of_le_of_lt (ciInf_le dicut_bddBelow ⟨π / 2 - dicutD0, hmem⟩) ?_
  have hs1 := sin_dicutD0_bounds.1
  rw [cos_pi_div_two_sub, div_lt_iff₀ (by linarith only [hs1]), div_mul_eq_mul_div,
    div_lt_iff₀ pi_pos]
  dsimp only [dicutD0] at hs1 ⊢
  nlinarith only [hs1, pi_gt_d20, pi_pos]

/-- **Goemans–Williamson MAX-DICUT constant bound.**
`goemansWilliamsonDicutConstant > 0.79607` [GoemansWilliamson1995, Section 7.3]. -/
theorem lt_goemansWilliamsonDicutConstant :
    (0.79607 : ℝ) < goemansWilliamsonDicutConstant := by
  have : Nonempty (Ico (0 : ℝ) (arccos (-1 / 3))) :=
    ⟨⟨0, le_rfl, (div_pos pi_pos zero_lt_two).trans pi_div_two_lt_arccos_neg_third⟩⟩
  refine lt_of_lt_of_le (by norm_num : (0.79607 : ℝ) < 79607001 / 100000000) (le_ciInf fun θ => ?_)
  rw [le_div_iff₀ (one_add_three_cos_pos θ.property.1 θ.property.2)]
  nth_rw 2 [div_mul_eq_mul_div]
  rw [le_div_iff₀ pi_pos]
  rcases le_or_gt (θ : ℝ) (π / 2) with h | h
  · have hd0 : 0 < dicutD0 := by norm_num [dicutD0]
    have htan := cos_le_cos_sub_sin_mul (x := θ) (x₀ := π / 2 - dicutD0)
      ⟨by linarith only [θ.property.1, pi_pos], h⟩
      ⟨by dsimp only [dicutD0]; linarith only [pi_gt_d20], by linarith only [hd0]⟩
    rw [cos_pi_div_two_sub, sin_pi_div_two_sub] at htan
    have hs := sin_dicutD0_bounds.2
    have hc := cos_interval_ten (x := dicutD0) (by norm_num [dicutD0]) (by norm_num [dicutD0])
    dsimp only [dicutD0] at hs hc
    norm_num at hc
    have hslope : 3 * (79607001 / 100000000 : ℝ) * π * cos dicutD0 ≤ 6 := by
      dsimp only [dicutD0]
      nlinarith only [hc.2, pi_lt_d20, pi_pos]
    have hend : (79607001 / 100000000 : ℝ) *
        (1 + 3 * (sin dicutD0 - cos dicutD0 * dicutD0)) ≤ 1 := by
      dsimp only [dicutD0]
      nlinarith only [hs, hc.1]
    nlinarith only [htan, h, hslope, hend, pi_pos]
  · set u := (θ : ℝ) - π / 2 with hu_def
    have hu0 : 0 ≤ u := sub_nonneg.2 h.le
    have hu1 : u < π / 6 := by
      have := θ.property.2.trans arccos_neg_third_lt_two_pi_div_three
      linarith only [hu_def, this]
    have hsin : u - u ^ 3 / 6 ≤ sin u := by
      rcases hu0.eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · exact (sin_gt_sub_cube h0).le
    have hu_sq : u ^ 2 ≤ 3 / 5 := by nlinarith only [hu0, hu1, pi_lt_d20]
    have hsin_lin : (9 / 10 : ℝ) * u ≤ sin u := by nlinarith only [hu0, hu_sq, hsin]
    rw [show (θ : ℝ) = u + π / 2 from (sub_add_cancel _ _).symm, cos_add_pi_div_two]
    nlinarith only [hu0, hsin_lin, pi_gt_d20, pi_pos]

/-! ### Lemma 7.3.2: inequality over the spherical-triangle angle set -/

/-- The spherical-triangle angle polytope
`S = {(a, b, c) ∈ [0, π]³ | a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2π}`
of [GoemansWilliamson1995, Lemma 7.3.2]. -/
def DicutAngleSet : Set (ℝ × ℝ × ℝ) :=
  {p | match p with
    | (a, b, c) =>
      0 ≤ a ∧ a ≤ π ∧ 0 ≤ b ∧ b ≤ π ∧ 0 ≤ c ∧ c ≤ π ∧
        a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * π}

/-- Membership characterization for `Cslib.ForMathlib.Real.DicutAngleSet`. -/
theorem mem_dicutAngleSet_iff {a b c : ℝ} :
    (a, b, c) ∈ DicutAngleSet ↔
      0 ≤ a ∧ a ≤ π ∧ 0 ≤ b ∧ b ≤ π ∧ 0 ≤ c ∧ c ≤ π ∧
        a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧ a + b + c ≤ 2 * π :=
  Iff.rfl

private noncomputable def dicutObj (p : ℝ × ℝ × ℝ) : ℝ :=
  1 - (p.1 + p.2.1 + p.2.2) / (2 * π) -
    goemansWilliamsonDicutConstant / 4 * (1 + cos p.1 + cos p.2.1 + cos p.2.2)

private theorem dicutObj_perm12 (a b c : ℝ) : dicutObj (b, a, c) = dicutObj (a, b, c) := by
  simp only [dicutObj]
  ring

private theorem dicutObj_perm13 (a b c : ℝ) : dicutObj (c, b, a) = dicutObj (a, b, c) := by
  simp only [dicutObj]
  ring

private theorem mem_dicutAngleSet_perm12 {a b c : ℝ} (h : (a, b, c) ∈ DicutAngleSet) :
    (b, a, c) ∈ DicutAngleSet := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h3, h4, h1, h2, h5, h6, h8, h7, by linarith only [h9], by linarith only [h10]⟩

private theorem mem_dicutAngleSet_perm13 {a b c : ℝ} (h : (a, b, c) ∈ DicutAngleSet) :
    (c, b, a) ∈ DicutAngleSet := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨h5, h6, h3, h4, h1, h2, by linarith only [h9], by linarith only [h8],
    by linarith only [h7], by linarith only [h10]⟩

private theorem isCompact_dicutAngleSet : IsCompact DicutAngleSet := by
  have hclosed : IsClosed DicutAngleSet := by
    have hset : DicutAngleSet = {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ π ∧ 0 ≤ p.2.1 ∧
        p.2.1 ≤ π ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ π ∧ p.1 ≤ p.2.1 + p.2.2 ∧
        p.2.1 ≤ p.1 + p.2.2 ∧ p.2.2 ≤ p.1 + p.2.1 ∧ p.1 + p.2.1 + p.2.2 ≤ 2 * π} := by
      ext ⟨a, b, c⟩
      rfl
    rw [hset]
    simp only [ofPred_and]
    repeat' refine IsClosed.inter ?_ ?_
    all_goals exact isClosed_le (by fun_prop) (by fun_prop)
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hclosed
    fun ⟨_, _, _⟩ ⟨h1, h2, h3, h4, h5, h6, _⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

private theorem one_add_cos_add_cos_add_cos_add (a b : ℝ) :
    1 + cos a + cos b + cos (a + b) =
      2 * cos ((a + b) / 2) * (cos ((a + b) / 2) + cos ((a - b) / 2)) := by
  have h := cos_two_mul ((a + b) / 2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  linarith [cos_add_cos a b, h]

/-- Case (1) of Lemma 7.3.2: `a + b + c = 2π`. -/
private theorem dicutObj_nonneg_of_sum_eq {a b c : ℝ} (hmem : (a, b, c) ∈ DicutAngleSet)
    (hsum : a + b + c = 2 * π) : 0 ≤ dicutObj (a, b, c) := by
  rcases hmem with ⟨_, _, _, _, _, h6, h7, h8, _, _⟩
  have hc : c = 2 * π - (a + b) := by linarith only [hsum]
  have hcos_le : cos ((a + b) / 2) ≤ 0 :=
    cos_nonpos_of_pi_div_two_le_of_le (by linarith only [h6, hsum])
      (by linarith only [hc, h6, h7, h8, pi_pos])
  have hdiff : |(a - b) / 2| ≤ π - (a + b) / 2 := by
    have hab : |a - b| ≤ c := abs_le.2 ⟨by linarith only [h8], by linarith only [h7]⟩
    rw [abs_div, abs_two]
    linarith only [hab, hsum]
  have hcos_sum : 0 ≤ cos ((a + b) / 2) + cos ((a - b) / 2) := by
    rw [← cos_abs ((a - b) / 2)]
    have hmon := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith only [h6, hsum, pi_pos]) hdiff
    rw [cos_pi_sub] at hmon
    linarith only [hmon]
  have hprod : 1 + cos a + cos b + cos c ≤ 0 := by
    rw [hc, cos_two_pi_sub, one_add_cos_add_cos_add_cos_add]
    nlinarith only [hcos_le, hcos_sum]
  dsimp only [dicutObj]
  rw [hsum, div_self (by positivity)]
  nlinarith only [goemansWilliamsonDicutConstant_nonneg, hprod]

private theorem dicut_case2_tangent {u u₀ lo hi : ℝ}
    (hu0 : 0 ≤ u₀) (hu0_pi : u₀ ≤ π / 2) (hu_0 : 0 ≤ u) (hu_pi : u ≤ π / 2)
    (hlo : lo ≤ u) (hhi : u ≤ hi) (hlo_hi : lo < hi)
    (h_lo : (0.39804 : ℝ) * (sin u₀ + cos u₀ * (lo - u₀)) *
        (1 + (sin u₀ + cos u₀ * (lo - u₀))) ≤ (2500 / 3927 : ℝ) * lo)
    (h_hi : (0.39804 : ℝ) * (sin u₀ + cos u₀ * (hi - u₀)) *
        (1 + (sin u₀ + cos u₀ * (hi - u₀))) ≤ (2500 / 3927 : ℝ) * hi) :
    (0.39804 : ℝ) * sin u * (1 + sin u) ≤ (2500 / 3927 : ℝ) * u := by
  have htan : sin u ≤ sin u₀ + cos u₀ * (u - u₀) := by
    have h := cos_le_cos_sub_sin_mul (x := π / 2 - u) (x₀ := π / 2 - u₀)
      ⟨by linarith only [hu_pi, pi_pos], by linarith only [hu_0]⟩
      ⟨by linarith only [hu0_pi, pi_pos], by linarith only [hu0]⟩
    rw [cos_pi_div_two_sub, cos_pi_div_two_sub, sin_pi_div_two_sub] at h
    linarith only [h]
  have hsin0 : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu_0 (by linarith only [hu_pi, pi_pos])
  set Lu := sin u₀ + cos u₀ * (u - u₀)
  have hconv : (hi - lo) * ((2500 / 3927 : ℝ) * u - 0.39804 * Lu * (1 + Lu)) =
      (hi - u) * ((2500 / 3927 : ℝ) * lo - 0.39804 * (sin u₀ + cos u₀ * (lo - u₀)) *
        (1 + (sin u₀ + cos u₀ * (lo - u₀)))) +
      (u - lo) * ((2500 / 3927 : ℝ) * hi - 0.39804 * (sin u₀ + cos u₀ * (hi - u₀)) *
        (1 + (sin u₀ + cos u₀ * (hi - u₀)))) +
      0.39804 * cos u₀ ^ 2 * (hi - lo) * (hi - u) * (u - lo) := by
    dsimp only [Lu]
    ring
  have hsq : 0 ≤ 0.39804 * cos u₀ ^ 2 * (hi - lo) * (hi - u) * (u - lo) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) (by linarith)
  have hLu : (0.39804 : ℝ) * Lu * (1 + Lu) ≤ (2500 / 3927 : ℝ) * u := by
    nlinarith only [h_lo, h_hi, hconv, hsq, hlo, hhi, hlo_hi]
  nlinarith only [hsin0, htan, hLu]

/-- Boundary quadratic bound for Case (2) of Lemma 7.3.2 on `[0, π / 2]`. -/
private theorem dicut_case2_u {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ π / 2) :
    (0.39804 : ℝ) * sin u * (1 + sin u) ≤ 2 * u / π := by
  suffices h : (0.39804 : ℝ) * sin u * (1 + sin u) ≤ (2500 / 3927 : ℝ) * u by
    refine h.trans ?_
    rw [le_div_iff₀ pi_pos]
    nlinarith only [hu0, pi_lt_d20]
  have hsin0 : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith only [hu, pi_pos])
  by_cases h1 : u ≤ 0.59
  · nlinarith only [sin_le hu0, hsin0, h1, hu0]
  by_cases h2 : 1.251 ≤ u
  · nlinarith only [sin_le_one u, hsin0, h2]
  by_cases h3 : u ≤ 0.92
  · have hs := sin_interval_ten (x := 0.8) (by norm_num) (by norm_num)
    have hc := cos_interval_ten (x := 0.8) (by norm_num) (by norm_num)
    norm_num at hs hc
    exact dicut_case2_tangent (u₀ := 0.8) (lo := 0.59) (hi := 0.92) (by norm_num)
      (by linarith only [pi_gt_d20]) hu0 hu (by linarith) h3 (by norm_num)
      (by nlinarith only [hs.1, hs.2, hc.1, hc.2]) (by nlinarith only [hs.1, hs.2, hc.1, hc.2])
  · have hs := sin_interval_ten (x := 1) (by norm_num) (by norm_num)
    have hc := cos_interval_ten (x := 1) (by norm_num) (by norm_num)
    norm_num at hs hc
    exact dicut_case2_tangent (u₀ := 1) (lo := 0.92) (hi := 1.251) (by norm_num)
      (by linarith only [pi_gt_d20]) hu0 hu (by linarith) (by linarith) (by norm_num)
      (by nlinarith only [hs.1, hs.2, hc.1, hc.2]) (by nlinarith only [hs.1, hs.2, hc.1, hc.2])

/-- Case (2) of Lemma 7.3.2: `c = a + b` for `(a, b, c) ∈ DicutAngleSet`. -/
private theorem dicutObj_nonneg_of_add_eq {a b c : ℝ} (hmem : (a, b, c) ∈ DicutAngleSet)
    (heq : c = a + b) : 0 ≤ dicutObj (a, b, c) := by
  rcases hmem with ⟨h1, _, h3, _, _, h6, _⟩
  set x := (a + b) / 2 with hx_def
  have hcos_x : 0 ≤ cos x :=
    cos_nonneg_of_mem_Icc ⟨by linarith only [hx_def, h1, h3, pi_pos],
      by linarith only [hx_def, heq, h6]⟩
  have hcos_ub : 1 + cos a + cos b + cos c ≤ 2 * cos x * (1 + cos x) := by
    rw [heq, one_add_cos_add_cos_add_cos_add]
    nlinarith only [hcos_x, cos_le_one ((a - b) / 2)]
  have h2 := dicut_case2_u (u := π / 2 - x) (by linarith only [hx_def, heq, h6])
    (by linarith only [hx_def, h1, h3])
  rw [sin_pi_div_two_sub] at h2
  have hsum : 1 - (a + b + c) / (2 * π) = 2 * (π / 2 - x) / π := by
    rw [heq, hx_def]
    field_simp [pi_ne_zero]
    ring
  have hprod0 : 0 ≤ cos x * (1 + cos x) := by nlinarith only [hcos_x]
  have hβ_ub : goemansWilliamsonDicutConstant / 4 * (1 + cos a + cos b + cos c) ≤
      (0.39804 : ℝ) * cos x * (1 + cos x) := by
    nlinarith only [hcos_ub, hprod0, goemansWilliamsonDicutConstant_nonneg,
      goemansWilliamsonDicutConstant_lt]
  dsimp only [dicutObj]
  linarith only [h2, hsum, hβ_ub]

private theorem le_pi_div_two_and_sin_eq_of_isMinOn {a b c : ℝ}
    (hmin : IsMinOn dicutObj DicutAngleSet (a, b, c)) (hmem : (a, b, c) ∈ DicutAngleSet)
    (h1 : a < b + c) (h2 : b < a + c) (h3 : c < a + b) (h4 : a + b + c < 2 * π) :
    a ≤ π / 2 ∧ sin a = 2 / (goemansWilliamsonDicutConstant * π) := by
  rcases hmem with ⟨_, haπ, hb0, hbπ, hc0, hcπ, _⟩
  set δ := min (min (b + c - a) (a + c - b))
    (min (a + b - c) (min (2 * π - (a + b + c)) (π / 2)))
  have hδ0 : 0 < δ := by
    simp only [δ, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith, by positivity⟩⟩
  have hIcc : ∀ t ∈ Icc (a - δ) (a + δ), (t, b, c) ∈ DicutAngleSet := fun t ht => by
    have hδ : δ ≤ b + c - a ∧ δ ≤ a + c - b ∧ δ ≤ a + b - c ∧ δ ≤ 2 * π - (a + b + c) := by
      simp only [δ, min_le_iff, le_refl, or_true, true_or, and_self]
    exact ⟨by linarith [ht.1], by linarith [ht.2], hb0, hbπ, hc0, hcπ,
      by linarith [ht.2], by linarith [ht.1], by linarith [ht.1], by linarith [ht.2]⟩
  have hδπ : δ < π := by
    have : δ ≤ π / 2 := by simp only [δ, min_le_iff, le_refl, or_true]
    linarith [pi_pos]
  have hβpos : 0 < goemansWilliamsonDicutConstant :=
    (by norm_num : (0 : ℝ) < 0.79607).trans lt_goemansWilliamsonDicutConstant
  have hmid : dicutObj (a + δ, b, c) + dicutObj (a - δ, b, c) - 2 * dicutObj (a, b, c) =
      goemansWilliamsonDicutConstant / 2 * (1 - cos δ) * cos a := by
    simp only [dicutObj, cos_add, cos_sub]
    ring
  have hcosδ : cos δ < 1 := by
    simpa only [cos_zero] using cos_lt_cos_of_nonneg_of_le_pi le_rfl hδπ.le hδ0
  have hp : dicutObj (a, b, c) ≤ dicutObj (a + δ, b, c) := hmin (hIcc (a + δ) ⟨by linarith, le_rfl⟩)
  have hm : dicutObj (a, b, c) ≤ dicutObj (a - δ, b, c) := hmin (hIcc (a - δ) ⟨le_rfl, by linarith⟩)
  have hcos_a : 0 ≤ cos a := nonneg_of_mul_nonneg_right
    (show 0 ≤ goemansWilliamsonDicutConstant / 2 * (1 - cos δ) * cos a by
      linarith only [hp, hm, hmid])
    (by nlinarith [hβpos, hcosδ])
  have hlocal : IsLocalMin (fun t => dicutObj (t, b, c)) a :=
    Filter.Eventually.mono (Ioo_mem_nhds (by linarith) (by linarith)) fun t ht =>
      hmin (hIcc t ⟨ht.1.le, ht.2.le⟩)
  have hd : HasDerivAt (fun t => dicutObj (t, b, c))
      (-(1 / (2 * π)) + goemansWilliamsonDicutConstant / 4 * sin a) a := by
    have hd1 := (((hasDerivAt_id a).add_const b).add_const c).div_const (2 * π) |>.const_sub 1
    have hd2 := ((((hasDerivAt_cos a).const_add 1).add_const (cos b)).add_const (cos c)).const_mul
      (goemansWilliamsonDicutConstant / 4)
    exact (hd1.sub hd2).congr_deriv (by ring)
  have hz := hlocal.hasDerivAt_eq_zero hd
  refine ⟨not_lt.mp fun hlt =>
    (cos_neg_of_pi_div_two_lt_of_lt hlt (by linarith [pi_pos])).not_ge hcos_a, ?_⟩
  field_simp [pi_ne_zero, hβpos.ne'] at hz ⊢
  linarith only [hz]

/-- **Goemans–Williamson, Lemma 7.3.2.** On the spherical-triangle angle polytope `DicutAngleSet`,
`1 - (a + b + c) / (2π) ≥ (β / 4) · (1 + cos a + cos b + cos c)`
[GoemansWilliamson1995, Lemma 7.3.2]. -/
theorem goemansWilliamsonDicutConstant_mul_add_cos_le {a b c : ℝ}
    (hmem : (a, b, c) ∈ DicutAngleSet) :
    goemansWilliamsonDicutConstant / 4 * (1 + cos a + cos b + cos c) ≤
      1 - (a + b + c) / (2 * π) := by
  suffices h : 0 ≤ dicutObj (a, b, c) by
    dsimp only [dicutObj] at h
    linarith only [h]
  have hcont : Continuous dicutObj := by
    unfold dicutObj
    fun_prop
  obtain ⟨⟨m1, m2, m3⟩, hm_mem, hm_min⟩ := isCompact_dicutAngleSet.exists_isMinOn
    ⟨(0, 0, 0), ⟨le_rfl, pi_pos.le, le_rfl, pi_pos.le, le_rfl, pi_pos.le,
      by norm_num, by norm_num, by norm_num, by linarith only [pi_pos]⟩⟩ hcont.continuousOn
  refine le_trans ?_ (hm_min hmem)
  have ⟨h1, _, h3, _, h5, _, h7, h8, h9, h10⟩ := hm_mem
  by_cases hsum : m1 + m2 + m3 = 2 * π
  · exact dicutObj_nonneg_of_sum_eq hm_mem hsum
  by_cases hc_eq : m3 = m1 + m2
  · exact dicutObj_nonneg_of_add_eq hm_mem hc_eq
  by_cases ha_eq : m1 = m2 + m3
  · rw [← dicutObj_perm13 m1 m2 m3]
    exact dicutObj_nonneg_of_add_eq (mem_dicutAngleSet_perm13 hm_mem) (by linarith only [ha_eq])
  by_cases hb_eq : m2 = m1 + m3
  · rw [← dicutObj_perm12 m1 m2 m3, ← dicutObj_perm13 m2 m1 m3]
    exact dicutObj_nonneg_of_add_eq (mem_dicutAngleSet_perm13 (mem_dicutAngleSet_perm12 hm_mem))
      (by linarith only [hb_eq])
  have h7s : m1 < m2 + m3 := lt_of_le_of_ne h7 ha_eq
  have h8s : m2 < m1 + m3 := lt_of_le_of_ne h8 hb_eq
  have h9s : m3 < m1 + m2 := lt_of_le_of_ne h9 hc_eq
  have h10s : m1 + m2 + m3 < 2 * π := lt_of_le_of_ne h10 hsum
  obtain ⟨ha_le, hsa⟩ := le_pi_div_two_and_sin_eq_of_isMinOn hm_min hm_mem h7s h8s h9s h10s
  obtain ⟨hb_le, hsb⟩ := le_pi_div_two_and_sin_eq_of_isMinOn
    (fun q hq => (dicutObj_perm12 m1 m2 m3).symm ▸ hm_min hq) (mem_dicutAngleSet_perm12 hm_mem)
    h8s h7s (by linarith only [h9s]) (by linarith only [h10s])
  obtain ⟨hc_le, hsc⟩ := le_pi_div_two_and_sin_eq_of_isMinOn
    (fun q hq => (dicutObj_perm13 m1 m2 m3).symm ▸ hm_min hq) (mem_dicutAngleSet_perm13 hm_mem)
    (by linarith only [h9s]) (by linarith only [h8s]) (by linarith only [h7s])
    (by linarith only [h10s])
  have hab : m1 = m2 := strictMonoOn_sin.injOn ⟨by linarith only [h1, pi_pos], ha_le⟩
    ⟨by linarith only [h3, pi_pos], hb_le⟩ (hsa.trans hsb.symm)
  have hac : m1 = m3 := strictMonoOn_sin.injOn ⟨by linarith only [h1, pi_pos], ha_le⟩
    ⟨by linarith only [h5, pi_pos], hc_le⟩ (hsa.trans hsc.symm)
  rw [← hab, ← hac]
  have hdef := goemansWilliamsonDicutConstant_mul_one_add_three_cos_le h1
    (ha_le.trans_lt pi_div_two_lt_arccos_neg_third)
  dsimp only [dicutObj]
  have hrew : 1 - (m1 + m1 + m1) / (2 * π) = (2 / π * (2 * π - 3 * m1)) / 4 := by
    field_simp [pi_ne_zero]
    ring
  linarith only [hdef, hrew]

end Cslib.ForMathlib.Real
