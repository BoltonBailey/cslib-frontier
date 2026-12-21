/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.SmallSetExpansion
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Hypercontractive Noise Correlation of Boolean Rectangles and Rectangle Partitions

General Boolean-analysis building blocks for `ρ`-correlated rectangle expectations and pairwise-
disjoint rectangle partitions on the Boolean cube `ι → Bool` (Part of #20320, motivated by the
independent-mask correlation analysis and protocol-leaf noise-stability estimates of
[DahiyaGoosHarmsHatamiHatamiLovettYuan2026], Section 4).

For finite subsets `A, B : Finset (ι → Bool)` with indicator functions
`(A : Set (ι → Bool)).indicator 1` and uniform densities
`𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x`, the `ρ`-correlated rectangle
expectation is
`rectNoiseCorr ρ A B = 𝔼 x, (A : Set _).indicator 1 x * noiseOp ρ ((B : Set _).indicator 1) x`,
while the independent uniform product mass is `rectUnifProd A B`. Reuses `Cslib.BitString.noiseOp`,
`Cslib.BitString.bernoulliAverage`, `Cslib.BitString.supportEquiv`,
`Cslib.BitString.noiseStability_indicator_le`, and Mathlib's `Equiv.piEquivPiSubtypeProd`.

## Main definitions

* `Cslib.BooleanAnalysis.NoiseRectangle.rectNoiseCorr`: `ρ`-correlated rectangle expectation
  `𝔼 x, (A : Set (ι → Bool)).indicator 1 x * noiseOp ρ ((B : Set (ι → Bool)).indicator 1) x`.
* `Cslib.BooleanAnalysis.NoiseRectangle.rectUnifProd`: independent uniform product mass of
  `A × B`.
* `Cslib.BooleanAnalysis.NoiseRectangle.noisePairExpect`: `ρ`-correlated pair expectation
  `𝔼 x, noiseOp ρ (fun y => F x y) x` for any two-input observable `F`.

## Main results

* `Cslib.BooleanAnalysis.NoiseRectangle.noisePairExpect_eq_bernoulliAverage_combine`,
  `Cslib.BooleanAnalysis.NoiseRectangle.rectNoiseCorr_eq_bernoulliAverage_combine`: independent-
  mask coupling identity expressing a `ρ`-correlated pair `(X, Y)` via a Bernoulli(`ρ`) coordinate
  mask `M`, uniform shared bits on `supportEquiv M`, and independent uniform bits outside it.
* `Cslib.BooleanAnalysis.NoiseRectangle.abs_rectNoiseCorr_sub_rectUnifProd_le_abs`,
  `Cslib.BooleanAnalysis.NoiseRectangle.rectNoiseCorr_dev_le_rpow`,
  `Cslib.BooleanAnalysis.NoiseRectangle.rectNoiseCorr_dev_le_negMulLog`: single-rectangle
  hypercontractive deviation bounds for all `|ρ| ≤ 1`, including the coarse power bound and the
  entropy-weighted large-rectangle bound.
* `Cslib.BooleanAnalysis.NoiseRectangle.sum_negMulLog_le_of_sum_le_one`: Jensen entropy-sum bound
  for at most `2 ^ d` sub-probability weights.
* `Cslib.BooleanAnalysis.NoiseRectangle.rectPartitionNoiseCorr_bound`: for any pairwise-disjoint
  family of `L ≤ 2 ^ d` rectangles `A_j × B_j`, any subfamily `S`, and any `ρ ∈ [-1, 1]`,
  `|∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)| ≤ 16 * |ρ| * (d + 1)`.

## References

* [Y. Dahiya, M. Göös, N. Harms, H. Hatami, P. Hatami, S. Lovett, and W. Yuan, *Communication
  Complexity of Disambiguations of Gap Hamming Distance*, Section 4, p. 7
  ][DahiyaGoosHarmsHatamiHatamiLovettYuan2026]
* [R. O'Donnell, *Analysis of Boolean Functions*, Chapter 9][ODonnell2014]
-/

public section

namespace Cslib.BooleanAnalysis.NoiseRectangle

open Finset Cslib.BitString
open scoped BigOperators

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `ρ`-correlated rectangle expectation
`𝔼 x, (A : Set (ι → Bool)).indicator 1 x * noiseOp ρ ((B : Set (ι → Bool)).indicator 1) x`. -/
@[expose] noncomputable def rectNoiseCorr (ρ : ℝ) (A B : Finset (ι → Bool)) : ℝ :=
  𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x *
    noiseOp ρ ((B : Set (ι → Bool)).indicator 1) x

/-- Uniform independent product mass of a rectangle `A × B`. -/
@[expose] noncomputable def rectUnifProd (A B : Finset (ι → Bool)) : ℝ :=
  (𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) *
    (𝔼 x, (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x)

/-- Expectation of a two-input observable `F` over a `ρ`-correlated pair `(X, Y)`. -/
@[expose] noncomputable def noisePairExpect (ρ : ℝ) (F : (ι → Bool) → (ι → Bool) → ℝ) : ℝ :=
  𝔼 x, noiseOp ρ (fun y => F x y) x

/-! ### Basic normalization and algebraic API -/

/-- The uniform density of a finite subset of the cube is nonnegative. -/
private theorem expect_indicator_nonneg (A : Finset (ι → Bool)) :
    0 ≤ 𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x :=
  expect_nonneg fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x

/-- The uniform density of a finite subset of the cube is at most `1`. -/
private theorem expect_indicator_le_one (A : Finset (ι → Bool)) :
    (𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ≤ 1 := by
  refine expect_le univ_nonempty fun x _ => ?_
  by_cases hx : x ∈ (A : Set (ι → Bool))
  · simp only [Set.indicator_of_mem hx, Pi.one_apply, le_rfl]
  · simp only [Set.indicator_of_notMem hx, zero_le_one]

/-- `rectUnifProd` is commutative. -/
@[scoped grind =]
theorem rectUnifProd_comm (A B : Finset (ι → Bool)) :
    rectUnifProd A B = rectUnifProd B A :=
  mul_comm _ _

/-- `rectUnifProd` vanishes when the left set is empty. -/
@[simp, scoped grind =]
theorem rectUnifProd_empty_left (B : Finset (ι → Bool)) : rectUnifProd ∅ B = 0 := by
  simp only [rectUnifProd, Finset.coe_empty, Set.indicator_empty, Fintype.expect_const, zero_mul]

/-- `rectUnifProd` vanishes when the right set is empty. -/
@[simp, scoped grind =]
theorem rectUnifProd_empty_right (A : Finset (ι → Bool)) : rectUnifProd A ∅ = 0 := by
  rw [rectUnifProd_comm, rectUnifProd_empty_left]

/-- `rectUnifProd` with `univ` on the left reduces to the uniform density of `B`. -/
@[simp, scoped grind =]
theorem rectUnifProd_univ_left (B : Finset (ι → Bool)) :
    rectUnifProd Finset.univ B = 𝔼 x, (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x := by
  simp only [rectUnifProd, Finset.coe_univ, Set.indicator_univ, Pi.one_apply,
    Fintype.expect_const, one_mul]

/-- `rectUnifProd` with `univ` on the right reduces to the uniform density of `A`. -/
@[simp, scoped grind =]
theorem rectUnifProd_univ_right (A : Finset (ι → Bool)) :
    rectUnifProd A Finset.univ = 𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x := by
  rw [rectUnifProd_comm, rectUnifProd_univ_left]

/-- `rectNoiseCorr` is symmetric in `A` and `B`. -/
@[scoped grind =]
theorem rectNoiseCorr_comm (ρ : ℝ) (A B : Finset (ι → Bool)) :
    rectNoiseCorr ρ A B = rectNoiseCorr ρ B A := by
  unfold rectNoiseCorr
  rw [expect_mul_noiseOp_comm]
  exact expect_congr rfl fun x _ => mul_comm _ _

/-- At `ρ = 0`, `rectNoiseCorr` reduces to `rectUnifProd`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_zero (A B : Finset (ι → Bool)) :
    rectNoiseCorr 0 A B = rectUnifProd A B := by
  simp only [rectNoiseCorr, noiseOp_zero, ← expect_mul, rectUnifProd]

/-- At `ρ = 1`, `rectNoiseCorr` reduces to the uniform density of `A ∩ B`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_one (A B : Finset (ι → Bool)) :
    rectNoiseCorr 1 A B =
      𝔼 x, ((A ∩ B : Finset (ι → Bool)) : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x := by
  have hmul (x : ι → Bool) :
      (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x *
        (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x =
      ((A ∩ B : Finset (ι → Bool)) : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x := by
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simp [ha, hb]
  simp only [rectNoiseCorr, noiseOp_one, hmul]

/-- `rectNoiseCorr` vanishes when `A = ∅`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_empty_left (ρ : ℝ) (B : Finset (ι → Bool)) :
    rectNoiseCorr ρ ∅ B = 0 := by
  simp only [rectNoiseCorr, Finset.coe_empty, Set.indicator_empty, zero_mul, Fintype.expect_const]

/-- `rectNoiseCorr` vanishes when `B = ∅`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_empty_right (ρ : ℝ) (A : Finset (ι → Bool)) :
    rectNoiseCorr ρ A ∅ = 0 := by
  rw [rectNoiseCorr_comm, rectNoiseCorr_empty_left]

/-- `rectNoiseCorr` with `A = univ` reduces to the uniform density of `B`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_univ_left (ρ : ℝ) (B : Finset (ι → Bool)) :
    rectNoiseCorr ρ Finset.univ B =
      𝔼 x, (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x := by
  simp only [rectNoiseCorr, Finset.coe_univ, Set.indicator_univ, Pi.one_apply, one_mul,
    expect_noiseOp]

/-- `rectNoiseCorr` with `B = univ` reduces to the uniform density of `A`. -/
@[simp, scoped grind =]
theorem rectNoiseCorr_univ_right (ρ : ℝ) (A : Finset (ι → Bool)) :
    rectNoiseCorr ρ A Finset.univ =
      𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x := by
  rw [rectNoiseCorr_comm, rectNoiseCorr_univ_left]

/-- `noisePairExpect` of a product indicator equals `rectNoiseCorr`. -/
theorem noisePairExpect_rect (ρ : ℝ) (A B : Finset (ι → Bool)) :
    noisePairExpect ρ (fun x y =>
      (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x *
        (B : Set (ι → Bool)).indicator 1 y) = rectNoiseCorr ρ A B := by
  unfold noisePairExpect rectNoiseCorr
  exact expect_congr rfl fun x _ => noiseOp_const_mul ρ _ _ x

/-! ### Independent-mask coupling identity -/

/-- Pointwise pair-weight expansion of `noisePairExpect ρ F`. -/
private theorem noisePairExpect_eq_sum_prod (ρ : ℝ) (F : (ι → Bool) → (ι → Bool) → ℝ) :
    noisePairExpect ρ F =
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (∏ i : ι, if x i = y i then (1 + ρ) / 4 else (1 - ρ) / 4) * F x y := by
  unfold noisePairExpect noiseOp bernoulliAverage
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow,
    Nat.cast_ofNat, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_).symm
  have hxy : x + (x + y) = y := by
    funext i
    simp only [Pi.add_apply, Bool.add_eq_xor]
    cases x i <;> cases y i <;> rfl
  simp only [Equiv.coe_addLeft, hxy, ← mul_assoc]
  congr 1
  have hhalf : ((2 : ℝ) ^ Fintype.card ι)⁻¹ = ∏ _ : ι, (1 / 2 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, one_div, inv_pow]
  rw [hhalf, bernoulliWeight, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hadd : (x + y) i = (x i ^^ y i) := rfl
  rw [hadd]
  cases x i <;> cases y i <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] <;> ring

/-- Fixed-mask triple expectation expressed as a weighted sum over pairs `(x, y)`. -/
private theorem tripleExpect_combine_eq_sum (M : ι → Bool)
    (F : (ι → Bool) → (ι → Bool) → ℝ) :
    (𝔼 w : {i : ι // i ∈ supportEquiv M} → Bool,
      𝔼 x' : {i : ι // i ∉ supportEquiv M} → Bool,
        𝔼 y' : {i : ι // i ∉ supportEquiv M} → Bool,
          F ((Equiv.piEquivPiSubtypeProd (· ∈ supportEquiv M) fun _ => Bool).symm (w, x'))
            ((Equiv.piEquivPiSubtypeProd (· ∈ supportEquiv M) fun _ => Bool).symm (w, y'))) =
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (∏ i : ι, if M i then (if x i = y i then (1 / 2 : ℝ) else 0) else 1 / 4) * F x y := by
  set I := supportEquiv M
  set e := Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Bool)
  have hagree_sum :
      (∑ w : {i : ι // i ∈ I} → Bool, ∑ x' : {i : ι // i ∉ I} → Bool,
        ∑ y' : {i : ι // i ∉ I} → Bool, F (e.symm (w, x')) (e.symm (w, y'))) =
      ∑ x : ι → Bool, ∑ y : ι → Bool,
        (if (e x).1 = (e y).1 then (1 : ℝ) else 0) * F x y := by
    refine Eq.symm ?_
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [Equiv.apply_symm_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hcardI : Fintype.card ({i : ι // i ∈ I} → Bool) = 2 ^ I.card := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
  have hcardIc : Fintype.card ({i : ι // i ∉ I} → Bool) = 2 ^ (Fintype.card ι - I.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hnorm :
      (((2 : ℝ) ^ I.card)⁻¹ * (((2 : ℝ) ^ (Fintype.card ι - I.card))⁻¹ *
        ((2 : ℝ) ^ (Fintype.card ι - I.card))⁻¹)) =
      ∏ i : ι, if M i then (1 / 2 : ℝ) else 1 / 4 := by
    have hcard_not : (Finset.univ.filter fun i : ι => ¬ M i = true).card =
        Fintype.card ι - I.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i : ι => M i = true)
      rw [Finset.card_univ] at h
      change I.card + _ = _ at h
      omega
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hcard_not]
    change _ = (1 / 2 : ℝ) ^ I.card * (1 / 4 : ℝ) ^ (Fintype.card ι - I.card)
    rw [one_div, inv_pow, show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ by norm_num, mul_pow, inv_pow]
  simp only [Fintype.expect_eq_sum_div_card, hcardI, hcardIc, Nat.cast_pow, Nat.cast_ofNat,
    div_eq_inv_mul, ← Finset.mul_sum, ← mul_assoc]
  rw [mul_assoc (((2 : ℝ) ^ I.card)⁻¹), hnorm, hagree_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc]
  congr 1
  by_cases hagree : (e x).1 = (e y).1
  · rw [ite_eq_left hagree, mul_one]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hMi : M i
    · simp only [Bool.false_eq_true, ite_false, one_div, mul_one]
    · have hi : i ∈ I := (mem_supportEquiv M i).mpr hMi
      have hxy : x i = y i := congrFun hagree ⟨i, hi⟩
      simp only [ite_true, hxy, one_div, mul_one]
  · rw [ite_eq_right hagree, mul_zero]
    have hex : ∃ i ∈ I, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hagree (funext fun ⟨i, hi⟩ => hall i hi)
    obtain ⟨i, hiI, hne⟩ := hex
    exact (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp only [(mem_supportEquiv M i).mp hiI, hne, ite_true, ite_false])).symm

/-- **Independent-Mask Coupling Identity**:
the `ρ`-correlated pair expectation `noisePairExpect ρ F` equals the Bernoulli-weighted average
over coordinate masks `M`, uniform shared bits `w` on `supportEquiv M`, and independent uniform
bits `x', y'` outside `supportEquiv M`. The identity is algebraic and holds for all `ρ : ℝ`; when
`0 ≤ ρ ≤ 1`, it expresses `(X, Y)` by sampling `I ∼ Ber(ρ)^|ι|`, shared uniform `w` on `I`, and
independent uniform `x', y'` on `Iᶜ`. -/
theorem noisePairExpect_eq_bernoulliAverage_combine (ρ : ℝ)
    (F : (ι → Bool) → (ι → Bool) → ℝ) :
    noisePairExpect ρ F =
      bernoulliAverage ρ fun M : ι → Bool =>
        𝔼 w : {i : ι // i ∈ supportEquiv M} → Bool,
          𝔼 x' : {i : ι // i ∉ supportEquiv M} → Bool,
            𝔼 y' : {i : ι // i ∉ supportEquiv M} → Bool,
              F ((Equiv.piEquivPiSubtypeProd (· ∈ supportEquiv M) fun _ => Bool).symm (w, x'))
                ((Equiv.piEquivPiSubtypeProd (· ∈ supportEquiv M) fun _ => Bool).symm (w, y')) := by
  simp_rw [tripleExpect_combine_eq_sum]
  rw [noisePairExpect_eq_sum_prod, bernoulliAverage_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [bernoulliAverage_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show (fun M : ι → Bool =>
      (∏ i : ι, if M i then (if x i = y i then (1 / 2 : ℝ) else 0) else 1 / 4) * F x y) =
      fun M => F x y * ∏ i : ι, if M i then (if x i = y i then (1 / 2 : ℝ) else 0) else 1 / 4 from
    funext fun M => mul_comm _ _, bernoulliAverage_const_mul, mul_comm (F x y)]
  congr 1
  rw [bernoulliAverage_prod ρ
    (fun i b => if b then (if x i = y i then (1 / 2 : ℝ) else 0) else 1 / 4)]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hxy : x i = y i <;> simp only [hxy, Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- **Independent-Mask Coupling Identity for a rectangle `A × B`**. -/
theorem rectNoiseCorr_eq_bernoulliAverage_combine (ρ : ℝ) (A B : Finset (ι → Bool)) :
    rectNoiseCorr ρ A B =
      bernoulliAverage ρ fun M : ι → Bool =>
        𝔼 w : {i : ι // i ∈ supportEquiv M} → Bool,
          𝔼 x' : {i : ι // i ∉ supportEquiv M} → Bool,
            𝔼 y' : {i : ι // i ∉ supportEquiv M} → Bool,
              (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ)
                ((Equiv.piEquivPiSubtypeProd (· ∈ supportEquiv M) fun _ => Bool).symm (w, x')) *
              (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ)
                ((Equiv.piEquivPiSubtypeProd (· ∈ supportEquiv M) fun _ => Bool).symm (w, y')) := by
  rw [← noisePairExpect_rect, noisePairExpect_eq_bernoulliAverage_combine]

/-! ### Single-rectangle hypercontractive noise-correlation bounds -/

/-- Non-empty Fourier tail of `noiseStability |ρ| ((A : Set _).indicator 1)` is bounded by
`p ^ (2 / (1 + |ρ|)) - p ^ 2`, via `Cslib.BitString.noiseStability_indicator_le`. -/
private theorem sum_erase_empty_fourier_sq_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (A : Finset (ι → Bool)) :
    ∑ S ∈ Finset.univ.erase (∅ : Finset ι),
        |ρ| ^ #S * fourierCoeff ((A : Set (ι → Bool)).indicator 1) S ^ 2 ≤
      (𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ (2 / (1 + |ρ|)) -
        (𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ 2 := by
  have hstab := noiseStability_eq_sum |ρ| ((A : Set (ι → Bool)).indicator 1)
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι)),
    Finset.card_empty, pow_zero, one_mul, fourierCoeff_empty] at hstab
  linarith [noiseStability_indicator_le (abs_nonneg ρ) hρ (A : Set (ι → Bool))]

/-- **Single-Rectangle Hypercontractive Noise-Correlation Bound** (for all `|ρ| ≤ 1`):
`|rectNoiseCorr ρ A B - rectUnifProd A B| ≤ √(p^(2/(1+|ρ|)) - p^2) * √(q^(2/(1+|ρ|)) - q^2)`,
where `p` and `q` are the uniform densities of `A` and `B`. -/
theorem abs_rectNoiseCorr_sub_rectUnifProd_le_abs {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (A B : Finset (ι → Bool)) :
    |rectNoiseCorr ρ A B - rectUnifProd A B| ≤
      Real.sqrt ((𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ (2 / (1 + |ρ|)) -
          (𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ 2) *
        Real.sqrt ((𝔼 x, (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ (2 / (1 + |ρ|)) -
          (𝔼 x, (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ 2) := by
  set fA : (ι → Bool) → ℝ := (A : Set (ι → Bool)).indicator 1
  set fB : (ι → Bool) → ℝ := (B : Set (ι → Bool)).indicator 1
  have hfour : rectNoiseCorr ρ A B - rectUnifProd A B =
      ∑ S ∈ Finset.univ.erase (∅ : Finset ι),
        ρ ^ #S * (fourierCoeff fA S * fourierCoeff fB S) := by
    have heq := expect_mul_noiseOp_eq_sum ρ fA fB
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset ι)),
      Finset.card_empty, pow_zero, one_mul, fourierCoeff_empty, fourierCoeff_empty] at heq
    unfold rectNoiseCorr rectUnifProd
    linarith
  let a : Finset ι → ℝ := fun S => Real.sqrt (|ρ| ^ #S) * |fourierCoeff fA S|
  let b : Finset ι → ℝ := fun S => Real.sqrt (|ρ| ^ #S) * |fourierCoeff fB S|
  have hab (S : Finset ι) : |ρ ^ #S * (fourierCoeff fA S * fourierCoeff fB S)| = a S * b S := by
    rw [abs_mul, abs_mul, abs_pow, ← Real.mul_self_sqrt (pow_nonneg (abs_nonneg ρ) _)]
    simp only [a, b]
    ring
  have ha_sq (S : Finset ι) : a S ^ 2 = |ρ| ^ #S * fourierCoeff fA S ^ 2 := by
    simp only [a, mul_pow, Real.sq_sqrt (pow_nonneg (abs_nonneg ρ) _), sq_abs]
  have hb_sq (S : Finset ι) : b S ^ 2 = |ρ| ^ #S * fourierCoeff fB S ^ 2 := by
    simp only [b, mul_pow, Real.sq_sqrt (pow_nonneg (abs_nonneg ρ) _), sq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase (∅ : Finset ι)) a b
  have hA_nonneg : 0 ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset ι), a S ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc |rectNoiseCorr ρ A B - rectUnifProd A B|
      ≤ ∑ S ∈ Finset.univ.erase (∅ : Finset ι), a S * b S := by
        rw [hfour]
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun S _ => hab S)
    _ ≤ Real.sqrt ((∑ S ∈ Finset.univ.erase (∅ : Finset ι), a S ^ 2) *
          (∑ S ∈ Finset.univ.erase (∅ : Finset ι), b S ^ 2)) :=
        Real.le_sqrt_of_sq_le hcs
    _ = Real.sqrt (∑ S ∈ Finset.univ.erase (∅ : Finset ι), a S ^ 2) *
          Real.sqrt (∑ S ∈ Finset.univ.erase (∅ : Finset ι), b S ^ 2) :=
        Real.sqrt_mul hA_nonneg _
    _ ≤ Real.sqrt ((𝔼 x, fA x) ^ (2 / (1 + |ρ|)) - (𝔼 x, fA x) ^ 2) *
          Real.sqrt ((𝔼 x, fB x) ^ (2 / (1 + |ρ|)) - (𝔼 x, fB x) ^ 2) := by
        refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        · exact Real.sqrt_le_sqrt (by simpa only [ha_sq] using sum_erase_empty_fourier_sq_le hρ A)
        · exact Real.sqrt_le_sqrt (by simpa only [hb_sq] using sum_erase_empty_fourier_sq_le hρ B)

/-- Coarse power bound for any rectangle:
`|rectNoiseCorr ρ A B - rectUnifProd A B| ≤ rectUnifProd A B ^ (1 / (1 + |ρ|))`. -/
theorem rectNoiseCorr_dev_le_rpow {ρ : ℝ} (hρ : |ρ| ≤ 1) (A B : Finset (ι → Bool)) :
    |rectNoiseCorr ρ A B - rectUnifProd A B| ≤
      rectUnifProd A B ^ (1 / (1 + |ρ|)) := by
  have h1r : 0 < 1 + |ρ| := by linarith [abs_nonneg ρ]
  have hsqrt_pow (p : ℝ) (hp : 0 ≤ p) :
      Real.sqrt (p ^ (2 / (1 + |ρ|)) - p ^ 2) ≤ p ^ (1 / (1 + |ρ|)) := by
    calc Real.sqrt (p ^ (2 / (1 + |ρ|)) - p ^ 2)
        ≤ Real.sqrt (p ^ (2 / (1 + |ρ|))) :=
          Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg p))
      _ = p ^ (1 / (1 + |ρ|)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp]
          congr 1
          field_simp [h1r.ne']
  calc |rectNoiseCorr ρ A B - rectUnifProd A B|
      ≤ Real.sqrt ((𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^
            (2 / (1 + |ρ|)) -
            (𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ 2) *
          Real.sqrt ((𝔼 x, (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^
            (2 / (1 + |ρ|)) -
            (𝔼 x, (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ 2) :=
        abs_rectNoiseCorr_sub_rectUnifProd_le_abs hρ A B
    _ ≤ (𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ (1 / (1 + |ρ|)) *
          (𝔼 x, (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x) ^ (1 / (1 + |ρ|)) :=
        mul_le_mul (hsqrt_pow _ (expect_indicator_nonneg A))
          (hsqrt_pow _ (expect_indicator_nonneg B))
          (Real.sqrt_nonneg _) (Real.rpow_nonneg (expect_indicator_nonneg A) _)
    _ = rectUnifProd A B ^ (1 / (1 + |ρ|)) :=
        (Real.mul_rpow (expect_indicator_nonneg A) (expect_indicator_nonneg B)).symm

/-! ### Rectangle-partition noise-correlation bound -/

/-- Sum of `rectNoiseCorr` over any subfamily of pairwise-disjoint rectangles lies in `[0, 1]`. -/
private theorem sum_rectNoiseCorr_mem_Icc_of_pairwise_disjoint {L : ℕ}
    {A B : Fin L → Finset (ι → Bool)}
    (hdisj : Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j))
    (S : Finset (Fin L)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) ∈ Set.Icc (0 : ℝ) 1 := by
  have hpt (x y : ι → Bool) :
      0 ≤ ∑ j ∈ S, (A j : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x *
          (B j : Set (ι → Bool)).indicator 1 y ∧
        ∑ j ∈ S, (A j : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x *
          (B j : Set (ι → Bool)).indicator 1 y ≤ 1 := by
    have hnn : 0 ≤ ∑ j ∈ S, (A j : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x *
        (B j : Set (ι → Bool)).indicator 1 y :=
      Finset.sum_nonneg fun j _ => mul_nonneg
        (Set.indicator_nonneg (fun _ _ => zero_le_one) x)
        (Set.indicator_nonneg (fun _ _ => zero_le_one) y)
    refine ⟨hnn, ?_⟩
    by_cases hex : ∃ j ∈ S, x ∈ A j ∧ y ∈ B j
    · obtain ⟨j₀, hj₀S, hx₀, hy₀⟩ := hex
      have huniq : ∀ j ∈ S, j ≠ j₀ →
          (A j : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x *
            (B j : Set (ι → Bool)).indicator 1 y = 0 := fun j _ hne => by
        by_cases hx : x ∈ A j
        · have hy : y ∉ B j := fun hy => Finset.disjoint_left.mp (hdisj hne)
            (show (x, y) ∈ A j ×ˢ B j from Finset.mem_product.mpr ⟨hx, hy⟩)
            (show (x, y) ∈ A j₀ ×ˢ B j₀ from Finset.mem_product.mpr ⟨hx₀, hy₀⟩)
          simp only [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hy), mul_zero]
        · simp only [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx), zero_mul]
      rw [Finset.sum_eq_single j₀ huniq (fun h => (h hj₀S).elim)]
      simp only [Set.indicator_of_mem (Finset.mem_coe.mpr hx₀),
        Set.indicator_of_mem (Finset.mem_coe.mpr hy₀), Pi.one_apply, mul_one, le_rfl]
    · push Not at hex
      have hzero : ∑ j ∈ S, (A j : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x *
          (B j : Set (ι → Bool)).indicator 1 y = 0 := Finset.sum_eq_zero fun j hj => by
        by_cases hx : x ∈ A j
        · simp only [Set.indicator_of_notMem (Finset.mem_coe.not.mpr (hex j hj hx)), mul_zero]
        · simp only [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx), zero_mul]
      linarith
  have heq : ∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) =
      𝔼 x, noiseOp ρ (fun y => ∑ j ∈ S,
        (A j : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x *
          (B j : Set (ι → Bool)).indicator 1 y) x := by
    simp only [rectNoiseCorr]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun x _ => ?_
    simp_rw [← noiseOp_const_mul]
    exact (bernoulliAverage_sum S ((1 - ρ) / 2) _).symm
  rw [heq]
  refine ⟨expect_nonneg fun x _ => noiseOp_nonneg hρ.1 hρ.2 (fun y => (hpt x y).1) x,
    expect_le univ_nonempty fun x _ => ?_⟩
  simpa only [noiseOp, bernoulliAverage_const] using bernoulliAverage_mono (p := (1 - ρ) / 2)
    (by linarith [hρ.2]) (by linarith [hρ.1]) (g := fun _ => 1) fun P => (hpt x (x + P)).2

/-- Sum of `rectUnifProd` over any subfamily of pairwise-disjoint rectangles lies in `[0, 1]`. -/
private theorem sum_rectUnifProd_mem_Icc_of_pairwise_disjoint {L : ℕ}
    {A B : Fin L → Finset (ι → Bool)}
    (hdisj : Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j))
    (S : Finset (Fin L)) :
    ∑ j ∈ S, rectUnifProd (A j) (B j) ∈ Set.Icc (0 : ℝ) 1 := by
  simpa only [rectNoiseCorr_zero] using
    sum_rectNoiseCorr_mem_Icc_of_pairwise_disjoint hdisj S (ρ := 0) ⟨by norm_num, by norm_num⟩

/-- Elementary upper bound `Real.negMulLog W ≤ 1` for `W ∈ [0, 1]`. -/
private theorem negMulLog_le_one {W : ℝ} (hW0 : 0 ≤ W) (hW1 : W ≤ 1) :
    Real.negMulLog W ≤ 1 := by
  rcases eq_or_lt_of_le hW0 with rfl | hWpos
  · simp only [Real.negMulLog_zero, zero_le_one]
  · have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hWpos)
    rw [Real.log_inv] at hlog
    rw [Real.negMulLog, neg_mul, ← mul_neg]
    have hmul := mul_le_mul_of_nonneg_left hlog hWpos.le
    rw [mul_sub, mul_inv_cancel₀ hWpos.ne', mul_one] at hmul
    linarith

/-- Entropy-sum bound via Jensen on concave `Real.negMulLog`:
for `S.card ≤ 2 ^ d` and nonnegative weights `w` with `∑ j ∈ S, w j ≤ 1`,
`∑ j ∈ S, Real.negMulLog (w j) ≤ d + 1`. -/
theorem sum_negMulLog_le_of_sum_le_one {α : Type*} (S : Finset α) {d : ℕ}
    (hcard : S.card ≤ 2 ^ d) {w : α → ℝ} (hw0 : ∀ j ∈ S, 0 ≤ w j)
    (hwsum : ∑ j ∈ S, w j ≤ 1) :
    ∑ j ∈ S, Real.negMulLog (w j) ≤ (d : ℝ) + 1 := by
  by_cases hS : S.Nonempty
  · set k : ℝ := (S.card : ℝ)
    have hkpos : 0 < k := Nat.cast_pos.mpr hS.card_pos
    set W : ℝ := ∑ j ∈ S, w j
    have hW0 : 0 ≤ W := Finset.sum_nonneg hw0
    have hjensen := Real.concaveOn_negMulLog.le_map_sum
      (t := S) (w := fun _ => k⁻¹) (p := w)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hkpos.ne'])
      (fun j hj => hw0 j hj)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have hmul : ∑ j ∈ S, Real.negMulLog (w j) ≤ k * Real.negMulLog (k⁻¹ * W) := by
      have h := mul_le_mul_of_nonneg_left hjensen hkpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hkpos.ne', one_mul] at h
    have hexpand : k * Real.negMulLog (k⁻¹ * W) = Real.negMulLog W + W * Real.log k := by
      rw [Real.negMulLog_mul, Real.negMulLog, Real.log_inv]
      field_simp [hkpos.ne']
      ring
    have hk_le : k ≤ (2 : ℝ) ^ d := by
      change (S.card : ℝ) ≤ (2 : ℝ) ^ d
      exact_mod_cast hcard
    have hlogk : Real.log k ≤ (d : ℝ) := by
      calc Real.log k ≤ Real.log ((2 : ℝ) ^ d) := Real.log_le_log hkpos hk_le
        _ = (d : ℝ) * Real.log 2 := Real.log_pow 2 d
        _ ≤ (d : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg d)
        _ = (d : ℝ) := mul_one _
    have hWlogk : W * Real.log k ≤ (d : ℝ) :=
      (mul_le_mul_of_nonneg_left hlogk hW0).trans
        ((mul_le_mul_of_nonneg_right hwsum (Nat.cast_nonneg d)).trans_eq (one_mul _))
    linarith [hmul, hexpand, negMulLog_le_one hW0 hwsum]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
    positivity

/-- Log-power difference bound for a density `x ∈ [(r / 2^d)^2, 1]` under `r * (d + 1) ≤ 1 / 16`. -/
private theorem rpow_sub_sq_le_four_mul {r x : ℝ} {d : ℕ}
    (hr0 : 0 < r) (hrd : r * ((d : ℝ) + 1) ≤ 1 / 16)
    (hx_lo : (r / (2 : ℝ) ^ d) ^ 2 ≤ x) (hx_hi : x ≤ 1) :
    x ^ (2 / (1 + r)) - x ^ 2 ≤ 4 * r * x ^ 2 * Real.log x⁻¹ := by
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have h1r : 0 < 1 + r := by linarith
  have hfrac : 2 * r / (1 + r) ≤ 2 * r := div_le_self (by positivity) (by linarith)
  set u : ℝ := (2 * r / (1 + r)) * Real.log x⁻¹
  have hlog0 : 0 ≤ Real.log x⁻¹ := Real.log_nonneg ((one_le_inv₀ hxpos).mpr hx_hi)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) hlog0
  have hlog_le : Real.log x⁻¹ ≤ 2 * ((d : ℝ) * Real.log 2 + Real.log r⁻¹) := by
    have h1 : Real.log x⁻¹ ≤ Real.log (((2 : ℝ) ^ d / r) ^ 2) :=
      Real.log_le_log (inv_pos.mpr hxpos) <| by
        rw [inv_le_comm₀ hxpos (by positivity), ← inv_pow, inv_div]
        exact hx_lo
    rwa [Real.log_pow, Real.log_div (by positivity) hr0.ne', Real.log_pow, sub_eq_add_neg,
      ← Real.log_inv, Nat.cast_ofNat] at h1
  have hr_log : r * Real.log r⁻¹ ≤ r * (3 * Real.log 2 - 1) + 1 / 8 := by
    have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (8 * r)⁻¹ by positivity)
    rw [Real.log_inv, Real.log_mul (by norm_num) hr0.ne',
      show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at hle
    have hcancel : r * (8 * r)⁻¹ = 1 / 8 := by field_simp [hr0.ne']
    nlinarith [Real.log_inv r, mul_le_mul_of_nonneg_left hle hr0.le]
  have hu1 : u ≤ 1 := by
    have h1 : u ≤ 2 * r * (2 * ((d : ℝ) * Real.log 2 + Real.log r⁻¹)) :=
      (mul_le_mul_of_nonneg_right hfrac hlog0).trans
        (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    nlinarith [h1, hr_log, Real.log_two_lt_d9, Real.log_pos (by norm_num : (1 : ℝ) < 2),
      hrd, hr0, Nat.cast_nonneg (α := ℝ) d]
  have hrpow : x ^ (2 / (1 + r)) = x ^ 2 * Real.exp u := by
    rw [Real.rpow_def_of_pos hxpos, ← Real.rpow_natCast x 2, Real.rpow_def_of_pos hxpos,
      ← Real.exp_add]
    congr 1
    simp only [u, Real.log_inv, Nat.cast_ofNat]
    field_simp [h1r.ne']
    ring
  have hexp_le : Real.exp u - 1 ≤ 2 * u := by
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (abs_le.mpr ⟨by linarith, hu1⟩))).2
    nlinarith
  have h2u : 2 * u ≤ 4 * r * Real.log x⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_right hfrac hlog0]
  nlinarith [hrpow, hexp_le, h2u, sq_nonneg x]

/-- Entropy-weighted deviation bound for a large rectangle
(`rectUnifProd A B ≥ (|ρ| / 2^d)^2`) under `|ρ| * (d + 1) ≤ 1 / 16`. -/
theorem rectNoiseCorr_dev_le_negMulLog {ρ : ℝ} {d : ℕ}
    (hρd : |ρ| * ((d : ℝ) + 1) ≤ 1 / 16)
    (A B : Finset (ι → Bool))
    (hlarge : (|ρ| / (2 : ℝ) ^ d) ^ 2 ≤ rectUnifProd A B) :
    |rectNoiseCorr ρ A B - rectUnifProd A B| ≤
      2 * |ρ| * Real.negMulLog (rectUnifProd A B) := by
  rcases eq_or_lt_of_le (abs_nonneg ρ) with h0 | hρ0
  · have hρz : ρ = 0 := abs_eq_zero.mp h0.symm
    subst hρz
    simp only [rectNoiseCorr_zero, sub_self, abs_zero, mul_zero, zero_mul, le_rfl]
  set r := |ρ|
  set p := 𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x
  set q := 𝔼 x, (B : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x
  have hp0 : 0 ≤ p := expect_indicator_nonneg A
  have hp1 : p ≤ 1 := expect_indicator_le_one A
  have hq0 : 0 ≤ q := expect_indicator_nonneg B
  have hq1 : q ≤ 1 := expect_indicator_le_one B
  have hr1 : r ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hp_lo : (r / (2 : ℝ) ^ d) ^ 2 ≤ p := hlarge.trans (mul_le_of_le_one_right hp0 hq1)
  have hq_lo : (r / (2 : ℝ) ^ d) ^ 2 ≤ q := hlarge.trans (mul_le_of_le_one_left hq0 hp1)
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_lo
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_lo
  have hlp : 0 ≤ Real.log p⁻¹ := Real.log_nonneg ((one_le_inv₀ hp_pos).mpr hp1)
  have hlq : 0 ≤ Real.log q⁻¹ := Real.log_nonneg ((one_le_inv₀ hq_pos).mpr hq1)
  have hsqrt_side (x : ℝ) (hx0 : 0 ≤ x) (hx_lo : (r / (2 : ℝ) ^ d) ^ 2 ≤ x) (hx_hi : x ≤ 1) :
      Real.sqrt (x ^ (2 / (1 + r)) - x ^ 2) ≤
        Real.sqrt (4 * r) * x * Real.sqrt (Real.log x⁻¹) := by
    calc Real.sqrt (x ^ (2 / (1 + r)) - x ^ 2)
        ≤ Real.sqrt ((4 * r * x ^ 2) * Real.log x⁻¹) :=
          Real.sqrt_le_sqrt (rpow_sub_sq_le_four_mul hρ0 hρd hx_lo hx_hi)
      _ = Real.sqrt (4 * r) * x * Real.sqrt (Real.log x⁻¹) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hx0]
  have hamgm : 2 * (Real.sqrt (Real.log p⁻¹) * Real.sqrt (Real.log q⁻¹)) ≤
      Real.log p⁻¹ + Real.log q⁻¹ := by
    have hsq := sq_nonneg (Real.sqrt (Real.log p⁻¹) - Real.sqrt (Real.log q⁻¹))
    rw [sub_sq, Real.sq_sqrt hlp, Real.sq_sqrt hlq] at hsq
    linarith
  have hlog_prod : Real.log p⁻¹ + Real.log q⁻¹ = -Real.log (p * q) := by
    rw [Real.log_inv, Real.log_inv, Real.log_mul hp_pos.ne' hq_pos.ne']
    ring
  calc |rectNoiseCorr ρ A B - rectUnifProd A B|
      ≤ Real.sqrt (p ^ (2 / (1 + r)) - p ^ 2) * Real.sqrt (q ^ (2 / (1 + r)) - q ^ 2) :=
        abs_rectNoiseCorr_sub_rectUnifProd_le_abs hr1 A B
    _ ≤ (Real.sqrt (4 * r) * p * Real.sqrt (Real.log p⁻¹)) *
          (Real.sqrt (4 * r) * q * Real.sqrt (Real.log q⁻¹)) :=
        mul_le_mul (hsqrt_side p hp0 hp_lo hp1) (hsqrt_side q hq0 hq_lo hq1)
          (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * r * (p * q) * (2 * (Real.sqrt (Real.log p⁻¹) * Real.sqrt (Real.log q⁻¹))) := by
        have h4 : Real.sqrt (4 * r) * Real.sqrt (4 * r) = 4 * r :=
          Real.mul_self_sqrt (by positivity)
        linear_combination (p * q) * (Real.sqrt (Real.log p⁻¹) * Real.sqrt (Real.log q⁻¹)) * h4
    _ ≤ 2 * r * (p * q) * (Real.log p⁻¹ + Real.log q⁻¹) :=
        mul_le_mul_of_nonneg_left hamgm (by positivity)
    _ = 2 * r * Real.negMulLog (rectUnifProd A B) := by
        rw [hlog_prod, Real.negMulLog, rectUnifProd]
        ring

/-- **Rectangle-Partition Noise-Correlation Bound**:
for any pairwise-disjoint family of `L ≤ 2 ^ d` rectangles `A_j × B_j`, any subfamily
`S : Finset (Fin L)`, and any `ρ ∈ [-1, 1]`,
`|∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)|`
is at most `16 * |ρ| * (d + 1)`. -/
theorem rectPartitionNoiseCorr_bound {L d : ℕ} (hL : L ≤ 2 ^ d)
    (A B : Fin L → Finset (ι → Bool))
    (hdisj : Pairwise fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j))
    (S : Finset (Fin L)) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1 : ℝ) 1) :
    |∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)| ≤
      16 * |ρ| * ((d : ℝ) + 1) := by
  set r := |ρ|
  have hr1 : r ≤ 1 := abs_le.mpr hρ
  by_cases hbig : 1 / 16 ≤ r * ((d : ℝ) + 1)
  · have h1 := sum_rectNoiseCorr_mem_Icc_of_pairwise_disjoint hdisj S hρ
    have h2 := sum_rectUnifProd_mem_Icc_of_pairwise_disjoint hdisj S
    have habs : |∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    linarith
  · push Not at hbig
    set τ : ℝ := (r / (2 : ℝ) ^ d) ^ 2
    set S_tiny := S.filter fun j => rectUnifProd (A j) (B j) < τ
    set S_large := S.filter fun j => ¬ (rectUnifProd (A j) (B j) < τ)
    have hsplit :
        ∑ j ∈ S, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| =
          (∑ j ∈ S_tiny, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)|) +
            ∑ j ∈ S_large, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| :=
      (Finset.sum_filter_add_sum_filter_not S (fun j => rectUnifProd (A j) (B j) < τ) _).symm
    have htiny :
        ∑ j ∈ S_tiny, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| ≤ r := by
      have hterm (j : Fin L) (hj : j ∈ S_tiny) :
          |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| ≤ r / (2 : ℝ) ^ d := by
        have hpq0 : 0 ≤ rectUnifProd (A j) (B j) :=
          mul_nonneg (expect_indicator_nonneg _) (expect_indicator_nonneg _)
        have hpq1 : rectUnifProd (A j) (B j) ≤ 1 :=
          (mul_le_mul (expect_indicator_le_one _) (expect_indicator_le_one _)
            (expect_indicator_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hexp : (1 / 2 : ℝ) ≤ 1 / (1 + r) := by
          rw [one_div, one_div]
          exact inv_anti₀ (by linarith [abs_nonneg ρ]) (by linarith)
        calc |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)|
            ≤ rectUnifProd (A j) (B j) ^ (1 / (1 + r)) := rectNoiseCorr_dev_le_rpow hr1 (A j) (B j)
          _ ≤ rectUnifProd (A j) (B j) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge' hpq0 hpq1 (by norm_num) hexp
          _ = Real.sqrt (rectUnifProd (A j) (B j)) := (Real.sqrt_eq_rpow _).symm
          _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt (Finset.mem_filter.mp hj).2.le
          _ = r / (2 : ℝ) ^ d := Real.sqrt_sq (by positivity)
      have hcard_tiny : (S_tiny.card : ℝ) ≤ (2 : ℝ) ^ d := by
        have hc : S_tiny.card ≤ 2 ^ d :=
          (Finset.card_le_univ S_tiny).trans (by simpa only [Fintype.card_fin] using hL)
        exact_mod_cast hc
      calc ∑ j ∈ S_tiny, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)|
          ≤ ∑ _j ∈ S_tiny, (r / (2 : ℝ) ^ d) := Finset.sum_le_sum hterm
        _ = (S_tiny.card : ℝ) * (r / (2 : ℝ) ^ d) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ d * (r / (2 : ℝ) ^ d) := mul_le_mul_of_nonneg_right hcard_tiny (by positivity)
        _ = r := mul_div_cancel₀ r (by positivity)
    have hlarge :
        ∑ j ∈ S_large, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| ≤
          2 * r * ((d : ℝ) + 1) := by
      have hcard_large : S_large.card ≤ 2 ^ d :=
        (Finset.card_le_univ S_large).trans (by simpa only [Fintype.card_fin] using hL)
      have hsum_le_one : ∑ j ∈ S_large, rectUnifProd (A j) (B j) ≤ 1 :=
        (sum_rectUnifProd_mem_Icc_of_pairwise_disjoint hdisj S_large).2
      calc ∑ j ∈ S_large, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)|
          ≤ ∑ j ∈ S_large, 2 * r * Real.negMulLog (rectUnifProd (A j) (B j)) :=
            Finset.sum_le_sum fun j hj =>
              rectNoiseCorr_dev_le_negMulLog hbig.le (A j) (B j)
                (not_lt.mp (Finset.mem_filter.mp hj).2)
        _ = 2 * r * ∑ j ∈ S_large, Real.negMulLog (rectUnifProd (A j) (B j)) := by
            rw [← Finset.mul_sum]
        _ ≤ 2 * r * ((d : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left
              (sum_negMulLog_le_of_sum_le_one S_large hcard_large
                (fun j _ => mul_nonneg (expect_indicator_nonneg _) (expect_indicator_nonneg _))
                hsum_le_one)
              (by positivity)
    have htri :
        |∑ j ∈ S, rectNoiseCorr ρ (A j) (B j) - ∑ j ∈ S, rectUnifProd (A j) (B j)| ≤
          ∑ j ∈ S, |rectNoiseCorr ρ (A j) (B j) - rectUnifProd (A j) (B j)| := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    nlinarith [htri, hsplit, htiny, hlarge, abs_nonneg ρ, Nat.cast_nonneg (α := ℝ) d]

end Definitions

/-! ### Inline non-vacuity and boundary witnesses -/

section Witnesses

open scoped Cslib.BooleanAnalysis.NoiseRectangle

private def halfZero : Finset (Fin 2 → Bool) :=
  Finset.univ.filter fun x => x 0 = false

private def halfOne : Finset (Fin 2 → Bool) :=
  Finset.univ.filter fun x => x 0 = true

private def partA : Fin 4 → Finset (Fin 2 → Bool)
  | ⟨0, _⟩ => halfZero
  | ⟨1, _⟩ => halfZero
  | ⟨2, _⟩ => halfOne
  | ⟨3, _⟩ => halfOne

private def partB : Fin 4 → Finset (Fin 2 → Bool)
  | ⟨0, _⟩ => halfZero
  | ⟨1, _⟩ => halfOne
  | ⟨2, _⟩ => halfZero
  | ⟨3, _⟩ => halfOne

private theorem expect_halfZero :
    (𝔼 x : Fin 2 → Bool, (halfZero : Set (Fin 2 → Bool)).indicator (1 : (Fin 2 → Bool) → ℝ) x) =
      1 / 2 := by
  have hcard : (halfZero.card : ℝ) = 2 := by
    rw [show halfZero.card = 2 by decide]
    norm_num
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum :
      ∑ x : Fin 2 → Bool,
        (halfZero : Set (Fin 2 → Bool)).indicator (1 : (Fin 2 → Bool) → ℝ) x =
        (halfZero.card : ℝ) := by
    calc ∑ x : Fin 2 → Bool,
          (halfZero : Set (Fin 2 → Bool)).indicator (1 : (Fin 2 → Bool) → ℝ) x
        = ∑ x : Fin 2 → Bool, if x ∈ halfZero then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x _ => by
            by_cases hx : x ∈ halfZero
            · simp only [Set.indicator_of_mem (Finset.mem_coe.mpr hx), Pi.one_apply, hx, ite_true]
            · simp only [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx), hx, ite_false]
      _ = (halfZero.card : ℝ) := by
          simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, hcard]
  norm_num

private theorem rectNoiseCorr_halfZero (ρ : ℝ) :
    rectNoiseCorr ρ halfZero halfZero = (1 + ρ) / 4 := by
  have hf : (halfZero : Set (Fin 2 → Bool)).indicator (1 : (Fin 2 → Bool) → ℝ) =
      fun x => (1 / 2 : ℝ) * chi ℝ ∅ x + (1 / 2 : ℝ) * chi ℝ {0} x := by
    funext x
    rw [chi_empty, chi_singleton]
    by_cases hx : x 0 = false
    · have hm : x ∈ (halfZero : Set (Fin 2 → Bool)) := by simp [halfZero, hx]
      simp only [Set.indicator_of_mem hm, Pi.one_apply, hx, signVal]
      norm_num
    · have hm : x ∉ (halfZero : Set (Fin 2 → Bool)) := by simp [halfZero, hx]
      have ht : x 0 = true := by cases h : x 0 <;> simp_all
      simp only [Set.indicator_of_notMem hm, ht, signVal]
      norm_num
  have hcoeff (S : Finset (Fin 2)) :
      fourierCoeff ((halfZero : Set (Fin 2 → Bool)).indicator 1) S =
        if S = ∅ then (1 / 2 : ℝ) else if S = {0} then 1 / 2 else 0 := by
    rw [hf, fourierCoeff_add, fourierCoeff_const_mul, fourierCoeff_const_mul,
      fourierCoeff_chi, fourierCoeff_chi]
    by_cases h1 : S = ∅
    · subst h1
      simp only [ite_true, show ({0} : Finset (Fin 2)) ≠ ∅ by decide, ite_false,
        mul_one, mul_zero, add_zero]
    · by_cases h2 : S = {0}
      · subst h2
        simp only [h1, show (∅ : Finset (Fin 2)) ≠ {0} by decide, ite_false, ite_true,
          mul_zero, mul_one, zero_add]
      · simp only [h1, h2, eq_comm, ite_false, mul_zero, add_zero]
  rw [rectNoiseCorr, expect_mul_noiseOp_eq_sum]
  have hsum :
      ∑ S : Finset (Fin 2), ρ ^ #S * (fourierCoeff ((halfZero : Set _).indicator 1) S *
          fourierCoeff ((halfZero : Set _).indicator 1) S) =
        ∑ S ∈ ({∅, ({0} : Finset (Fin 2))} : Finset (Finset (Fin 2))),
          ρ ^ #S * (fourierCoeff ((halfZero : Set _).indicator 1) S *
            fourierCoeff ((halfZero : Set _).indicator 1) S) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hS
    rw [hcoeff S, ite_eq_right hS.1, ite_eq_right hS.2, mul_zero, mul_zero]
  rw [hsum, Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {0})]
  simp only [hcoeff, ite_true, show ({0} : Finset (Fin 2)) ≠ ∅ by decide, ite_false,
    Finset.card_empty, Finset.card_singleton, pow_zero, pow_one]
  ring

private theorem pairwise_disjoint_part :
    Pairwise fun i j : Fin 4 => Disjoint (partA i ×ˢ partB i) (partA j ×ˢ partB j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij <;>
    simp only [partA, partB, Finset.disjoint_left, Finset.mem_product, halfZero, halfOne,
      Finset.mem_filter, Finset.mem_univ, true_and] <;>
    intro p hp1 hp2 <;>
    first
    | exact Bool.false_ne_true (hp1.1.symm.trans hp2.1)
    | exact Bool.false_ne_true (hp2.1.symm.trans hp1.1)
    | exact Bool.false_ne_true (hp1.2.symm.trans hp2.2)
    | exact Bool.false_ne_true (hp2.2.symm.trans hp1.2)

/-- Non-vacuity witness on `halfZero × halfZero`: exact values at `ρ = ±1/2`, independent-mask
identity, hypercontractive deviation, entropy-weighted bound at `ρ = 1/64` and `ρ = 0`, and the
nontrivial `< 1` partition bound (`3 / 4 < 1`) at `d = 2, ρ = ±1/64`. -/
private example :
    rectNoiseCorr (1 / 2) halfZero halfZero = 3 / 8 ∧
    rectNoiseCorr (-1 / 2) halfZero halfZero = 1 / 8 ∧
    rectUnifProd halfZero halfZero = 1 / 4 ∧
    |rectNoiseCorr (1 / 64) halfZero halfZero - rectUnifProd halfZero halfZero| ≤
      2 * |(1 / 64 : ℝ)| * Real.negMulLog (rectUnifProd halfZero halfZero) ∧
    |rectNoiseCorr 0 halfZero halfZero - rectUnifProd halfZero halfZero| ≤
      2 * |(0 : ℝ)| * Real.negMulLog (rectUnifProd halfZero halfZero) ∧
    |∑ j ∈ ({0, 3} : Finset (Fin 4)), rectNoiseCorr (1 / 64) (partA j) (partB j) -
      ∑ j ∈ ({0, 3} : Finset (Fin 4)), rectUnifProd (partA j) (partB j)| ≤ 3 / 4 ∧
    |∑ j ∈ ({0, 3} : Finset (Fin 4)), rectNoiseCorr (-1 / 64) (partA j) (partB j) -
      ∑ j ∈ ({0, 3} : Finset (Fin 4)), rectUnifProd (partA j) (partB j)| ≤ 3 / 4 := by
  have hunif : rectUnifProd halfZero halfZero = 1 / 4 := by
    rw [rectUnifProd, expect_halfZero]
    norm_num
  have hpos64 :
      |∑ j ∈ ({0, 3} : Finset (Fin 4)), rectNoiseCorr (1 / 64) (partA j) (partB j) -
        ∑ j ∈ ({0, 3} : Finset (Fin 4)), rectUnifProd (partA j) (partB j)| ≤ 3 / 4 := by
    have h := rectPartitionNoiseCorr_bound (L := 4) (d := 2) (ρ := (1 / 64 : ℝ))
      (by decide) partA partB pairwise_disjoint_part {0, 3} ⟨by norm_num, by norm_num⟩
    have hrhs : 16 * |(1 / 64 : ℝ)| * ((2 : ℕ) + 1 : ℝ) = 3 / 4 := by norm_num
    exact hrhs ▸ h
  have hneg64 :
      |∑ j ∈ ({0, 3} : Finset (Fin 4)), rectNoiseCorr (-1 / 64) (partA j) (partB j) -
        ∑ j ∈ ({0, 3} : Finset (Fin 4)), rectUnifProd (partA j) (partB j)| ≤ 3 / 4 := by
    have h := rectPartitionNoiseCorr_bound (L := 4) (d := 2) (ρ := (-1 / 64 : ℝ))
      (by decide) partA partB pairwise_disjoint_part {0, 3} ⟨by norm_num, by norm_num⟩
    have hrhs : 16 * |(-1 / 64 : ℝ)| * ((2 : ℕ) + 1 : ℝ) = 3 / 4 := by norm_num
    exact hrhs ▸ h
  refine ⟨by rw [rectNoiseCorr_halfZero]; norm_num, by rw [rectNoiseCorr_halfZero]; norm_num,
    hunif,
    rectNoiseCorr_dev_le_negMulLog (ρ := (1 / 64 : ℝ)) (d := 2) (by norm_num) halfZero halfZero
      (by rw [hunif]; norm_num),
    rectNoiseCorr_dev_le_negMulLog (ρ := (0 : ℝ)) (d := 2) (by norm_num) halfZero halfZero
      (by rw [hunif]; norm_num),
    hpos64, hneg64⟩

/-- Boundary witness checking symmetry, empty/full cubes, and `ρ = 0, 1` specializations via
`simp` and `scoped grind`. -/
private example {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (A B : Finset (ι → Bool)) :
    rectNoiseCorr ρ A B = rectNoiseCorr ρ B A ∧
    rectNoiseCorr 0 A B = rectUnifProd B A ∧
    rectNoiseCorr ρ ∅ B = 0 ∧
    rectNoiseCorr ρ A Finset.univ =
      𝔼 x, (A : Set (ι → Bool)).indicator (1 : (ι → Bool) → ℝ) x := by
  refine ⟨by grind, by grind, by simp, by simp⟩

end Witnesses

end Cslib.BooleanAnalysis.NoiseRectangle
