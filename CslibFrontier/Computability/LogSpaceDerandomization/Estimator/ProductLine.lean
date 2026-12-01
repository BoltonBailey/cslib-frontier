/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.RowStep
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Payment
import CslibFrontier.Computability.LogSpaceDerandomization.ProductError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Products of tables

A line of a raw row may be the product of a narrow table, from the source to a midpoint of rate
`rate l`, and a bin table from the midpoint. The sum ranges over the retained midpoints. Its root
distance is bounded by those of the factors, the second one at the broader source of the midpoint.

## Main definitions

* `productTable`: the product.

## Main results

* `productTable_mem`: the range and the support of a product.
* `rootDistPow_productTable_le_pow`: the error of a product.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Lemma 7.3 (preprint, not peer reviewed).
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Finset Cslib Cslib.LogSpaceEstimation NormalizedMoments
open scoped BigOperators

variable {P J : ℕ} [Fact P.Prime]

/-- The factor of the midpoints of exponent `l`. -/
@[expose] noncomputable def midScale (P l : ℕ) : ℝ := rate l / gridMass P l

theorem midScale_mem (l : ℕ) : midScale P l ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (rate_pos l).le (gridMass_pos l).le,
    div_le_one_of_le₀ (rate_le_gridMass l) (gridMass_pos l).le⟩

open Classical in
/-- The product of the tables `F` and `B` over the midpoints retained by `Z`. -/
@[expose] noncomputable def productTable (l : ℕ) (Z : Environment P J → ZMod P → Prop)
    (F B : Environment P J → ZMod P → ZMod P → ℝ) (σ : Environment P J) (x y : ZMod P) : ℝ :=
  midScale P l * ∑ z ∈ ({z | Z σ z} : Finset (ZMod P)), F σ x z * B σ z y

section Range

variable {l K : ℕ} {Z : Environment P J → ZMod P → Prop}
  {F B : Environment P J → ZMod P → ZMod P → ℝ} {C C' : ℝ}

open Classical in
/-- A product is bounded if the rows of the first factor are sparse. -/
theorem productTable_mem (hF : ∀ σ x z, F σ x z ∈ Set.Icc 0 C)
    (hB : ∀ σ z y, B σ z y ∈ Set.Icc 0 C')
    (hrow : ∀ σ x, #{z ∈ ({z | Z σ z} : Finset (ZMod P)) | F σ x z ≠ 0} ≤ K)
    (σ : Environment P J) (x y : ZMod P) :
    productTable l Z F B σ x y ∈ Set.Icc 0 (K * (C * C')) := by
  have hC : 0 ≤ C := (hF σ x y).1.trans (hF σ x y).2
  have hC' : 0 ≤ C' := (hB σ x y).1.trans (hB σ x y).2
  have hsum0 : 0 ≤ ∑ z ∈ ({z | Z σ z} : Finset (ZMod P)), F σ x z * B σ z y :=
    sum_nonneg fun z _ => mul_nonneg (hF σ x z).1 (hB σ z y).1
  obtain ⟨h0, h1⟩ := midScale_mem (P := P) l
  refine ⟨mul_nonneg h0 hsum0, (mul_le_of_le_one_left hsum0 h1).trans ?_⟩
  calc ∑ z ∈ ({z | Z σ z} : Finset (ZMod P)), F σ x z * B σ z y
      = ∑ z ∈ ({z | Z σ z} : Finset (ZMod P)) with F σ x z ≠ 0, F σ x z * B σ z y := by
        refine (sum_filter_of_ne fun z _ h => ?_).symm
        exact left_ne_zero_of_mul h
    _ ≤ ∑ _z ∈ ({z | Z σ z} : Finset (ZMod P)) with F σ x _z ≠ 0, C * C' :=
        sum_le_sum fun z _ => mul_le_mul (hF σ x z).2 (hB σ z y).2 (hB σ z y).1 hC
    _ ≤ K * (C * C') := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrow σ x) (by positivity)

open Classical in
/-- A product vanishes where the second factor does. -/
theorem productTable_zero_off {Y : Environment P J → ZMod P → Prop}
    (hB : ∀ σ z y, ¬Y σ y → B σ z y = 0) (σ : Environment P J) (x y : ZMod P) (hy : ¬Y σ y) :
    productTable l Z F B σ x y = 0 := by
  simp [productTable, hB _ _ _ hy]

end Range

open Classical in
/-- **The error of a product.** The bounds `K` of the rows of the true second factor and `Kc` of the
columns of the computed first factor hold for every environment. -/
private theorem rootDistPow_productTable_le {l u K Kc : ℕ} {X Z Y : Environment P J → ZMod P → Prop}
    {N C C' E E' : ℝ} (hN : 0 < N) {F F' B B' : Environment P J → ZMod P → ZMod P → ℝ}
    (hF : ∀ σ x z, F σ x z ∈ Set.Icc 0 C) (hF' : ∀ σ x z, F' σ x z ∈ Set.Icc 0 C)
    (hB : ∀ σ z y, B σ z y ∈ Set.Icc 0 C') (hB' : ∀ σ z y, B' σ z y ∈ Set.Icc 0 C')
    (hrow : ∀ σ z, Z σ z → #{y ∈ ({y | Y σ y} : Finset (ZMod P)) | B σ z y ≠ 0} ≤ K)
    (hcol : ∀ σ z, Z σ z → #{x ∈ ({x | X σ x} : Finset (ZMod P)) | F' σ x z ≠ 0} ≤ Kc)
    (hdF : rootDistPow 4 N (rate u) X Z F F' ≤ E ^ 4)
    (hdB : rootDistPow 4 N (rate l) Z Y B B' ≤ E' ^ 4) :
    rootDistPow 4 N (rate u) X Y (productTable l Z F B) (productTable l Z F' B') ≤
      16384 * (C' * K * E ^ 4 + C * Kc * ((2 : ℝ) ^ ((u : ℝ) - l) * E') ^ 4) := by
  have hu := rate_pos u
  have hl := rate_pos l
  have hNu : 0 ≤ N * rate u := by positivity
  have hC : 0 ≤ C := (hF (Classical.arbitrary _) 0 0).1.trans (hF (Classical.arbitrary _) 0 0).2
  have hC' : 0 ≤ C' := (hB (Classical.arbitrary _) 0 0).1.trans (hB (Classical.arbitrary _) 0 0).2
  obtain ⟨h0, h1⟩ := midScale_mem (P := P) l
  have hprod := rootDistPow_mul_le (s := 4) (N := N) (u := rate u) (f := rate l) (X := X) (Y := Y)
    (Z := Z) (by decide) hN hu hl (fun σ x z => (hF σ x z).1) (fun σ x z => (hF' σ x z).1)
    (fun σ z y => (hB σ z y).1) (fun σ z y => (hB' σ z y).1) hC hC' (fun σ x z => (hF' σ x z).2)
    (fun σ z y => (hB σ z y).2) hrow hcol
  have hscale : rootDistPow 4 N (rate u) X Y (productTable l Z F B) (productTable l Z F' B') ≤
      1 * rootDistPow 4 N (rate u) X Y
        (fun σ x y => ∑ z ∈ ({z | Z σ z} : Finset (ZMod P)), F σ x z * B σ z y)
        (fun σ x y => ∑ z ∈ ({z | Z σ z} : Finset (ZMod P)), F' σ x z * B' σ z y) := by
    refine rowNormPow_le_mul hNu fun σ x y _ _ => ?_
    have hs (F B : Environment P J → ZMod P → ZMod P → ℝ) (hF : ∀ σ x z, 0 ≤ F σ x z)
        (hB : ∀ σ z y, 0 ≤ B σ z y) :
        0 ≤ ∑ z ∈ ({z | Z σ z} : Finset (ZMod P)), F σ x z * B σ z y :=
      sum_nonneg fun z _ => mul_nonneg (hF σ x z) (hB σ z y)
    simp only [productTable]
    rw [Real.mul_rpow h0 (hs F B (fun σ x z => (hF σ x z).1) fun σ z y => (hB σ z y).1),
      Real.mul_rpow h0 (hs F' B' (fun σ x z => (hF' σ x z).1) fun σ z y => (hB' σ z y).1),
      ← mul_sub, abs_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [abs_of_nonneg (Real.rpow_nonneg h0 _)]
    exact pow_le_one₀ (Real.rpow_nonneg h0 _) (Real.rpow_le_one h0 h1 (by positivity))
  rw [one_mul] at hscale
  refine hscale.trans (hprod.trans ?_)
  have hrate : rate l / rate u = ((2 : ℝ) ^ ((u : ℝ) - l)) ^ 4 := by
    rw [← rate_div_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hl.le hu.le)]
    norm_num
  rw [hrate]
  norm_num only [Nat.reduceSub, Nat.reduceMul, Nat.reducePow, Nat.cast_ofNat]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · exact mul_le_mul_of_nonneg_left hdF (by positivity)
  · rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hdB (by positivity)

open Classical in
/-- The error of a product, as a fourth power. -/
theorem rootDistPow_productTable_le_pow {l u K Kc : ℕ}
    {X Z Y : Environment P J → ZMod P → Prop} {N C C' E E' κ : ℝ} (hN : 0 < N) (hE : 0 ≤ E)
    (hE' : 0 ≤ E') (hκ₁ : 16384 * (C' * K) ≤ κ ^ 4) (hκ₂ : 16384 * (C * Kc) ≤ κ ^ 4)
    {F F' B B' : Environment P J → ZMod P → ZMod P → ℝ}
    (hF : ∀ σ x z, F σ x z ∈ Set.Icc 0 C) (hF' : ∀ σ x z, F' σ x z ∈ Set.Icc 0 C)
    (hB : ∀ σ z y, B σ z y ∈ Set.Icc 0 C') (hB' : ∀ σ z y, B' σ z y ∈ Set.Icc 0 C')
    (hrow : ∀ σ z, Z σ z → #{y ∈ ({y | Y σ y} : Finset (ZMod P)) | B σ z y ≠ 0} ≤ K)
    (hcol : ∀ σ z, Z σ z → #{x ∈ ({x | X σ x} : Finset (ZMod P)) | F' σ x z ≠ 0} ≤ Kc)
    (hdF : rootDistPow 4 N (rate u) X Z F F' ≤ E ^ 4)
    (hdB : rootDistPow 4 N (rate l) Z Y B B' ≤ E' ^ 4) :
    rootDistPow 4 N (rate u) X Y (productTable l Z F B) (productTable l Z F' B') ≤
      (κ * (E + (2 : ℝ) ^ ((u : ℝ) - l) * E')) ^ 4 := by
  refine (rootDistPow_productTable_le hN hF hF' hB hB' hrow hcol hdF hdB).trans ?_
  set q := (2 : ℝ) ^ ((u : ℝ) - l) * E'
  have hq : 0 ≤ q := by positivity
  have hpow : E ^ 4 + q ^ 4 ≤ (E + q) ^ 4 := by
    nlinarith [mul_nonneg hE hq, mul_nonneg (mul_nonneg hE hq) (sq_nonneg E),
      mul_nonneg (mul_nonneg hE hq) (sq_nonneg q), sq_nonneg (E * q)]
  calc _ = 16384 * (C' * K) * E ^ 4 + 16384 * (C * Kc) * q ^ 4 := by ring
    _ ≤ κ ^ 4 * E ^ 4 + κ ^ 4 * q ^ 4 := add_le_add
        (mul_le_mul_of_nonneg_right hκ₁ (by positivity))
        (mul_le_mul_of_nonneg_right hκ₂ (by positivity))
    _ ≤ _ := by
        rw [← mul_add, mul_pow κ]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)

end Matrix.HierarchyParams.H4RankEnvironment
