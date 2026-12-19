/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.KelleyMekaRoth.Core
public import CslibFrontier.Foundations.Analysis.Fourier.Product
public import CslibFrontier.Init

import CslibFrontier.Foundations.Algebra.Group.AddChar
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Characters, Fourier Analysis, Convolutions, and Balanced Indicators for Kelley–Meka Roth

Layer-A harmonic-analysis and normalized-indicator toolkit over `Vec n M = Fin n → ZMod M`:
additive characters (`char`), unnormalized Fourier sums (`fourier`), group/Bohr convolutions and
correlations (`convG`, `corrG`, `convPow`, `convB`, `corrB`), uniform measures (`indProb`),
normalized/balanced indicators (`normInd`, `balInd`), Parseval, `k`-fold Plancherel correlation,
regular Bohr correlation bounds, and smoothed Riesz weight properties.
-/

public section

namespace Cslib.Combinatorics.Additive.KelleyMeka

open Finset Real TorusBohr
open scoped BigOperators

section FourierOps

variable {n M : ℕ}

/-! ### Uniform Measures and Normalized / Balanced Indicators -/

/-- Uniform probability measure `μ_S(x) = 1_S(x) / |S|`. -/
@[expose] noncomputable def indProb (S : Finset (Vec n M)) (x : Vec n M) : ℝ :=
  if x ∈ S then 1 / (S.card : ℝ) else 0

/-- Density-normalized indicator `a_A(x) = (dens A B)⁻¹ * 1_A(x)`. -/
@[expose] noncomputable def normInd (A B : Finset (Vec n M)) (x : Vec n M) : ℝ :=
  (dens A B)⁻¹ * indSet A x

/-- Balanced indicator `f_{A,B}(x) = normInd A B x - 1_B(x)`. -/
@[expose] noncomputable def balInd (A B : Finset (Vec n M)) (x : Vec n M) : ℝ :=
  normInd A B x - indSet B x

/-- `normInd` decomposes as `indSet B + balInd`. -/
lemma normInd_eq_add_balInd (A B : Finset (Vec n M)) (x : Vec n M) :
    normInd A B x = indSet B x + balInd A B x := by
  dsimp only [balInd]
  ring

/-- Value of `indProb S x` when `x ∈ S`. -/
lemma indProb_of_mem {S : Finset (Vec n M)} {x : Vec n M} (hx : x ∈ S) :
    indProb S x = 1 / (S.card : ℝ) := by
  simp [indProb, hx]

/-- Value of `indProb S x` when `x ∉ S`. -/
lemma indProb_of_notMem {S : Finset (Vec n M)} {x : Vec n M} (hx : x ∉ S) :
    indProb S x = 0 := by
  simp [indProb, hx]

/-- `indProb` is pointwise nonnegative. -/
lemma indProb_nonneg (S : Finset (Vec n M)) (x : Vec n M) : 0 ≤ indProb S x := by
  dsimp only [indProb]
  split_ifs <;> positivity

/-- `normInd` is pointwise nonnegative. -/
lemma normInd_nonneg (A B : Finset (Vec n M)) (x : Vec n M) : 0 ≤ normInd A B x :=
  mul_nonneg (inv_nonneg.mpr (dens_nonneg A B)) (indSet_nonneg A x)

/-- Summing `indSet A v * f v` over a superset `B ⊇ A` restricts to `A`. -/
lemma sum_indSet_mul_subset {A B : Finset (Vec n M)} (hsub : A ⊆ B) (f : Vec n M → ℝ) :
    ∑ v ∈ B, indSet A v * f v = ∑ v ∈ A, f v := by
  rw [sum_congr rfl fun v _ => show indSet A v * f v = if v ∈ A then f v else 0 by
      dsimp only [indSet]
      split_ifs <;> ring,
    sum_ite, filter_mem_eq_inter, inter_eq_right.mpr hsub, sum_const_zero, add_zero]

/-- `avg B (indSet A) = dens A B` when `A ⊆ B`. -/
lemma avg_indSet_subset {A B : Finset (Vec n M)} (hsub : A ⊆ B) : avg B (indSet A) = dens A B := by
  rw [avg, show ∑ v ∈ B, indSet A v = (A.card : ℝ) by
      simpa only [mul_one, sum_const, nsmul_eq_mul] using
        sum_indSet_mul_subset hsub (fun _ => (1 : ℝ)),
    dens, one_div_mul_eq_div]

/-- Weighting an `avg` over `B` by `normInd A B` gives the `avg` over `A ⊆ B`. -/
lemma avg_mul_normInd {A B : Finset (Vec n M)} (hsub : A ⊆ B) (hA : A.Nonempty)
    (f : Vec n M → ℝ) : avg B (fun x => f x * normInd A B x) = avg A f := by
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hB_pos : (0 : ℝ) < (B.card : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le hA.card_pos (card_le_card hsub))
  rw [avg, avg, show ∑ x ∈ B, f x * normInd A B x = (dens A B)⁻¹ * ∑ x ∈ A, f x by
      rw [← sum_indSet_mul_subset hsub f, mul_sum]
      exact sum_congr rfl fun _ _ => by
        dsimp only [normInd]
        ring,
    dens]
  field_simp [hA_pos.ne', hB_pos.ne']

/-- `L^q` average norm bound `≤ √2` for a scaled indicator `α⁻¹ * indSet A (g x)`. -/
lemma lp_norm_scaled_indSet_le_sqrt_two {ι : Type*} {S : Finset ι} {A : Finset (Vec n M)}
    {g : ι → Vec n M} {α q : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hpq : (((2 * Nat.ceil (Real.logb 2 (2 / α)) : ℕ) : ℝ)).HolderConjugate q)
    (havg : avg S (fun x => indSet A (g x)) ≤ α) :
    (avg S fun x => (α⁻¹ * indSet A (g x)) ^ q) ^ (1 / q) ≤ Real.sqrt 2 := by
  have hq_pos : 0 < q := hpq.symm.pos
  have hsum_eq : avg S (fun x => (α⁻¹ * indSet A (g x)) ^ q) =
      (α⁻¹) ^ q * avg S (fun x => indSet A (g x)) := by
    rw [← avg_mul_left]
    refine avg_congr fun x _ => ?_
    rw [Real.mul_rpow (by positivity) (indSet_nonneg _ _)]
    congr 1
    dsimp only [indSet]
    split_ifs
    exacts [Real.one_rpow q, Real.zero_rpow hq_pos.ne']
  exact (Real.rpow_le_rpow
    (avg_nonneg fun _ _ => Real.rpow_nonneg (mul_nonneg (by positivity) (indSet_nonneg _ _)) q)
    (hsum_eq ▸ mul_le_mul_of_nonneg_left havg (by positivity))
    (by positivity : (0 : ℝ) ≤ 1 / q)).trans
    (rpow_inv_mul_holder hα_pos hpq ▸ (rpow_one_div_le_sqrt_two hα_pos hα_le1).right)

variable [NeZero M]

/-! ### Additive Characters and Character-Flatness Inequalities -/

/-- Additive character `χ_γ(x) = ZMod.stdAddChar (innerG γ x)` via `Cslib.Fourier.zmodPiChar`. -/
noncomputable abbrev char (γ x : Vec n M) : ℂ := Cslib.Fourier.zmodPiChar γ x

private lemma char_comm (γ x : Vec n M) : char γ x = char x γ := by
  simp only [char, Cslib.Fourier.zmodPiChar_apply]
  exact congrArg ZMod.stdAddChar (innerG_comm γ x)

/-- Character evaluation at `0` on the left is `1`. -/
@[simp]
lemma char_zero_left (x : Vec n M) : char 0 x = 1 := by
  rw [char_comm]
  exact (Cslib.Fourier.zmodPiChar x).map_zero_eq_one

/-- Multiplicativity of `char` in its right argument. -/
@[simp]
lemma char_add_right (γ x y : Vec n M) : char γ (x + y) = char γ x * char γ y :=
  (Cslib.Fourier.zmodPiChar γ).map_add_eq_mul x y

/-- Multiplicativity of `char` in its left argument. -/
@[simp]
lemma char_add_left (γ δ x : Vec n M) : char (γ + δ) x = char γ x * char δ x :=
  Cslib.Fourier.zmodPiChar_add_left γ δ x

/-- Negation on the left conjugates `char`. -/
@[simp]
lemma char_neg_left (γ x : Vec n M) : char (-γ) x = starRingEnd ℂ (char γ x) :=
  Cslib.Fourier.zmodPiChar_neg_left γ x

/-- Characters lie on the unit circle. -/
lemma norm_char (γ x : Vec n M) : ‖char γ x‖ = 1 := (Cslib.Fourier.zmodPiChar γ).norm_apply x

private lemma char_sum_right {ι : Type*} (s : Finset ι) (f : ι → Vec n M) (γ : Vec n M) :
    char γ (∑ i ∈ s, f i) = ∏ i ∈ s, char γ (f i) :=
  Cslib.ForMathlib.AddChar.map_sum_eq_prod (Cslib.Fourier.zmodPiChar γ) s f

/-- Character of a finite sum on the left equals the product of characters. -/
lemma char_sum_left {ι : Type*} (s : Finset ι) (f : ι → Vec n M) (x : Vec n M) :
    char (∑ i ∈ s, f i) x = ∏ i ∈ s, char (f i) x := by
  rw [char_comm, char_sum_right]
  exact prod_congr rfl fun _ _ => char_comm _ _

/-- Subadditivity of `γ ↦ ‖1 - char γ x‖`. -/
lemma norm_one_sub_char_add (γ₁ γ₂ x : Vec n M) :
    ‖1 - char (γ₁ + γ₂) x‖ ≤ ‖1 - char γ₁ x‖ + ‖1 - char γ₂ x‖ := by
  rw [char_add_left, show (1 : ℂ) - char γ₁ x * char γ₂ x =
      (1 - char γ₁ x) + char γ₁ x * (1 - char γ₂ x) by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul, norm_char, one_mul])

/-- Negation invariance `‖1 - char (-γ) x‖ = ‖1 - char γ x‖`. -/
lemma norm_one_sub_char_neg (γ x : Vec n M) : ‖1 - char (-γ) x‖ = ‖1 - char γ x‖ := by
  rw [char_neg_left, show (1 : ℂ) - starRingEnd ℂ (char γ x) =
      starRingEnd ℂ (1 - char γ x) by rw [map_sub, map_one], RCLike.norm_conj]

/-- Pointwise bound `‖1 - char γ x‖ ≤ 2 π * torusNorm (innerG γ x)`. -/
lemma norm_one_sub_char_le (γ x : Vec n M) :
    ‖1 - char γ x‖ ≤ 2 * Real.pi * torusNorm (innerG γ x) := by
  rw [char, Cslib.Fourier.zmodPiChar_apply]
  conv_lhs =>
    rw [show ∑ i, γ i * x i = innerG γ x from rfl, ← intCast_signedRep (innerG γ x),
      ZMod.stdAddChar_coe]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (signedRep (innerG γ x) : ℂ) / (M : ℂ) =
        Complex.I * ((2 * Real.pi * (signedRep (innerG γ x) : ℝ) / (M : ℝ) : ℝ) : ℂ) by
          push_cast
          ring,
    norm_sub_rev]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, torusNorm_eq_abs_signedRep, abs_div, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi),
    abs_of_pos (Nat.cast_pos.mpr (NeZero.pos M) : (0 : ℝ) < M)]
  ring_nf
  exact le_rfl

/-- Finite-sum subadditivity of `γ ↦ ‖1 - char γ x‖`. -/
lemma norm_one_sub_char_sum_le {ι : Type*} (S : Finset ι) (f : ι → Vec n M) (x : Vec n M) :
    ‖1 - char (∑ i ∈ S, f i) x‖ ≤ ∑ i ∈ S, ‖1 - char (f i) x‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (norm_one_sub_char_add (f a) (∑ i ∈ s, f i) x).trans (add_le_add le_rfl ih)

/-! ### Unnormalized Fourier Transform and Group Convolutions / Correlations -/

/-- Unnormalized Fourier sum `f̂(γ) = |G| · fourierCoeff f (zmodPiChar γ)`. -/
noncomputable def fourier (φ : Vec n M → ℝ) (γ : Vec n M) : ℂ :=
  ((M : ℂ) ^ n) * Cslib.Fourier.fourierCoeff (fun x => (φ x : ℂ)) (Cslib.Fourier.zmodPiChar γ)

/-- Additive group convolution `(φ *_G ψ)(x) = ∑_y φ(y) ψ(x - y)`. -/
@[expose] def convG (φ ψ : Vec n M → ℝ) (x : Vec n M) : ℝ := ∑ y : Vec n M, φ y * ψ (x - y)

/-- Additive group correlation `(φ ∘_G ψ)(z) = ∑_y φ(y + z) ψ(y)`. -/
@[expose] def corrG (φ ψ : Vec n M → ℝ) (z : Vec n M) : ℝ := ∑ y : Vec n M, φ (y + z) * ψ y

/-- Iterated group convolution power `μ^{*k}`. -/
def convPow (μ : Vec n M → ℝ) : ℕ → (Vec n M → ℝ)
  | 0 => fun x => if x = 0 then 1 else 0
  | k + 1 => convG (convPow μ k) μ

/-- Bohr-normalized correlation `(g ∘_B h)(z) = (1 / |B|) (g ∘_G h)(z)`. -/
@[expose] noncomputable def corrB (B : Finset (Vec n M)) (g h : Vec n M → ℝ) (z : Vec n M) : ℝ :=
  (1 / (B.card : ℝ)) * corrG g h z

/-- Bohr-normalized convolution `(g *_B h)(w) = (1 / |B|) (g *_G h)(w)`. -/
@[expose] noncomputable def convB (B : Finset (Vec n M)) (g h : Vec n M → ℝ) (w : Vec n M) : ℝ :=
  (1 / (B.card : ℝ)) * convG g h w

/-- `convG` is commutative. -/
lemma convG_comm (φ ψ : Vec n M → ℝ) (x : Vec n M) : convG φ ψ x = convG ψ φ x :=
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun y => by
    change φ y * ψ (x - y) = ψ (x - y) * φ (x - (x - y))
    rw [sub_sub_cancel, mul_comm]

/-- `convB` is commutative. -/
lemma convB_comm (B : Finset (Vec n M)) (f g : Vec n M → ℝ) (w : Vec n M) :
    convB B f g w = convB B g f w := by
  dsimp only [convB]
  rw [convG_comm]

/-- `convG` preserves pointwise nonnegativity. -/
lemma convG_nonneg {φ ψ : Vec n M → ℝ} (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x) (x : Vec n M) :
    0 ≤ convG φ ψ x := sum_nonneg fun y _ => mul_nonneg (hφ y) (hψ (x - y))

/-- `corrB` of `normInd` with itself is pointwise nonnegative. -/
lemma corrB_normInd_nonneg (B A : Finset (Vec n M)) (z : Vec n M) :
    0 ≤ corrB B (normInd A B) (normInd A B) z :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
    mul_nonneg (normInd_nonneg A B _) (normInd_nonneg A B _))

/-- `indProb S` sums to `1` over `Vec n M` when `S` is nonempty. -/
@[simp]
lemma sum_indProb {S : Finset (Vec n M)} (hS : S.Nonempty) : ∑ x : Vec n M, indProb S x = 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp only [indProb, sum_ite, filter_univ_mem, sum_const, nsmul_eq_mul, mul_zero, add_zero,
    mul_one_div_cancel hcard]

/-- Total mass of `normInd A B` equals `|B|` when `0 < dens A B`. -/
lemma sum_normInd {A B : Finset (Vec n M)} (hB : B.Nonempty) (hα : 0 < dens A B) :
    ∑ x : Vec n M, normInd A B x = (B.card : ℝ) := by
  dsimp only [normInd]
  rw [← mul_sum, sum_indSet, show (A.card : ℝ) = dens A B * (B.card : ℝ) by
      rw [dens, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hB.card_pos.ne')],
    ← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul]

/-- Total mass of `convG φ ψ` equals the product of total masses. -/
@[simp]
lemma sum_convG (φ ψ : Vec n M → ℝ) :
    ∑ x : Vec n M, convG φ ψ x = (∑ y : Vec n M, φ y) * (∑ z : Vec n M, ψ z) := by
  dsimp only [convG]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_sum]
  exact congrArg _ (Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl)

/-- Convolution with `indProb S` preserves `L^∞` bounds `|f| ≤ C`. -/
lemma abs_convG_indProb_le {S : Finset (Vec n M)} (hS : S.Nonempty) {f : Vec n M → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (x : Vec n M) : |convG f (indProb S) x| ≤ C := by
  rw [convG_comm, convG]
  exact ((abs_sum_le_sum_abs _ _).trans (sum_le_sum (g := fun y => indProb S y * C) fun y _ => by
    rw [abs_mul, abs_of_nonneg (indProb_nonneg S y)]
    exact mul_le_mul_of_nonneg_left (hf _) (indProb_nonneg S y))).trans_eq
    (by rw [← sum_mul, sum_indProb hS, one_mul])

/-- Fourier sum expansion of `fourier`. -/
lemma fourier_eq_sum (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier φ γ = ∑ x : Vec n M, (φ x : ℂ) * starRingEnd ℂ (char γ x) := by
  have hM : (M : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne M))
  rw [fourier, Cslib.Fourier.fourierCoeff_eq_inv_mul_sum, TorusBohr.card_vec, Nat.cast_pow,
    ← mul_assoc, mul_inv_cancel₀ hM, one_mul]

/-- Additivity of `fourier`. -/
lemma fourier_add (φ ψ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (fun x => φ x + ψ x) γ = fourier φ γ + fourier ψ γ := by
  simp_rw [fourier_eq_sum]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by
    push_cast
    ring

/-- Frequency negation conjugates `fourier` for real functions. -/
@[simp]
lemma fourier_neg_freq (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier φ (-γ) = starRingEnd ℂ (fourier φ γ) := by
  simp_rw [fourier_eq_sum]
  rw [map_sum]
  exact sum_congr rfl fun _ _ => by
    rw [map_mul, Complex.conj_ofReal, char_neg_left, Complex.conj_conj]

/-- Zero-frequency Fourier coefficient is the total sum. -/
@[simp]
lemma fourier_zero (φ : Vec n M → ℝ) : fourier φ 0 = ((∑ x : Vec n M, φ x : ℝ) : ℂ) := by
  simp only [fourier_eq_sum, char_zero_left, map_one, mul_one, Complex.ofReal_sum]

/-- Fourier transform of `indProb S`. -/
lemma fourier_indProb (S : Finset (Vec n M)) (γ : Vec n M) :
    fourier (indProb S) γ = (1 / (S.card : ℂ)) * ∑ x ∈ S, starRingEnd ℂ (char γ x) := by
  rw [fourier_eq_sum, mul_sum, sum_congr rfl fun x _ => show (indProb S x : ℂ) *
      starRingEnd ℂ (char γ x) =
        if x ∈ S then (1 / (S.card : ℂ)) * starRingEnd ℂ (char γ x) else 0 by
    dsimp only [indProb]
    split_ifs <;> simp]
  simp only [sum_ite, filter_univ_mem, sum_const_zero, add_zero]

/-- Conjugate of the Fourier transform of `indProb S`. -/
lemma conj_fourier_indProb (S : Finset (Vec n M)) (γ : Vec n M) :
    starRingEnd ℂ (fourier (indProb S) γ) = (1 / (S.card : ℂ)) * ∑ x ∈ S, char γ x := by
  rw [fourier_indProb, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
  simp only [Complex.conj_conj]

/-- Translation modulates `fourier` by `char γ a`. -/
lemma fourier_translate (φ : Vec n M → ℝ) (a γ : Vec n M) :
    fourier (fun x => φ (x + a)) γ = char γ a * fourier φ γ := by
  rw [fourier, fourier, Cslib.Fourier.fourierCoeff_translate (fun x => (φ x : ℂ)) a]
  ring

/-- Fourier coefficients of `indProb S` have norm at most `1`. -/
lemma norm_fourier_indProb_le_one {S : Finset (Vec n M)} (hS : S.Nonempty) (γ : Vec n M) :
    ‖fourier (indProb S) γ‖ ≤ 1 := by
  rw [fourier_eq_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => ?_).trans_eq (sum_indProb hS))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (indProb_nonneg S x),
    RCLike.norm_conj, norm_char, mul_one]

/-- Convolution theorem for `fourier`. -/
@[simp]
lemma fourier_convG (φ ψ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (convG φ ψ) γ = fourier φ γ * fourier ψ γ := by
  simp_rw [fourier_eq_sum]
  dsimp only [convG]
  rw [sum_mul]
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => ?_
  have hch : starRingEnd ℂ (char γ x) =
      starRingEnd ℂ (char γ y) * starRingEnd ℂ (char γ (x - y)) := by
    conv_lhs => rw [show x = y + (x - y) by abel, char_add_right, map_mul]
  simp only [Equiv.subRight_apply]
  rw [hch, Complex.ofReal_mul]
  ring

/-- Fourier transform of iterated convolution power `convPow`. -/
@[simp]
lemma fourier_convPow (μ : Vec n M → ℝ) (k : ℕ) (γ : Vec n M) :
    fourier (convPow μ k) γ = (fourier μ γ) ^ k := by
  induction k with
  | zero => rw [convPow, fourier_eq_sum, sum_eq_single 0] <;> simp +contextual
  | succ k ih => rw [convPow, fourier_convG, ih, pow_succ]

/-- Fourier transform of self-correlation `corrG φ φ`. -/
@[simp]
lemma fourier_corrG_self (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (corrG φ φ) γ = ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) := by
  simp_rw [fourier_eq_sum]
  dsimp only [corrG]
  simp_rw [Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  have hmul1 (y : Vec n M) : char γ y * starRingEnd ℂ (char γ y) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_char, one_pow, Complex.ofReal_one]
  rw [show ∑ y : Vec n M, ∑ z : Vec n M, ((φ (y + z) * φ y : ℝ) : ℂ) * starRingEnd ℂ (char γ z) =
        (∑ u : Vec n M, (φ u : ℂ) * starRingEnd ℂ (char γ u)) *
          starRingEnd ℂ (∑ y : Vec n M, (φ y : ℂ) * starRingEnd ℂ (char γ y)) by
      rw [map_sum, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]
      refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z => ?_
      have hch : starRingEnd ℂ (char γ z) = starRingEnd ℂ (char γ (y + z)) * char γ y := by
        rw [char_add_right, map_mul]
        linear_combination (starRingEnd ℂ (char γ z)) * (hmul1 y).symm
      simp only [Equiv.coe_addLeft]
      rw [hch, map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_mul]
      ring,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Parseval's identity for `fourier`. -/
lemma parseval (φ : Vec n M → ℝ) :
    ∑ x : Vec n M, (φ x) ^ 2 = (1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 := by
  have hM : (0 : ℝ) < (M : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (NeZero.pos M)) n
  have hp := Cslib.Fourier.sum_norm_sq_fourierCoeff_zmodPiChar (fun x => (φ x : ℂ))
  rw [Fintype.expect_eq_sum_div_card, TorusBohr.card_vec, Nat.cast_pow, eq_div_iff hM.ne'] at hp
  simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
  rw [← hp, sum_mul, mul_sum]
  refine sum_congr rfl fun γ _ => ?_
  rw [fourier, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
  field_simp [hM.ne']

/-- Parseval identity specialized to a set indicator: `|G|⁻¹ ∑ |1_B̂(γ)|² = |B|`. -/
lemma parseval_indSet (B : Finset (Vec n M)) :
    (1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier (indSet B) γ‖ ^ 2 = (B.card : ℝ) := by
  rw [← parseval (indSet B), sum_congr rfl fun x _ => show indSet B x ^ 2 = indSet B x by
      dsimp only [indSet]
      split_ifs <;> norm_num,
    sum_indSet]

/-- Plancherel upper bound for a `k`-fold averaged self-correlation over `T^k × T^k`. -/
lemma plancherel_kfold_corr (φ : Vec n M → ℝ) (T : Finset (Vec n M)) (k : ℕ) (z₀ : Vec n M) :
    avg (piPow k T) (fun t => avg (piPow k T) fun t' =>
        corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i)) ≤
      (1 / ((M : ℝ) ^ n)) *
        ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 * ‖fourier (indProb T) γ‖ ^ (2 * k) := by
  have hinv (ψ : Vec n M → ℝ) (w : Vec n M) :
      (ψ w : ℂ) = (1 / ((M : ℂ) ^ n)) * ∑ γ : Vec n M, fourier ψ γ * char γ w := by
    have hM : (M : ℂ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne M))
    simp_rw [fourier, mul_assoc, ← mul_sum]
    rw [← mul_assoc, one_div_mul_cancel hM, one_mul]
    exact (Cslib.Fourier.sum_fourierCoeff_mul_zmodPiChar (fun x => (ψ x : ℂ)) w).symm
  have hpiT (γ : Vec n M) :
      (1 / ((T.card : ℂ) ^ k)) * ∑ t ∈ piPow k T, char γ (∑ i : Fin k, t i) =
        (starRingEnd ℂ (fourier (indProb T) γ)) ^ k := by
    rw [sum_congr rfl fun _ _ => char_sum_right _ _ _, piPow,
      (Finset.prod_univ_sum (fun _ : Fin k => T) (fun _ x => char γ x)).symm,
      prod_const, card_univ, Fintype.card_fin, conj_fourier_indProb T γ, mul_pow, one_div_pow]
  have hpiT' (γ : Vec n M) :
      (1 / ((T.card : ℂ) ^ k)) * ∑ t' ∈ piPow k T, starRingEnd ℂ (char γ (∑ i : Fin k, t' i)) =
        (fourier (indProb T) γ) ^ k := by
    simpa only [map_mul, map_div₀, map_one, map_pow, Complex.conj_natCast, map_sum,
      Complex.conj_conj] using congrArg (starRingEnd ℂ) (hpiT γ)
  have hsub (γ x y : Vec n M) : char γ (x - y) = char γ x * starRingEnd ℂ (char γ y) := by
    rw [sub_eq_add_neg, char_add_right]
    exact congrArg _ ((Cslib.Fourier.zmodPiChar γ).map_neg_eq_conj y)
  have hC :
      ((avg (piPow k T) (fun t => avg (piPow k T) fun t' =>
          corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i)) : ℝ) : ℂ) =
        (1 / ((M : ℂ) ^ n)) * ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) *
          ((‖fourier (indProb T) γ‖ ^ (2 * k) : ℝ) : ℂ) * char γ z₀ := by
    trans (1 / ((M : ℂ) ^ n)) * ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) * char γ z₀ *
        (((1 / ((T.card : ℂ) ^ k)) * ∑ t ∈ piPow k T, char γ (∑ i : Fin k, t i)) *
          ((1 / ((T.card : ℂ) ^ k)) *
            ∑ t' ∈ piPow k T, starRingEnd ℂ (char γ (∑ i : Fin k, t' i))))
    · simp only [avg, card_piPow_real]
      push_cast
      simp_rw [hinv, fourier_corrG_self, hsub, char_add_right]
      push_cast
      sum_ring
    · refine congrArg _ (sum_congr rfl fun γ _ => ?_)
      rw [hpiT, hpiT', ← mul_pow, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, pow_mul]
      push_cast
      ring
  have hre := congrArg Complex.re hC
  simp only [Complex.ofReal_re] at hre
  rw [hre, show (1 / ((M : ℂ) ^ n)) = (((1 / ((M : ℝ) ^ n)) : ℝ) : ℂ) by
        push_cast
        rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ => ?_) (by positivity)
  rw [mul_assoc, Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans_eq (norm_char _ _))
    (by positivity)).trans_eq (mul_one _)

/-! ### Balanced Indicators, Regular Bohr Correlations, and Smoothed Riesz Weight -/

/-- Because Bohr sets are symmetric (`-B = B`), `convB` with `indSet B` equals `corrB`. -/
lemma convB_bohr_eq_corrB {Γ : Finset (Vec n M)} {ρ : ℝ} (g : Vec n M → ℝ) (w : Vec n M) :
    convB (bohr Γ ρ) g (indSet (bohr Γ ρ)) w = corrB (bohr Γ ρ) g (indSet (bohr Γ ρ)) w := by
  dsimp only [convB, corrB, convG, corrG]
  congr 1
  trans ∑ y : Vec n M, g y * indSet (bohr Γ ρ) (y - w)
  · refine sum_congr rfl fun y _ => congrArg _ ?_
    dsimp only [indSet]
    simp [show w - y ∈ bohr Γ ρ ↔ y - w ∈ bohr Γ ρ from
      ⟨fun h => neg_sub w y ▸ neg_mem_bohr h, fun h => neg_sub y w ▸ neg_mem_bohr h⟩]
  · exact Fintype.sum_equiv (Equiv.subRight w) _ _ fun y => by
      change g y * indSet (bohr Γ ρ) (y - w) = g ((y - w) + w) * indSet (bohr Γ ρ) (y - w)
      rw [sub_add_cancel]

/-- Four-term decomposition of `convB B (normInd A B) (normInd A B)`. -/
lemma convB_normInd_decomp (B A : Finset (Vec n M)) (w : Vec n M) :
    convB B (normInd A B) (normInd A B) w =
      convB B (indSet B) (indSet B) w + convB B (balInd A B) (indSet B) w +
        convB B (indSet B) (balInd A B) w + convB B (balInd A B) (balInd A B) w := by
  dsimp only [convB, convG]
  simp_rw [normInd_eq_add_balInd A B]
  sum_ring

/-- Four-term decomposition of `corrB B (normInd A B) (normInd A B)`. -/
lemma corrB_normInd_decomp (B A : Finset (Vec n M)) (z : Vec n M) :
    corrB B (normInd A B) (normInd A B) z =
      corrB B (indSet B) (indSet B) z + corrB B (balInd A B) (indSet B) z +
        corrB B (indSet B) (balInd A B) z + corrB B (balInd A B) (balInd A B) z := by
  dsimp only [corrB, corrG]
  simp_rw [normInd_eq_add_balInd A B]
  sum_ring

/-- Support, zero-sum, and `L^∞` bound properties of `balInd A B`. -/
lemma balanced_ind_props {A B : Finset (Vec n M)} (hsub : A ⊆ B) (hB : B.Nonempty)
    (hα_pos : 0 < dens A B) :
    (∀ x, x ∉ B → balInd A B x = 0) ∧
    (∑ x : Vec n M, balInd A B x = 0) ∧
    (∀ x, |balInd A B x| ≤ (dens A B)⁻¹) := by
  have h1 : (1 : ℝ) ≤ (dens A B)⁻¹ := (one_le_inv₀ hα_pos).mpr (dens_le_one hsub hB)
  refine ⟨fun x hx => ?_, ?_, fun x => ?_⟩
  · have hxA : x ∉ A := fun h => hx (hsub h)
    simp [balInd, normInd, indSet, hx, hxA]
  · dsimp only [balInd]
    rw [sum_sub_distrib, sum_normInd hB hα_pos, sum_indSet, sub_self]
  · dsimp only [balInd, normInd, indSet]
    by_cases hxA : x ∈ A
    · simp only [hxA, hsub hxA, ite_true, mul_one]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · by_cases hxB : x ∈ B <;> simp only [hxA, hxB, ite_false, ite_true, mul_zero, zero_sub,
        sub_self, abs_neg, abs_one, abs_zero]
      exacts [h1, by positivity]

/-- `L^∞` bound `|convB B (balInd A B) (balInd A B) w| ≤ 2 * (dens A B)⁻¹`. -/
lemma abs_convB_balanced_le {A B : Finset (Vec n M)} (hsub : A ⊆ B) (hB : B.Nonempty)
    (hα_pos : 0 < dens A B) (w : Vec n M) :
    |convB B (balInd A B) (balInd A B) w| ≤ 2 * (dens A B)⁻¹ := by
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hf_bdd := (balanced_ind_props hsub hB hα_pos).right.right
  have hf_l1 : ∑ x : Vec n M, |balInd A B x| ≤ 2 * (B.card : ℝ) := by
    refine (sum_le_sum (g := fun x => normInd A B x + indSet B x) fun x _ => ?_).trans_eq ?_
    · have := normInd_nonneg A B x
      have := indSet_nonneg B x
      dsimp only [balInd]
      rw [abs_le]
      constructor <;> linarith
    · rw [sum_add_distrib, sum_normInd hB hα_pos, sum_indSet]
      ring
  dsimp only [convB, convG]
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B.card : ℝ))]
  calc (1 / (B.card : ℝ)) * |∑ x : Vec n M, balInd A B x * balInd A B (w - x)|
      ≤ (1 / (B.card : ℝ)) * ((∑ x : Vec n M, |balInd A B x|) * (dens A B)⁻¹) := by
        rw [sum_mul]
        refine mul_le_mul_of_nonneg_left
          ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hf_bdd _) (abs_nonneg _)))
          (by positivity)
    _ ≤ (1 / (B.card : ℝ)) * ((2 * (B.card : ℝ)) * (dens A B)⁻¹) := by gcongr
    _ = 2 * (dens A B)⁻¹ := by field_simp [hB_pos.ne']

/-- Exact `L²` norm identity `∑ x, (balInd A B x) ^ 2 = |B| * ((dens A B)⁻¹ - 1)`. -/
lemma sum_sq_balanced_ind {A B : Finset (Vec n M)} (hsub : A ⊆ B) (hB : B.Nonempty)
    (hα_pos : 0 < dens A B) :
    ∑ x : Vec n M, (balInd A B x) ^ 2 = (B.card : ℝ) * ((dens A B)⁻¹ - 1) := by
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  rw [sum_congr rfl fun x _ => show (balInd A B x) ^ 2 =
        ((dens A B)⁻¹ ^ 2 - 2 * (dens A B)⁻¹) * indSet A x + indSet B x by
      dsimp only [balInd, normInd, indSet]
      by_cases hxA : x ∈ A
      · simp only [hxA, hsub hxA, ite_true]
        ring
      · by_cases hxB : x ∈ B <;> simp only [hxA, hxB, ite_false, ite_true] <;> ring,
    sum_add_distrib, ← mul_sum, sum_indSet, sum_indSet,
    show (A.card : ℝ) = dens A B * (B.card : ℝ) by rw [dens, div_mul_cancel₀ _ hB_pos.ne']]
  field_simp [hα_pos.ne']
  ring

/-- Self-correlation of an indicator is at most `1`. -/
lemma corrB_ind_le_one {B : Finset (Vec n M)} (hB : B.Nonempty) (z : Vec n M) :
    corrB B (indSet B) (indSet B) z ≤ 1 := by
  dsimp only [corrB, corrG]
  rw [one_div_mul_eq_div, div_le_one (Nat.cast_pos.mpr hB.card_pos)]
  exact (sum_le_sum fun y _ => (mul_le_mul_of_nonneg_right (indSet_le_one _ _)
    (indSet_nonneg _ _)).trans_eq (one_mul _)).trans_eq (sum_indSet B)

/-- Combined regular-Bohr self-correlation and cross-correlation estimates for `balInd A₂ B₂` at
`z ∈ bohr Γ ((c / (200 * maxRank Γ)) * ρ₂)` with `0 ≤ c ≤ 2`. -/
lemma corrB_bal_cross_bounds {Γ A₂ : Finset (Vec n M)} {ρ₂ c : ℝ} (hreg₂ : IsRegularBohr Γ ρ₂)
    (hc0 : 0 ≤ c) (hc2 : c ≤ 2) (hA₂_sub : A₂ ⊆ bohr Γ ρ₂)
    (hα₂_pos : 0 < dens A₂ (bohr Γ ρ₂)) {z : Vec n M}
    (hz : z ∈ bohr Γ ((c / (200 * maxRank Γ)) * ρ₂)) :
    let B₂ := bohr Γ ρ₂
    1 - c ≤ corrB B₂ (indSet B₂) (indSet B₂) z ∧
    |corrB B₂ (balInd A₂ B₂) (indSet B₂) z| ≤ (dens A₂ B₂)⁻¹ * c ∧
    |corrB B₂ (indSet B₂) (balInd A₂ B₂) z| ≤ (dens A₂ B₂)⁻¹ * c := by
  classical
  dsimp only
  set B := bohr Γ ρ₂
  set η := c / (200 * maxRank Γ)
  set f := balInd A₂ B
  have hB_pos : (0 : ℝ) < (B.card : ℝ) := card_bohr_pos Γ hreg₂.left.le
  obtain ⟨hη0, hη1, h200, _⟩ := regularBohr_eta_bounds Γ hc0 hc2
  obtain ⟨hsupp, hzero, hbdd⟩ := balanced_ind_props hA₂_sub (bohr_nonempty Γ hreg₂.left.le) hα₂_pos
  have hdiff_card (w : Vec n M) (hw : w ∈ bohr Γ (η * ρ₂)) :
      ∑ x ∈ B, |indSet B (x - w) - 1| ≤ c * (B.card : ℝ) := by
    rw [sum_congr rfl fun x _ => show |indSet B (x - w) - 1| = if x - w ∉ B then (1 : ℝ) else 0 by
        dsimp only [indSet]
        by_cases h : x - w ∈ B <;> simp [h],
      sum_ite, sum_const, nsmul_eq_mul, mul_one, sum_const_zero, add_zero]
    exact (card_bohr_sdiff_shift_le hreg₂ hη0 hη1 hw).trans
      (mul_le_mul_of_nonneg_right h200 hB_pos.le)
  have hcross (w : Vec n M) (hw : w ∈ bohr Γ (η * ρ₂)) :
      |(1 / (B.card : ℝ)) * ∑ x : Vec n M, f x * indSet B (x - w)| ≤ (dens A₂ B)⁻¹ * c := by
    rw [show ∑ x : Vec n M, f x * indSet B (x - w) = ∑ x ∈ B, f x * (indSet B (x - w) - 1) by
        rw [← (show ∑ x : Vec n M, f x * (indSet B (x - w) - 1) =
            ∑ x : Vec n M, f x * indSet B (x - w) by
          dsimp only [f]
          simp_rw [mul_sub, mul_one, sum_sub_distrib, hzero, sub_zero])]
        exact (sum_subset (subset_univ B) fun x _ hxB => by
          dsimp only [f]
          rw [hsupp x hxB, zero_mul]).symm,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (B.card : ℝ))]
    calc (1 / (B.card : ℝ)) * |∑ x ∈ B, f x * (indSet B (x - w) - 1)|
        ≤ (1 / (B.card : ℝ)) * ((dens A₂ B)⁻¹ * ∑ x ∈ B, |indSet B (x - w) - 1|) := by
          rw [mul_sum]
          refine mul_le_mul_of_nonneg_left
            ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (hbdd x) (abs_nonneg _)))
            (by positivity)
      _ ≤ (1 / (B.card : ℝ)) * ((dens A₂ B)⁻¹ * (c * (B.card : ℝ))) := by
          gcongr
          exact hdiff_card w hw
      _ = (dens A₂ B)⁻¹ * c := by field_simp [hB_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · have hsum : corrG (indSet B) (indSet B) z =
        (B.card : ℝ) - ∑ y ∈ B, |indSet B (y - (-z)) - 1| := by
      dsimp only [corrG]
      rw [sum_congr rfl fun y _ => mul_comm (indSet B (y + z)) (indSet B y),
        sum_indSet_mul_subset (subset_univ B),
        show (B.card : ℝ) - ∑ y ∈ B, |indSet B (y - (-z)) - 1| =
          ∑ y ∈ B, (1 - |indSet B (y - (-z)) - 1|) by
            rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]]
      refine sum_congr rfl fun y _ => ?_
      rw [sub_neg_eq_add]
      dsimp only [indSet]
      by_cases h : y + z ∈ B <;> simp [h]
    dsimp only [corrB]
    rw [hsum, show 1 - c = (1 / (B.card : ℝ)) * ((B.card : ℝ) - c * (B.card : ℝ)) by
      field_simp [hB_pos.ne']]
    exact mul_le_mul_of_nonneg_left
      (by linarith [hdiff_card (-z) (neg_mem_bohr hz)]) (by positivity)
  · rw [show corrB B f (indSet B) z = (1 / (B.card : ℝ)) * ∑ x : Vec n M, f x * indSet B (x - z) by
      dsimp only [corrB, corrG]
      exact congrArg _ (Fintype.sum_equiv (Equiv.addRight z) _ _ fun y => by
        change f (y + z) * indSet B y = f (y + z) * indSet B ((y + z) - z)
        rw [add_sub_cancel_right])]
    exact hcross z hz
  · rw [show corrB B (indSet B) f z =
        (1 / (B.card : ℝ)) * ∑ x : Vec n M, f x * indSet B (x - (-z)) by
      dsimp only [corrB, corrG]
      exact congrArg _ (sum_congr rfl fun y _ => by rw [sub_neg_eq_add, mul_comm])]
    exact hcross (-z) (neg_mem_bohr hz)

/-- Properties of the smoothed Riesz weight `W := μ_{R⁺} *_G μ_{B₁}^{(2 * q)}`. -/
lemma smoothed_W_props {Γ_R : Finset (Vec n M)} {ρ_R' ρ_B1 : ℝ} (hρR' : 0 ≤ ρ_R')
    (hρB1 : 0 ≤ ρ_B1) (q : ℕ) :
    let R' := bohr Γ_R ρ_R'; let B₁ := bohr Γ_R ρ_B1
    let Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
    let W := convG (indProb Rp) (convPow (indProb B₁) (2 * q))
    (∀ x, 0 ≤ W x) ∧ (∑ x : Vec n M, W x = 1) ∧ (∀ x ∈ R', W x = 1 / (Rp.card : ℝ)) ∧
    (∀ ξ : Vec n M, fourier W ξ = fourier (indProb Rp) ξ * (fourier (indProb B₁) ξ) ^ (2 * q)) := by
  dsimp only
  set R' := bohr Γ_R ρ_R'
  set B₁ := bohr Γ_R ρ_B1
  set Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
  have hB₁_ne : B₁.Nonempty := bohr_nonempty Γ_R hρB1
  have hRp_ne : Rp.Nonempty := bohr_nonempty Γ_R (by positivity)
  have hcp (m : ℕ) : (∀ x, 0 ≤ convPow (indProb B₁) m x) ∧
      (∑ x : Vec n M, convPow (indProb B₁) m x = 1) ∧
      (∀ x, x ∉ bohr Γ_R ((m : ℝ) * ρ_B1) → convPow (indProb B₁) m x = 0) := by
    induction m with
    | zero =>
      refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
      · dsimp only [convPow]
        split_ifs <;> norm_num
      · dsimp only [convPow]
        rw [sum_eq_single 0] <;> simp +contextual
      · simp [convPow, show x ≠ 0 from fun h0 => hx (h0 ▸ zero_mem_bohr Γ_R (by simp))]
    | succ m ih =>
      rcases ih with ⟨hnn, hsum, hsupp⟩
      refine ⟨fun x => convG_nonneg hnn (indProb_nonneg B₁) x,
        by simp [convPow, hsum, hB₁_ne], fun x hx => sum_eq_zero fun y _ => ?_⟩
      by_cases hy : y ∈ bohr Γ_R ((m : ℝ) * ρ_B1)
      · rw [indProb_of_notMem (fun hm => hx (by
          have hadd := add_mem_bohr hy hm
          rwa [add_sub_cancel, show (m : ℝ) * ρ_B1 + ρ_B1 = ((m + 1 : ℕ) : ℝ) * ρ_B1 by
            push_cast
            ring] at hadd)), mul_zero]
      · rw [hsupp y hy, zero_mul]
  obtain ⟨hcp_nn, hcp_sum, hcp_supp⟩ := hcp (2 * q)
  refine ⟨fun x => convG_nonneg (indProb_nonneg Rp) hcp_nn x,
    by simp [hRp_ne, hcp_sum], fun x hx => ?_, fun ξ => by simp⟩
  rw [convG_comm, convG, sum_congr rfl fun y _ => show
      convPow (indProb B₁) (2 * q) y * indProb Rp (x - y) =
        convPow (indProb B₁) (2 * q) y * (1 / (Rp.card : ℝ)) by
    by_cases hy : y ∈ bohr Γ_R (((2 * q : ℕ) : ℝ) * ρ_B1)
    · rw [indProb_of_mem (sub_mem_bohr hx hy)]
    · rw [hcp_supp y hy, zero_mul, zero_mul], ← sum_mul, hcp_sum, one_mul]

end FourierOps

end Cslib.Combinatorics.Additive.KelleyMeka
