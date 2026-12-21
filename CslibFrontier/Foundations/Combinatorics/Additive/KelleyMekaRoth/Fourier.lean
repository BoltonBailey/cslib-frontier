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
    normInd A B x = indSet B x + balInd A B x :=
  (add_sub_cancel _ _).symm

/-- Value of `indProb S x` when `x ∈ S`. -/
lemma indProb_of_mem {S : Finset (Vec n M)} {x : Vec n M} (hx : x ∈ S) :
    indProb S x = 1 / (S.card : ℝ) := by
  simp [indProb, hx]

/-- Value of `indProb S x` when `x ∉ S`. -/
lemma indProb_of_notMem {S : Finset (Vec n M)} {x : Vec n M} (hx : x ∉ S) :
    indProb S x = 0 := by
  simp [indProb, hx]

/-- `indProb` is pointwise nonnegative. -/
lemma indProb_nonneg (S : Finset (Vec n M)) (x : Vec n M) : 0 ≤ indProb S x :=
  ite_nonneg (by positivity) le_rfl

/-- `normInd` is pointwise nonnegative. -/
lemma normInd_nonneg (A B : Finset (Vec n M)) (x : Vec n M) : 0 ≤ normInd A B x :=
  mul_nonneg (inv_nonneg.mpr (dens_nonneg A B)) (indSet_nonneg A x)

/-- Summing `indSet A v * f v` over a superset `B ⊇ A` restricts to `A`. -/
lemma sum_indSet_mul_subset {A B : Finset (Vec n M)} (hsub : A ⊆ B) (f : Vec n M → ℝ) :
    ∑ v ∈ B, indSet A v * f v = ∑ v ∈ A, f v := by
  simp only [indSet, ite_mul, one_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr hsub]

/-- `avg B (indSet A) = dens A B` when `A ⊆ B`. -/
lemma avg_indSet_subset {A B : Finset (Vec n M)} (hsub : A ⊆ B) : avg B (indSet A) = dens A B := by
  simpa only [avg, dens, one_div_mul_eq_div, mul_one, sum_const, nsmul_eq_mul] using
    congrArg ((1 / (B.card : ℝ)) * ·) (sum_indSet_mul_subset hsub fun _ => (1 : ℝ))

/-- Weighting an `avg` over `B` by `normInd A B` gives the `avg` over `A ⊆ B`. -/
lemma avg_mul_normInd {A B : Finset (Vec n M)} (hsub : A ⊆ B) (hA : A.Nonempty)
    (f : Vec n M → ℝ) : avg B (fun x => f x * normInd A B x) = avg A f := by
  simp only [avg, normInd, dens, mul_left_comm (f _), mul_comm (f _), ← mul_sum,
    sum_indSet_mul_subset hsub]
  field_simp [Nat.cast_ne_zero.mpr hA.card_pos.ne',
    Nat.cast_ne_zero.mpr (hA.mono hsub).card_pos.ne']

/-- `L^q` average norm bound `≤ √2` for a scaled indicator `α⁻¹ * indSet A (g x)`. -/
lemma lp_norm_scaled_indSet_le_sqrt_two {ι : Type*} {S : Finset ι} {A : Finset (Vec n M)}
    {g : ι → Vec n M} {α q : ℝ} (hα_pos : 0 < α) (hα_le1 : α ≤ 1)
    (hpq : (((2 * Nat.ceil (Real.logb 2 (2 / α)) : ℕ) : ℝ)).HolderConjugate q)
    (havg : avg S (fun x => indSet A (g x)) ≤ α) :
    (avg S fun x => (α⁻¹ * indSet A (g x)) ^ q) ^ (1 / q) ≤ Real.sqrt 2 := by
  exact (Real.rpow_le_rpow
    (avg_nonneg fun _ _ => Real.rpow_nonneg (mul_nonneg (by positivity) (indSet_nonneg _ _)) q)
    (((avg_congr fun x _ => by
        by_cases hx : g x ∈ A <;> simp [indSet, hx, Real.zero_rpow hpq.symm.pos.ne']).trans
      (avg_mul_left S (α⁻¹ ^ q) _)).trans_le (mul_le_mul_of_nonneg_left havg (by positivity)))
    (div_nonneg zero_le_one hpq.symm.pos.le)).trans
    (rpow_inv_mul_holder hα_pos hpq ▸ (rpow_one_div_le_sqrt_two hα_pos hα_le1).2)

private lemma abs_sum_mul_le {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {C : ℝ}
    (hg : ∀ i ∈ s, |g i| ≤ C) : |∑ i ∈ s, f i * g i| ≤ (∑ i ∈ s, |f i|) * C :=
  (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun i hi => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg i hi) (abs_nonneg _)).trans_eq (sum_mul ..).symm

variable [NeZero M]

/-! ### Additive Characters and Character-Flatness Inequalities -/

/-- Additive character `χ_γ(x) = ZMod.stdAddChar (innerG γ x)` via `Cslib.Fourier.zmodPiChar`. -/
noncomputable abbrev char (γ x : Vec n M) : ℂ := Cslib.Fourier.zmodPiChar γ x

private lemma char_comm (γ x : Vec n M) : char γ x = char x γ := by
  simp only [char, Cslib.Fourier.zmodPiChar_apply]
  exact congrArg ZMod.stdAddChar (innerG_comm γ x)

/-- Character evaluation at `0` on the left is `1`. -/
@[simp]
lemma char_zero_left (x : Vec n M) : char 0 x = 1 :=
  char_comm 0 x ▸ (Cslib.Fourier.zmodPiChar x).map_zero_eq_one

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
    char (∑ i ∈ s, f i) x = ∏ i ∈ s, char (f i) x :=
  (char_comm _ _).trans <| (char_sum_right s f x).trans (prod_congr rfl fun _ _ => char_comm _ _)

/-- Subadditivity of `γ ↦ ‖1 - char γ x‖`. -/
lemma norm_one_sub_char_add (γ₁ γ₂ x : Vec n M) :
    ‖1 - char (γ₁ + γ₂) x‖ ≤ ‖1 - char γ₁ x‖ + ‖1 - char γ₂ x‖ := by
  rw [char_add_left, show (1 : ℂ) - char γ₁ x * char γ₂ x =
      (1 - char γ₁ x) + char γ₁ x * (1 - char γ₂ x) by ring]
  exact (norm_add_le _ _).trans (by rw [norm_mul, norm_char, one_mul])

/-- Negation invariance `‖1 - char (-γ) x‖ = ‖1 - char γ x‖`. -/
lemma norm_one_sub_char_neg (γ x : Vec n M) : ‖1 - char (-γ) x‖ = ‖1 - char γ x‖ := by
  conv_lhs => rw [char_neg_left, ← map_one (starRingEnd ℂ), ← map_sub, RCLike.norm_conj]

/-- Pointwise bound `‖1 - char γ x‖ ≤ 2 π * torusNorm (innerG γ x)`. -/
lemma norm_one_sub_char_le (γ x : Vec n M) :
    ‖1 - char γ x‖ ≤ 2 * Real.pi * torusNorm (innerG γ x) := by
  rw [norm_sub_rev, char, Cslib.Fourier.zmodPiChar_apply]
  change ‖ZMod.stdAddChar (innerG γ x) - 1‖ ≤ _
  conv_lhs => rw [← intCast_signedRep (innerG γ x), ZMod.stdAddChar_coe]
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (signedRep (innerG γ x) : ℂ) / (M : ℂ) =
      Complex.I * ((2 * Real.pi * (signedRep (innerG γ x) : ℝ) / (M : ℝ) : ℝ) : ℂ) by
        push_cast
        ring]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq <| by
    rw [Real.norm_eq_abs, torusNorm_eq_abs_signedRep, abs_div, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi),
      abs_of_pos (Nat.cast_pos.mpr (NeZero.pos M) : (0 : ℝ) < M), mul_div_assoc]

/-- Finite-sum subadditivity of `γ ↦ ‖1 - char γ x‖`. -/
lemma norm_one_sub_char_sum_le {ι : Type*} (S : Finset ι) (f : ι → Vec n M) (x : Vec n M) :
    ‖1 - char (∑ i ∈ S, f i) x‖ ≤ ∑ i ∈ S, ‖1 - char (f i) x‖ := by
  classical
  exact Finset.induction_on S (by simp) fun a s ha ih => by
    simpa only [sum_insert ha] using (norm_one_sub_char_add ..).trans (add_le_add le_rfl ih)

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
  Fintype.sum_equiv (Equiv.subLeft x) _ _ fun _ => by simp [mul_comm]

/-- `convB` is commutative. -/
lemma convB_comm (B : Finset (Vec n M)) (f g : Vec n M → ℝ) (w : Vec n M) :
    convB B f g w = convB B g f w := congrArg _ (convG_comm f g w)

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
  simp only [indProb, sum_ite, filter_univ_mem, sum_const, nsmul_eq_mul, mul_zero, add_zero,
    mul_one_div_cancel (Nat.cast_ne_zero (R := ℝ).mpr hS.card_pos.ne')]

/-- Total mass of `normInd A B` equals `|B|` when `0 < dens A B`. -/
lemma sum_normInd {A B : Finset (Vec n M)} (hB : B.Nonempty) (hα : 0 < dens A B) :
    ∑ x : Vec n M, normInd A B x = (B.card : ℝ) := by
  simp only [normInd, ← mul_sum, sum_indSet, dens]
  field_simp [Nat.cast_ne_zero.mpr hB.card_pos.ne',
    Nat.cast_ne_zero.mpr (nonempty_of_dens_pos hα).card_pos.ne']

/-- Total mass of `convG φ ψ` equals the product of total masses. -/
@[simp]
lemma sum_convG (φ ψ : Vec n M → ℝ) :
    ∑ x : Vec n M, convG φ ψ x = (∑ y : Vec n M, φ y) * (∑ z : Vec n M, ψ z) :=
  (sum_comm.trans <| sum_congr rfl fun y _ => (mul_sum ..).symm.trans <|
    congrArg _ (Fintype.sum_equiv (Equiv.subRight y) _ _ fun _ => rfl)).trans (sum_mul ..).symm

/-- Convolution with `indProb S` preserves `L^∞` bounds `|f| ≤ C`. -/
lemma abs_convG_indProb_le {S : Finset (Vec n M)} (hS : S.Nonempty) {f : Vec n M → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) (x : Vec n M) : |convG f (indProb S) x| ≤ C := by
  rw [convG_comm, convG]
  exact (abs_sum_mul_le univ (indProb S) (fun y => f (x - y)) fun y _ => hf _).trans_eq <| by
    simp only [abs_of_nonneg (indProb_nonneg S _), sum_indProb hS, one_mul]

/-- Fourier sum expansion of `fourier`. -/
lemma fourier_eq_sum (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier φ γ = ∑ x : Vec n M, (φ x : ℂ) * starRingEnd ℂ (char γ x) := by
  rw [fourier, Cslib.Fourier.fourierCoeff_eq_inv_mul_sum, TorusBohr.card_vec, Nat.cast_pow,
    mul_inv_cancel_left₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne M)))]

/-- Additivity of `fourier`. -/
lemma fourier_add (φ ψ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (fun x => φ x + ψ x) γ = fourier φ γ + fourier ψ γ := by
  simp only [fourier_eq_sum, Complex.ofReal_add, add_mul, sum_add_distrib]

/-- Frequency negation conjugates `fourier` for real functions. -/
@[simp]
lemma fourier_neg_freq (φ : Vec n M → ℝ) (γ : Vec n M) :
    fourier φ (-γ) = starRingEnd ℂ (fourier φ γ) := by
  simp only [fourier_eq_sum, map_sum, map_mul, Complex.conj_ofReal, char_neg_left,
    Complex.conj_conj]

/-- Zero-frequency Fourier coefficient is the total sum. -/
@[simp]
lemma fourier_zero (φ : Vec n M → ℝ) : fourier φ 0 = ((∑ x : Vec n M, φ x : ℝ) : ℂ) := by
  simp only [fourier_eq_sum, char_zero_left, map_one, mul_one, Complex.ofReal_sum]

/-- Fourier transform of `indProb S`. -/
lemma fourier_indProb (S : Finset (Vec n M)) (γ : Vec n M) :
    fourier (indProb S) γ = (1 / (S.card : ℂ)) * ∑ x ∈ S, starRingEnd ℂ (char γ x) := by
  simp only [fourier_eq_sum, indProb, apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast, Complex.ofReal_zero, ite_mul, zero_mul,
    sum_ite_mem, univ_inter, mul_sum]

/-- Conjugate of the Fourier transform of `indProb S`. -/
lemma conj_fourier_indProb (S : Finset (Vec n M)) (γ : Vec n M) :
    starRingEnd ℂ (fourier (indProb S) γ) = (1 / (S.card : ℂ)) * ∑ x ∈ S, char γ x := by
  rw [fourier_indProb, map_mul, map_div₀, map_one, Complex.conj_natCast, map_sum]
  simp only [Complex.conj_conj]

/-- Translation modulates `fourier` by `char γ a`. -/
lemma fourier_translate (φ : Vec n M → ℝ) (a γ : Vec n M) :
    fourier (fun x => φ (x + a)) γ = char γ a * fourier φ γ := by
  rw [fourier, fourier, Cslib.Fourier.fourierCoeff_translate (fun x => (φ x : ℂ)), mul_left_comm]

/-- Fourier coefficients of `indProb S` have norm at most `1`. -/
lemma norm_fourier_indProb_le_one {S : Finset (Vec n M)} (hS : S.Nonempty) (γ : Vec n M) :
    ‖fourier (indProb S) γ‖ ≤ 1 := by
  rw [fourier_eq_sum]
  exact (norm_sum_le _ _).trans ((sum_le_sum fun x _ => by
    simp [abs_of_nonneg (indProb_nonneg S x)]).trans_eq (sum_indProb hS))

/-- Convolution theorem for `fourier`. -/
@[simp]
lemma fourier_convG (φ ψ : Vec n M → ℝ) (γ : Vec n M) :
    fourier (convG φ ψ) γ = fourier φ γ * fourier ψ γ := by
  simp only [fourier_eq_sum, convG, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]
  exact sum_comm.trans <| sum_congr rfl fun y _ =>
    (Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => by
      rw [show starRingEnd ℂ (char γ x) = starRingEnd ℂ (char γ y) *
        starRingEnd ℂ (char γ (x - y)) by rw [← map_mul, ← char_add_right, add_sub_cancel]]
      exact (mul_mul_mul_comm ..).symm).trans (mul_sum ..).symm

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
  rw [show corrG φ φ = convG φ (fun y => φ (-y)) from funext fun z =>
      Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ => by simp,
    fourier_convG, show fourier (fun y => φ (-y)) γ = starRingEnd ℂ (fourier φ γ) from by
      simpa only [fourier_eq_sum, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj] using
        Fintype.sum_equiv (Equiv.neg _) _ _ fun y => by
          simp [((Cslib.Fourier.zmodPiChar γ).map_neg_eq_conj y).symm],
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Parseval's identity for `fourier`. -/
lemma parseval (φ : Vec n M → ℝ) :
    ∑ x : Vec n M, (φ x) ^ 2 = (1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 := by
  have hM : (M : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne M))
  have hp := Cslib.Fourier.sum_norm_sq_fourierCoeff_zmodPiChar (fun x => (φ x : ℂ))
  simp only [Fintype.expect_eq_sum_div_card, TorusBohr.card_vec, Nat.cast_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, eq_div_iff hM] at hp
  simp only [fourier, norm_mul, norm_pow, Complex.norm_natCast, mul_pow, ← mul_sum, ← hp]
  field_simp [hM]

/-- Parseval identity specialized to a set indicator: `|G|⁻¹ ∑ |1_B̂(γ)|² = |B|`. -/
lemma parseval_indSet (B : Finset (Vec n M)) :
    (1 / ((M : ℝ) ^ n)) * ∑ γ : Vec n M, ‖fourier (indSet B) γ‖ ^ 2 = (B.card : ℝ) := by
  rw [← parseval, ← sum_indSet]
  exact sum_congr rfl fun x _ => by by_cases h : x ∈ B <;> simp [indSet, h]

/-- Plancherel upper bound for a `k`-fold averaged self-correlation over `T^k × T^k`. -/
lemma plancherel_kfold_corr (φ : Vec n M → ℝ) (T : Finset (Vec n M)) (k : ℕ) (z₀ : Vec n M) :
    avg (piPow k T) (fun t => avg (piPow k T) fun t' =>
        corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i)) ≤
      (1 / ((M : ℝ) ^ n)) *
        ∑ γ : Vec n M, ‖fourier φ γ‖ ^ 2 * ‖fourier (indProb T) γ‖ ^ (2 * k) := by
  have hcorr w : (corrG φ φ w : ℂ) =
      (1 / ((M : ℂ) ^ n)) * ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) * char γ w := by
    simp_rw [← fourier_corrG_self, fourier, mul_assoc, ← mul_sum, one_div,
      inv_mul_cancel_left₀ (pow_ne_zero n (Nat.cast_ne_zero (R := ℂ).mpr (NeZero.ne M)))]
    exact (Cslib.Fourier.sum_fourierCoeff_mul_zmodPiChar (fun x => (corrG φ φ x : ℂ)) w).symm
  have hpiT γ : (1 / ((T.card : ℂ) ^ k)) * ∑ t ∈ piPow k T, char γ (∑ i : Fin k, t i) =
      (starRingEnd ℂ (fourier (indProb T) γ)) ^ k := by
    simp [char_sum_right, piPow, ← prod_univ_sum, conj_fourier_indProb, mul_pow]
  have hC : ((avg (piPow k T) (fun t => avg (piPow k T) fun t' =>
        corrG φ φ (z₀ + (∑ i : Fin k, t i) - ∑ i : Fin k, t' i)) : ℝ) : ℂ) =
      (1 / ((M : ℂ) ^ n)) * ∑ γ : Vec n M,
        ((‖fourier φ γ‖ ^ 2 * ‖fourier (indProb T) γ‖ ^ (2 * k) : ℝ) : ℂ) * char γ z₀ :=
    (show _ = (1 / ((M : ℂ) ^ n)) * ∑ γ : Vec n M, ((‖fourier φ γ‖ ^ 2 : ℝ) : ℂ) * char γ z₀ *
      (((1 / ((T.card : ℂ) ^ k)) * ∑ t ∈ piPow k T, char γ (∑ i : Fin k, t i)) *
        starRingEnd ℂ ((1 / ((T.card : ℂ) ^ k)) * ∑ t' ∈ piPow k T, char γ (∑ i : Fin k, t' i)))
      by simp only [avg, card_piPow_real, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_sum,
          hcorr, sub_eq_add_neg, char_add_right,
          show ∀ γ y, char γ (-y) = starRingEnd ℂ (char γ y) from fun γ y =>
            (char_comm γ (-y)).trans <| (char_neg_left y γ).trans (congrArg _ (char_comm y γ)),
          map_mul, map_div₀, map_one, map_pow, Complex.conj_natCast, map_sum]
         sum_ring).trans <| congrArg _ (sum_congr rfl fun γ _ => by
      rw [hpiT, map_pow, Complex.conj_conj, ← mul_pow, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← pow_mul, Complex.ofReal_mul]
      ring)
  rw [← Complex.ofReal_re (avg ..), hC, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.re_ofReal_mul, Complex.re_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun γ _ => by
    simpa only [Complex.re_ofReal_mul, mul_one] using mul_le_mul_of_nonneg_left
      ((Complex.re_le_norm _).trans_eq (norm_char γ z₀)) (by positivity)) (by positivity)

/-! ### Balanced Indicators, Regular Bohr Correlations, and Smoothed Riesz Weight -/

/-- Because Bohr sets are symmetric (`-B = B`), `convB` with `indSet B` equals `corrB`. -/
lemma convB_bohr_eq_corrB {Γ : Finset (Vec n M)} {ρ : ℝ} (g : Vec n M → ℝ) (w : Vec n M) :
    convB (bohr Γ ρ) g (indSet (bohr Γ ρ)) w = corrB (bohr Γ ρ) g (indSet (bohr Γ ρ)) w :=
  congrArg _ <| Fintype.sum_equiv (Equiv.subRight w) _ _ fun y => by
    simp only [Equiv.subRight_apply, sub_add_cancel, indSet,
      show w - y ∈ bohr Γ ρ ↔ y - w ∈ bohr Γ ρ from
        ⟨fun h => neg_sub w y ▸ neg_mem_bohr h, fun h => neg_sub y w ▸ neg_mem_bohr h⟩]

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
  exact ⟨fun x hx => by simp [balInd, normInd, indSet, hx, show x ∉ A from fun h => hx (hsub h)],
    by simp only [balInd, sum_sub_distrib, sum_normInd hB hα_pos, sum_indSet, sub_self],
    fun x => if hxA : x ∈ A then by
        simp [balInd, normInd, indSet, hxA, hsub hxA, abs_of_nonneg (sub_nonneg.mpr h1)]
      else by by_cases hxB : x ∈ B <;> simp [balInd, normInd, indSet, hxA, hxB, h1, hα_pos.le]⟩

/-- `L^∞` bound `|convB B (balInd A B) (balInd A B) w| ≤ 2 * (dens A B)⁻¹`. -/
lemma abs_convB_balanced_le {A B : Finset (Vec n M)} (hsub : A ⊆ B) (hB : B.Nonempty)
    (hα_pos : 0 < dens A B) (w : Vec n M) :
    |convB B (balInd A B) (balInd A B) w| ≤ 2 * (dens A B)⁻¹ := by
  rw [convB, abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((abs_sum_mul_le univ (balInd A B) _
    fun _ _ => (balanced_ind_props hsub hB hα_pos).2.2 _).trans
    (mul_le_mul_of_nonneg_right ((sum_le_sum fun x _ => (abs_sub ..).trans_eq (by
      rw [abs_of_nonneg (normInd_nonneg A B x), abs_of_nonneg (indSet_nonneg B x)])).trans_eq
      (by rw [sum_add_distrib, sum_normInd hB hα_pos, sum_indSet, ← two_mul])) (by positivity)))
    (by positivity)).trans_eq (by field_simp [Nat.cast_ne_zero.mpr hB.card_pos.ne'])

/-- Exact `L²` norm identity `∑ x, (balInd A B x) ^ 2 = |B| * ((dens A B)⁻¹ - 1)`. -/
lemma sum_sq_balanced_ind {A B : Finset (Vec n M)} (hsub : A ⊆ B) (hB : B.Nonempty)
    (hα_pos : 0 < dens A B) :
    ∑ x : Vec n M, (balInd A B x) ^ 2 = (B.card : ℝ) * ((dens A B)⁻¹ - 1) := by
  simp only [show ∀ x, (balInd A B x) ^ 2 =
      ((dens A B)⁻¹ ^ 2 - 2 * (dens A B)⁻¹) * indSet A x + indSet B x from fun x =>
    if hxA : x ∈ A then by simp [balInd, normInd, indSet, hxA, hsub hxA, sub_sq]
    else by by_cases hxB : x ∈ B <;> simp [balInd, normInd, indSet, hxA, hxB],
    sum_add_distrib, ← mul_sum, sum_indSet, dens]
  field_simp [Nat.cast_ne_zero.mpr hB.card_pos.ne',
    Nat.cast_ne_zero.mpr (nonempty_of_dens_pos hα_pos).card_pos.ne']
  ring

/-- Self-correlation of an indicator is at most `1`. -/
lemma corrB_ind_le_one {B : Finset (Vec n M)} (hB : B.Nonempty) (z : Vec n M) :
    corrB B (indSet B) (indSet B) z ≤ 1 := by
  rw [corrB, one_div_mul_eq_div, div_le_one (Nat.cast_pos.mpr hB.card_pos)]
  exact (sum_le_sum fun _ _ => (mul_le_mul_of_nonneg_right (indSet_le_one _ _)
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
  intro B
  have hB0 : (0 : ℝ) < (B.card : ℝ) := card_bohr_pos Γ hreg₂.1.le
  obtain ⟨hη0, hη1, h200, _⟩ := regularBohr_eta_bounds Γ hc0 hc2
  obtain ⟨hsupp, hzero, hbdd⟩ :=
    balanced_ind_props (B := B) hA₂_sub (bohr_nonempty Γ hreg₂.1.le) hα₂_pos
  have hdiff w (hw : w ∈ bohr Γ (c / (200 * maxRank Γ) * ρ₂)) :
      ∑ x ∈ B, |indSet B (x - w) - 1| ≤ c * (B.card : ℝ) := by
    simpa only [show ∀ x, |indSet B (x - w) - 1| = if x - w ∉ B then (1 : ℝ) else 0 from
      fun x => by by_cases h : x - w ∈ B <;> simp [indSet, h], sum_boole] using
      (card_bohr_sdiff_shift_le hreg₂ hη0 hη1 hw).trans (mul_le_mul_of_nonneg_right h200 hB0.le)
  have hcross w (hw : w ∈ bohr Γ (c / (200 * maxRank Γ) * ρ₂)) :
      |(1 / (B.card : ℝ)) * ∑ x : Vec n M, balInd A₂ B x * indSet B (x - w)| ≤
        (dens A₂ B)⁻¹ * c := by
    rw [show ∑ x : Vec n M, balInd A₂ B x * indSet B (x - w) =
        ∑ x ∈ B, (indSet B (x - w) - 1) * balInd A₂ B x by
      rw [← sub_zero (∑ x, _), ← hzero, ← sum_sub_distrib,
        ← sum_subset (subset_univ B) fun x _ hx => by simp [hsupp x hx]]
      exact sum_congr rfl fun _ _ => by ring, abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((abs_sum_mul_le B _ _ fun x _ => hbdd x).trans
      (mul_le_mul_of_nonneg_right (hdiff w hw) (by positivity))) (by positivity)).trans_eq
      (by field_simp [hB0.ne'])
  refine ⟨?_,
    (congrArg (fun s => |(1 / (B.card : ℝ)) * s|)
      (Fintype.sum_equiv (Equiv.addRight z) _ _ fun _ => by simp)).trans_le (hcross z hz),
    (congrArg (fun s => |(1 / (B.card : ℝ)) * s|)
      (sum_congr rfl fun _ _ => by rw [sub_neg_eq_add, mul_comm])).trans_le
      (hcross (-z) (neg_mem_bohr hz))⟩
  rw [corrB, corrG, one_div_mul_eq_div, le_div_iff₀ hB0, sum_congr rfl fun _ _ => mul_comm ..,
    sum_indSet_mul_subset (subset_univ B)]
  linarith [hdiff (-z) (neg_mem_bohr hz), show ∑ y ∈ B, indSet B (y + z) +
      ∑ y ∈ B, |indSet B (y - -z) - 1| = (B.card : ℝ) by
    simp [← sum_add_distrib, sub_neg_eq_add, show ∀ y, indSet B (y + z) +
      |indSet B (y + z) - 1| = 1 from fun y => by by_cases h : y + z ∈ B <;> simp [indSet, h]]]

/-- Properties of the smoothed Riesz weight `W := μ_{R⁺} *_G μ_{B₁}^{(2 * q)}`. -/
lemma smoothed_W_props {Γ_R : Finset (Vec n M)} {ρ_R' ρ_B1 : ℝ} (hρR' : 0 ≤ ρ_R')
    (hρB1 : 0 ≤ ρ_B1) (q : ℕ) :
    let R' := bohr Γ_R ρ_R'; let B₁ := bohr Γ_R ρ_B1
    let Rp := bohr Γ_R (ρ_R' + (2 * q : ℕ) * ρ_B1)
    let W := convG (indProb Rp) (convPow (indProb B₁) (2 * q))
    (∀ x, 0 ≤ W x) ∧ (∑ x : Vec n M, W x = 1) ∧ (∀ x ∈ R', W x = 1 / (Rp.card : ℝ)) ∧
    (∀ ξ : Vec n M, fourier W ξ = fourier (indProb Rp) ξ * (fourier (indProb B₁) ξ) ^ (2 * q)) := by
  intro R' B₁ Rp W
  have hcp (m : ℕ) : (∀ x, 0 ≤ convPow (indProb B₁) m x) ∧ (∑ x, convPow (indProb B₁) m x = 1) ∧
      ∀ x, x ∉ bohr Γ_R ((m : ℝ) * ρ_B1) → convPow (indProb B₁) m x = 0 := by
    induction m with
    | zero => exact ⟨fun _ => ite_nonneg zero_le_one le_rfl,
        by rw [convPow, sum_eq_single 0] <;> simp +contextual, fun x hx => by
          simp [convPow, show x ≠ 0 from fun h => hx (h ▸ zero_mem_bohr Γ_R (by simp))]⟩
    | succ m ih => exact ⟨fun x => convG_nonneg ih.1 (indProb_nonneg B₁) x,
        by simp [convPow, B₁, ih.2.1, bohr_nonempty Γ_R hρB1], fun x hx => sum_eq_zero fun y _ =>
          if hy : y ∈ bohr Γ_R ((m : ℝ) * ρ_B1) then
            mul_eq_zero_of_right _ (indProb_of_notMem fun hm => hx (by
              simpa [add_sub_cancel, add_one_mul] using add_mem_bohr hy hm))
          else mul_eq_zero_of_left (ih.2.2 y hy) _⟩
  obtain ⟨hnn, hsum, hsupp⟩ := hcp (2 * q)
  exact ⟨fun x => convG_nonneg (indProb_nonneg Rp) hnn x,
    by simp [W, sum_indProb (show Rp.Nonempty from bohr_nonempty Γ_R (by positivity)), hsum],
    fun x hx => by
      rw [show W x = _ from convG_comm .., convG, sum_congr rfl fun y _ =>
        if hy : y ∈ bohr Γ_R (((2 * q : ℕ) : ℝ) * ρ_B1)
        then congrArg _ (indProb_of_mem (sub_mem_bohr hx hy))
        else by simp [hsupp y hy], ← sum_mul, hsum, one_mul],
    fun ξ => by simp [W]⟩

end FourierOps

end Cslib.Combinatorics.Additive.KelleyMeka
