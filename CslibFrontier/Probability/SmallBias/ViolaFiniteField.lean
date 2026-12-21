/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF
public import CslibFrontier.Probability.SmallBias.Modular
public import CslibFrontier.Probability.StatisticalDistance
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.Data.MvPolynomial.IndividualDegreeEval
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftDerivatives
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.ComplexExpect
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Viola's Sum of Small-Bias Generators Over Arbitrary Finite Fields

This module extends Viola's degree-`d` polynomial fooling theorem from `ZMod 2`
(`CslibFrontier.Probability.SmallBias.ViolaLowDegree`, [Viola2009, §1.1, Theorem 2]) and prime
`ZMod p` to every finite field `F` (original clean-room extension to arbitrary finite fields
`𝔽_{p^s}`), built on `CslibFrontier.Probability.SmallBias.Modular`:

1. **All-finite-field Viola polynomial fooling and TV bounds:** transporting `(ι → F)` along a
   `ZMod (ringChar F)`-linear basis via `isModSmallBias_map_basis` and delegating to
   `viola_iter_foolsPhase` proves that the sum of `d` independent `ε`-biased distributions
   fools `ψ ∘ P` within `16 * ε ^ ((1 / 2) ^ (d - 1))` for every `P : MvPolynomial ι F` of total
   degree `≤ d` and every `ψ : AddChar F ℂ` (`viola_sum_fools_mvPolynomial_addChar`), yielding
   pointwise residue (`16 * (1 - 1 / |F|) * ε ^ ((1 / 2) ^ (d - 1))`) and Plancherel
   total-variation (`8 * √(|F| - 1) * ε ^ ((1 / 2) ^ (d - 1))`) bounds (`viola_sum_dist_eval_le`).
2. **Quadratic cone witness:** analyzes the uniform law `innerProdZeroPMF` on the quadratic cone
   `{∑ x_i y_i = 0} ⊆ F ^ (2 * m)` — exact cardinality (`card_innerProdZero`), exponentially small
   bias `(q - 1) / (q ^ m + q - 1)` (`isFieldSmallBias_innerProdZero`), and `1 - 1 / q ^ m`
   quadratic failure (`innerProdZero_quad_fail`).
3. **Random small-bias spaces and `(d - 1)`-summand impossibility:** establishes probabilistic
   existence of finite-field `ε`-biased spaces (`exists_fieldSmallBias_uniform_map`) and proves
   impossibility for sums of `d - 1` `ε`-biased distributions over every finite field `F`,
   `d ≥ 1`, and `ε > 0`, extending [BogdanovViola2010; Lovett2009] from `𝔽₂` (`d ≥ 2`) to
   arbitrary finite fields (`exists_fieldSmallBias_sum_pred_not_fools`).

## Main definitions

* `Cslib.Probability.ViolaFiniteField.innerProdZeroPMF`

## Main results

* `Cslib.Probability.ViolaFiniteField.viola_sum_fools_mvPolynomial_addChar`
* `Cslib.Probability.ViolaFiniteField.viola_sum_dist_eval_le`
* `Cslib.Probability.ViolaFiniteField.card_innerProdZero`
* `Cslib.Probability.ViolaFiniteField.isFieldSmallBias_innerProdZero`
* `Cslib.Probability.ViolaFiniteField.innerProdZero_quad_fail`
* `Cslib.Probability.ViolaFiniteField.exists_fieldSmallBias_uniform_map`
* `Cslib.Probability.ViolaFiniteField.exists_fieldSmallBias_sum_pred_not_fools`

## References

* [A. Bogdanov and E. Viola, *Pseudorandom Bits for Polynomials*, SIAM J. Comput. 39(6),
  2464–2486, 2010][BogdanovViola2010]
* [S. Lovett, *Unconditional Pseudorandom Generators for Low-Degree Polynomials*, Theory of
  Computing 5(3), 69–82, 2009][Lovett2009]
* [E. Viola, *The sum of `d` small-bias generators fools polynomials of degree `d`*,
  Computational Complexity 18(2), 209–217, 2009][Viola2009] (§1.1, Theorem 2 for `𝔽₂`).
-/

public section

namespace Cslib.Probability.ViolaFiniteField

open Cslib.Probability Cslib.Probability.PMF Cslib.Fourier
open Finset
open Cslib.ForMathlib.MvPolynomial (card_filter_eval_ne_zero_piFinset_of_top_monomial)
open scoped BigOperators Cslib.Probability.PMF ComplexConjugate

/-! ### Section 1: All-Finite-Field Viola Polynomial Fooling and Plancherel TV Bounds -/

private theorem sum_modSumDist_peel_last_complex {G H : Type*} [Fintype G] [Fintype H]
    [AddCommMonoid G] [AddCommMonoid H] (e : G ≃+ H) :
    ∀ {k : ℕ} (X : Fin (k + 1) → PMF G) (f : H → ℂ),
      ∑ x : G, ((modSumDist X x).toReal : ℂ) * f (e x) =
        ∑ y : H, ((modBindAdd (modSumDist fun j : Fin k => (X j.castSucc).map e)
          ((X (Fin.last k)).map e) y).toReal : ℂ) * f y
  | 0, X, f => by
    rw [modSumDist_succ, modSumDist_zero, modSumDist_zero, sum_modBindAdd_mul_complex,
      sum_modBindAdd_mul_complex]
    simp_rw [sum_pure_mul_complex, add_zero, zero_add, sum_map_mul_complex]
    rfl
  | k + 1, X, f => by
    conv_lhs => rw [modSumDist_succ, sum_modBindAdd_mul_complex]
    conv_rhs =>
      rw [sum_modBindAdd_mul_complex, modSumDist_succ, sum_modBindAdd_mul_complex,
        sum_map_mul_complex]
    refine sum_congr rfl fun x _ => congrArg _ ?_
    have ih := sum_modSumDist_peel_last_complex e (fun j : Fin (k + 1) => X j.succ)
      (fun y => f (e x + y))
    simp_rw [e.map_add]
    rw [ih, sum_modBindAdd_mul_complex]
    exact sum_congr rfl fun u _ => congrArg _ (sum_congr rfl fun v _ => by
      rw [add_assoc, Fin.succ_last])

/-- All-finite-field sum-of-`d`-small-bias PRG fooling degree-`≤ d` polynomials, extending
[Viola2009, §1.1, Theorem 2] from `𝔽₂` to arbitrary finite fields. -/
theorem viola_sum_fools_mvPolynomial_addChar {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] {d : ℕ} (X : Fin d → PMF (ι → F)) {ε : ℝ} (hε : 0 ≤ ε)
    (hX : ∀ j : Fin d, IsFieldSmallBias F ε (X j))
    {P : MvPolynomial ι F} (hP : P.totalDegree ≤ d) (ψ : AddChar F ℂ) :
    ‖(∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * ψ (MvPolynomial.eval x P)) -
        (Fintype.card (ι → F) : ℂ)⁻¹ * ∑ u : ι → F, ψ (MvPolynomial.eval u P)‖ ≤
      16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hP0 : P = MvPolynomial.C (P.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hP)
    rw [hP0]
    simp_rw [MvPolynomial.eval_C]
    rw [← Finset.sum_mul, sum_toReal_complex, one_mul, sum_const, card_univ, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℂ).mpr Fintype.card_ne_zero),
      sub_self, norm_zero]
    positivity
  let p := ringChar F
  have : CharP F p := ringChar.charP F
  have hp_ne : p ≠ 0 := CharP.ringChar_ne_zero_of_finite F
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero F p).resolve_right hp_ne⟩
  have : NeZero p := ⟨hp_ne⟩
  let : Algebra (ZMod p) F := ZMod.algebra F p
  let s := Module.finrank (ZMod p) F
  let eF : F ≃ₗ[ZMod p] (Fin s → ZMod p) := (Module.finBasis (ZMod p) F).equivFun
  let eProd : (ι → F) ≃+ (ι × Fin s → ZMod p) :=
    { toFun := fun x ij => eF (x ij.fst) ij.snd
      invFun := fun y i => eF.symm fun j => y (i, j)
      left_inv := fun x => funext fun i => eF.symm_apply_apply (x i)
      right_inv := fun y => funext fun ⟨i, j⟩ => congrFun (eF.apply_symm_apply _) j
      map_add' := fun _ _ => funext fun ⟨_, _⟩ => by simp }
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  let ℱ : Fin (k + 1) → Set ((ι × Fin s → ZMod p) → ℂ) := fun t =>
    {F_fn | ∃ Q : MvPolynomial ι F, Q.totalDegree ≤ t.val + 1 ∧
      ∀ y, F_fn y = ψ (MvPolynomial.eval (eProd.symm y) Q)}
  have hY : ∀ F_fn ∈ ℱ 0, FoolsPhase ((X (Fin.last k)).map eProd) (16 * ε) F_fn := by
    rintro F_fn ⟨Q, hQdeg, hQ⟩
    let c₀ := Q.coeff 0
    let α : ι → F := fun i => Q.coeff (Finsupp.single i 1)
    rw [FoolsPhase, sum_map_mul_complex,
      ← Fintype.sum_equiv eProd.toEquiv (fun x => F_fn (eProd x)) F_fn (fun _ => rfl),
      (Fintype.card_congr eProd.toEquiv).symm]
    have hfun (x : ι → F) : F_fn (eProd x) = ψ c₀ * ψ (∑ i : ι, α i * x i) := by
      rw [hQ (eProd x), eProd.symm_apply_apply,
        MvPolynomial.eval_eq_affine_of_totalDegree_le_one hQdeg x, AddChar.map_add_eq_mul]
    simp_rw [hfun, ← Finset.mul_sum]
    by_cases htriv : ψ = 1 ∨ α = 0
    · have h1 (x : ι → F) : ψ (∑ i : ι, α i * x i) = 1 := by
        rcases htriv with hψ1 | hα0
        · simp [hψ1]
        · simp [hα0]
      simp_rw [h1, mul_one, ← Finset.sum_mul, sum_toReal_complex, one_mul, sum_const, card_univ,
        nsmul_eq_mul, mul_one, mul_comm (ψ c₀), ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℂ).mpr Fintype.card_ne_zero), one_mul, sub_self,
        norm_zero]
      linarith
    · push Not at htriv
      rw [sum_addChar_dotProduct_eq_zero htriv.1 htriv.2, mul_zero, mul_zero, sub_zero,
        show ∑ x : ι → F, ((X (Fin.last k) x).toReal : ℂ) * (ψ c₀ * ψ (∑ i, α i * x i)) =
          ψ c₀ * ∑ x, ((X (Fin.last k) x).toReal : ℂ) * ψ (∑ i, α i * x i) by
          rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring,
        norm_mul, AddChar.norm_apply, one_mul]
      exact (hX (Fin.last k) ψ htriv.1 α htriv.2).trans (by linarith)
  have hmain := viola_iter_foolsPhase k ℱ
    (fun _ _ ⟨_, _, hQ⟩ y => by rw [hQ y]; exact (AddChar.norm_apply ψ _).le)
    (fun _ _ ⟨Q, hQdeg, hQ⟩ z => ⟨MvPolynomial.shift (eProd.symm z) Q,
      (MvPolynomial.totalDegree_shift_le _ Q).trans hQdeg, fun y => by
        dsimp only
        rw [hQ (z + y), eProd.symm.map_add, add_comm (eProd.symm z), MvPolynomial.eval_shift]; rfl⟩)
    (fun t _ ⟨Q, hQdeg, hQ⟩ z => ⟨MvPolynomial.shift (eProd.symm z) Q - Q,
      (MvPolynomial.totalDegree_shift_sub_le _ Q).trans (by dsimp at hQdeg ⊢; omega), fun y => by
        dsimp only
        rw [hQ (y + z), hQ y, Complex.star_def, ← AddChar.map_neg_eq_conj,
          ← AddChar.map_add_eq_mul, eProd.symm.map_add, map_sub, MvPolynomial.eval_shift,
          sub_eq_add_neg]; rfl⟩)
    ((X (Fin.last k)).map eProd) (fun j : Fin k => (X j.castSucc).map eProd) hY
    (fun j => isModSmallBias_map_basis eF.toAddEquiv (hX j.castSucc))
    (fun y => ψ (MvPolynomial.eval (eProd.symm y) P)) ⟨P, by simpa using hP, fun _ => rfl⟩
  rw [FoolsPhase] at hmain
  have hpeel := sum_modSumDist_peel_last_complex eProd X
    (fun y => ψ (MvPolynomial.eval (eProd.symm y) P))
  simp_rw [eProd.symm_apply_apply] at hpeel
  rw [← hpeel, (Fintype.card_congr eProd.toEquiv).symm,
    Fintype.sum_equiv eProd.symm.toEquiv (fun y => ψ (MvPolynomial.eval (eProd.symm y) P))
      (fun u => ψ (MvPolynomial.eval u P)) (fun _ => rfl)] at hmain
  simpa only [Nat.add_sub_cancel] using hmain

/-- Residue indicator (`16 * (1 - 1 / |F|)`) and Plancherel TV (`8 * √(|F| - 1)`) bounds. -/
theorem viola_sum_dist_eval_le {ι F : Type*} [Fintype ι] [DecidableEq ι]
    [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (X : Fin d → PMF (ι → F)) {ε : ℝ} (hε : 0 ≤ ε) (hX : ∀ j, IsFieldSmallBias F ε (X j))
    {P : MvPolynomial ι F} (hP : P.totalDegree ≤ d) :
    (∀ a : F,
      |(∑ x : ι → F, (modSumDist X x).toReal * (if MvPolynomial.eval x P = a then 1 else 0)) -
        (Fintype.card (ι → F) : ℝ)⁻¹ *
          ∑ u : ι → F, (if MvPolynomial.eval u P = a then (1 : ℝ) else 0)| ≤
        16 * (1 - 1 / (Fintype.card F : ℝ)) * ε ^ ((1 / 2 : ℝ) ^ (d - 1))) ∧
    dist ((modSumDist X).map fun x => MvPolynomial.eval x P)
      ((PMF.uniformOfFintype (ι → F)).map fun u => MvPolynomial.eval u P) ≤
      8 * Real.sqrt ((Fintype.card F - 1 : ℕ) : ℝ) * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
  classical
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set E : ℝ := 16 * ε ^ ((1 / 2 : ℝ) ^ (d - 1))
  let p₁ : PMF F := (modSumDist X).map fun x => MvPolynomial.eval x P
  let p₂ : PMF F := (PMF.uniformOfFintype (ι → F)).map fun u => MvPolynomial.eval u P
  let f : F → ℂ := fun a => (((p₁ a).toReal - (p₂ a).toReal : ℝ) : ℂ)
  have hf_zero : fourierCoeff f 0 = 0 := by
    rw [fourierCoeff_zero_char, Fintype.expect_eq_sum_div_card]
    simp only [f, Complex.ofReal_sub, sum_sub_distrib, sum_toReal_complex, sub_self, zero_div]
  have hf_bound (χ : AddChar F ℂ) : ‖fourierCoeff f χ‖ ≤ (q : ℝ)⁻¹ * E := by
    rw [fourierCoeff_eq_inv_mul_sum, norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum : ∑ a : F, f a * conj (χ a) =
        (∑ x : ι → F, ((modSumDist X x).toReal : ℂ) * (-χ) (MvPolynomial.eval x P)) -
          (Fintype.card (ι → F) : ℂ)⁻¹ * ∑ u : ι → F, (-χ) (MvPolynomial.eval u P) := by
      simp only [f, Complex.ofReal_sub, sub_mul, sum_sub_distrib, ← AddChar.map_neg_eq_conj]
      change (∑ a : F, ((p₁ a).toReal : ℂ) * (-χ) a) - ∑ a : F, ((p₂ a).toReal : ℂ) * (-χ) a = _
      rw [sum_map_mul_complex, sum_map_mul_complex, sum_uniformOfFintype_mul_complex]
    rw [hsum]
    exact viola_sum_fools_mvPolynomial_addChar X hε hX hP (-χ)
  have hcard_erase : #(univ.erase (0 : AddChar F ℂ)) = q - 1 := by
    rw [card_erase_of_mem (mem_univ 0), card_univ, AddChar.card_eq]
  have hcard_erase_R : (#(univ.erase (0 : AddChar F ℂ)) : ℝ) = (q : ℝ) - 1 := by
    rw [hcard_erase, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  constructor
  · intro a
    have hmap_ind (D : PMF (ι → F)) :
        ((D.map fun x => MvPolynomial.eval x P) a).toReal =
          ∑ x : ι → F, (D x).toReal * (if MvPolynomial.eval x P = a then 1 else 0) := by
      simpa only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] using
        sum_map_mul D (fun x => MvPolynomial.eval x P) (fun y => if y = a then 1 else 0)
    have hp₂ : (p₂ a).toReal = (Fintype.card (ι → F) : ℝ)⁻¹ *
        ∑ u : ι → F, (if MvPolynomial.eval u P = a then (1 : ℝ) else 0) := by
      rw [hmap_ind (PMF.uniformOfFintype (ι → F)), Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by simp [PMF.uniformOfFintype_apply]
    rw [← hmap_ind (modSumDist X), ← hp₂, ← Real.norm_eq_abs, ← Complex.norm_real]
    change ‖f a‖ ≤ _
    rw [← sum_fourierCoeff_mul_char f a, ← Finset.add_sum_erase univ _ (mem_univ 0), hf_zero,
      zero_mul, zero_add]
    calc ‖∑ χ ∈ univ.erase (0 : AddChar F ℂ), fourierCoeff f χ * χ a‖
        ≤ ∑ _χ ∈ univ.erase (0 : AddChar F ℂ), ((q : ℝ)⁻¹ * E) :=
          (norm_sum_le _ _).trans (sum_le_sum fun χ _ => by
            rw [norm_mul, AddChar.norm_apply, mul_one]; exact hf_bound χ)
      _ = ((q : ℝ) - 1) * ((q : ℝ)⁻¹ * E) := by rw [sum_const, nsmul_eq_mul, hcard_erase_R]
      _ = 16 * (1 - 1 / (q : ℝ)) * ε ^ ((1 / 2 : ℝ) ^ (d - 1)) := by
          dsimp only [E]; field_simp [hq_pos.ne']
  · rw [dist_eq]
    have hparseval : (q : ℝ)⁻¹ * ∑ a : F, ((p₁ a).toReal - (p₂ a).toReal) ^ 2 ≤
        ((q - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ * E) ^ 2 := by
      have hp := sum_norm_sq_fourierCoeff f
      rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
        ← Finset.add_sum_erase univ _ (mem_univ 0), hf_zero, norm_zero, zero_pow two_ne_zero,
        zero_add] at hp
      simp_rw [show ∀ a : F, ‖f a‖ ^ 2 = ((p₁ a).toReal - (p₂ a).toReal) ^ 2 from
        fun a => by simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs]] at hp
      rw [← hp]
      calc ∑ χ ∈ univ.erase (0 : AddChar F ℂ), ‖fourierCoeff f χ‖ ^ 2
          ≤ ∑ _χ ∈ univ.erase (0 : AddChar F ℂ), ((q : ℝ)⁻¹ * E) ^ 2 :=
            sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (hf_bound χ) 2
        _ = ((q - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ * E) ^ 2 := by
            rw [sum_const, nsmul_eq_mul, hcard_erase]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset F)
      (fun _ => (1 : ℝ)) (fun a => |(p₁ a).toReal - (p₂ a).toReal|)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
    have hsq_le : (∑ a : F, |(p₁ a).toReal - (p₂ a).toReal|) ^ 2 ≤ ((q - 1 : ℕ) : ℝ) * E ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hparseval (sq_nonneg (q : ℝ))
      have hL : (q : ℝ) ^ 2 * ((q : ℝ)⁻¹ * ∑ a : F, ((p₁ a).toReal - (p₂ a).toReal) ^ 2) =
          (q : ℝ) * ∑ a : F, ((p₁ a).toReal - (p₂ a).toReal) ^ 2 := by field_simp [hq_pos.ne']
      have hR : (q : ℝ) ^ 2 * (((q - 1 : ℕ) : ℝ) * ((q : ℝ)⁻¹ * E) ^ 2) =
          ((q - 1 : ℕ) : ℝ) * E ^ 2 := by field_simp [hq_pos.ne']
      linarith
    have hsum_le := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (sum_nonneg fun _ _ => abs_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq (show 0 ≤ E by positivity)] at hsum_le
    dsimp only [E] at hsum_le
    linarith

/-! ### Section 2: Quadratic Cone Witness -/

open scoped Classical in
/-- Uniform law on the quadratic cone `{∑ i, x_i * y_i = 0} ⊆ F ^ (2 * m)`. -/
@[expose] noncomputable def innerProdZeroPMF (F : Type*) [Semiring F] [Fintype F] (m : ℕ) :
    PMF (Fin m ⊕ Fin m → F) :=
  PMF.uniformOfFinset
    (univ.filter fun z : Fin m ⊕ Fin m → F => ∑ i : Fin m, z (.inl i) * z (.inr i) = 0)
    ⟨0, by simp⟩

private theorem ite_eq_zero_eq_inv_card_mul_sum_addChar {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a : F) :
    (if a = 0 then (1 : ℂ) else 0) = (Fintype.card F : ℂ)⁻¹ * ∑ c : F, ψ (c * a) := by
  rw [AddChar.sum_mulShift a (AddChar.IsPrimitive.of_ne_one hψ)]
  split_ifs
  · exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
  · simp

private theorem sum_addChar_innerProd {F : Type*} [Field F] [Fintype F] (m : ℕ)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ x : Fin m → F, ∑ y : Fin m → F, ψ (∑ i : Fin m, x i * y i) =
      (Fintype.card F : ℂ) ^ m := by
  classical
  have hinner (x : Fin m → F) :
      ∑ y : Fin m → F, ψ (∑ i : Fin m, x i * y i) =
        if x = 0 then (Fintype.card F : ℂ) ^ m else 0 := by
    by_cases hx : x = 0
    · subst hx; simp
    · simp only [hx, ↓reduceIte]; exact sum_addChar_dotProduct_eq_zero hψ hx
  simp_rw [hinner]
  simp

/-- Exact cardinality of the quadratic cone `{∑ i, x_i * y_i = 0} ⊆ F ^ (2 * m)` for `1 ≤ m`:
`|F| ^ (m - 1) * (|F| ^ m + |F| - 1)`. -/
theorem card_innerProdZero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) :
    #(univ.filter fun z : Fin m ⊕ Fin m → F =>
        ∑ i : Fin m, z (.inl i) * z (.inr i) = 0) =
      Fintype.card F ^ (m - 1) * (Fintype.card F ^ m + Fintype.card F - 1) := by
  classical
  set qN := Fintype.card F
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hq_neC : (qN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let eSum : (Fin m ⊕ Fin m → F) ≃ (Fin m → F) × (Fin m → F) :=
    Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) F
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one F
  apply Nat.cast_injective (R := ℂ)
  have hC : (#(univ.filter fun z : Fin m ⊕ Fin m → F =>
      ∑ i : Fin m, z (.inl i) * z (.inr i) = 0) : ℂ) =
      (qN : ℂ) ^ (m - 1) * ((qN : ℂ) ^ m + (qN : ℂ) - 1) := by
    rw [show (#(univ.filter fun z : Fin m ⊕ Fin m → F =>
        ∑ i : Fin m, z (.inl i) * z (.inr i) = 0) : ℂ) = ∑ z : Fin m ⊕ Fin m → F,
        if ∑ i : Fin m, z (.inl i) * z (.inr i) = 0 then (1 : ℂ) else 0 by simp]
    simp_rw [ite_eq_zero_eq_inv_card_mul_sum_addChar hψ₀, ← Finset.mul_sum]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ (0 : F)),
      show ∑ z : Fin m ⊕ Fin m → F, ψ₀ (0 * ∑ i : Fin m, z (.inl i) * z (.inr i)) =
        (qN : ℂ) ^ (2 * m) by simp [two_mul, pow_add, qN]]
    have hne (c : F) (hc : c ∈ univ.erase (0 : F)) :
        ∑ z : Fin m ⊕ Fin m → F, ψ₀ (c * ∑ i : Fin m, z (.inl i) * z (.inr i)) = (qN : ℂ) ^ m := by
      rw [Fintype.sum_equiv eSum (fun z => ψ₀ (c * ∑ i : Fin m, z (.inl i) * z (.inr i)))
          (fun xy => ψ₀.mulShift c (∑ i : Fin m, xy.1 i * xy.2 i)) (fun _ => rfl),
        Fintype.sum_prod_type]
      exact sum_addChar_innerProd m ((AddChar.IsPrimitive.of_ne_one hψ₀) (mem_erase.1 hc).1)
    rw [sum_congr rfl hne, sum_const, card_erase_of_mem (mem_univ (0 : F)), card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ qN), Nat.cast_one,
      show (qN : ℂ) ^ (2 * m) = (qN : ℂ) ^ m * (qN : ℂ) ^ m by rw [two_mul, pow_add],
      show (qN : ℂ) ^ m = (qN : ℂ) * (qN : ℂ) ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm]]
    field_simp [hq_neC]
    ring
  rw [hC, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ qN ^ m + qN)]
  push_cast
  rfl

/-- Exponentially small bias `(q - 1) / (q ^ m + q - 1)` for `innerProdZeroPMF F m`. -/
theorem isFieldSmallBias_innerProdZero (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    let q := (Fintype.card F : ℝ)
    IsFieldSmallBias F ((q - 1) / (q ^ m + q - 1)) (innerProdZeroPMF F m) := by
  classical
  dsimp only
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact fun _ _ α hα => False.elim (hα (Subsingleton.elim _ _))
  set qN := Fintype.card F
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : (1 : ℝ) ≤ (qN : ℝ) := by exact_mod_cast (by omega : 1 ≤ qN)
  have hden_pos : (0 : ℝ) < (qN : ℝ) ^ m + (qN : ℝ) - 1 := by linarith [one_le_pow₀ hq_ge1 (n := m)]
  let S : Finset (Fin m ⊕ Fin m → F) :=
    univ.filter fun z : Fin m ⊕ Fin m → F => ∑ i : Fin m, z (.inl i) * z (.inr i) = 0
  let eSum : (Fin m ⊕ Fin m → F) ≃ (Fin m → F) × (Fin m → F) :=
    Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) F
  have hcard_S_R : (#S : ℝ) = (qN : ℝ) ^ (m - 1) * ((qN : ℝ) ^ m + (qN : ℝ) - 1) := by
    rw [card_innerProdZero F hm, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ qN ^ m + qN)]
    push_cast
    rfl
  have hpmf_apply (z : Fin m ⊕ Fin m → F) :
      ((innerProdZeroPMF F m z).toReal : ℂ) = if z ∈ S then (#S : ℂ)⁻¹ else 0 := by
    have h : innerProdZeroPMF F m z = if z ∈ S then (#S : ENNReal)⁻¹ else 0 := by
      unfold innerProdZeroPMF
      convert PMF.uniformOfFinset_apply S ⟨0, by simp [S]⟩ z using 2
    rw [h]
    split_ifs <;> simp
  intro ψ hψ α hα
  simp_rw [hpmf_apply, ite_mul, zero_mul, sum_ite_mem, univ_inter, ← Finset.mul_sum,
    norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_S : ∑ z ∈ S, ψ (∑ i : Fin m ⊕ Fin m, α i * z i) =
      (qN : ℂ)⁻¹ * (qN : ℂ) ^ m * ∑ c ∈ univ.erase (0 : F),
        ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i))) := by
    rw [show ∑ z ∈ S, ψ (∑ i, α i * z i) = ∑ z : Fin m ⊕ Fin m → F,
        (if ∑ i : Fin m, z (.inl i) * z (.inr i) = 0 then (1 : ℂ) else 0) *
          ψ (∑ i, α i * z i) by simp [S, sum_filter]]
    simp_rw [ite_eq_zero_eq_inv_card_mul_sum_addChar hψ, mul_assoc, ← Finset.mul_sum,
      Finset.sum_mul, ← AddChar.map_add_eq_mul]
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (mem_univ (0 : F)),
      show ∑ z : Fin m ⊕ Fin m → F, ψ (0 * _ + ∑ i, α i * z i) = 0 by
        simp only [zero_mul, zero_add]; exact sum_addChar_dotProduct_eq_zero hψ hα, zero_add]
    have hc_term (c : F) (hc : c ∈ univ.erase (0 : F)) :
        ∑ z : Fin m ⊕ Fin m → F, ψ (c * (∑ i, z (.inl i) * z (.inr i)) + ∑ i, α i * z i) =
          (qN : ℂ) ^ m * ψ (-(c⁻¹ * ∑ i : Fin m, α (.inl i) * α (.inr i))) := by
      have hc0 : c ≠ 0 := (mem_erase.1 hc).1
      rw [Fintype.sum_equiv eSum _ (fun xy => ψ (c * (∑ i, xy.1 i * xy.2 i) +
          ((∑ i, α (.inl i) * xy.1 i) + ∑ i, α (.inr i) * xy.2 i)))
          (fun z => by rw [Fintype.sum_sum_type]; rfl), Fintype.sum_prod_type]
      have hcomp (x y : Fin m → F) :
          c * (∑ i, x i * y i) + ((∑ i, α (.inl i) * x i) + ∑ i, α (.inr i) * y i) =
            -(c⁻¹ * ∑ i, α (.inl i) * α (.inr i)) +
              c * ∑ i, (x i + c⁻¹ * α (.inr i)) * (y i + c⁻¹ * α (.inl i)) := by
        simp_rw [Finset.mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by field_simp [hc0]; ring
      simp_rw [hcomp, AddChar.map_add_eq_mul, ← Finset.mul_sum]
      have hshift :
          (∑ x : Fin m → F, ∑ y : Fin m → F,
            ψ (c * ∑ i, (x i + c⁻¹ * α (.inr i)) * (y i + c⁻¹ * α (.inl i)))) =
            ∑ x' : Fin m → F, ∑ y' : Fin m → F, ψ.mulShift c (∑ i, x' i * y' i) :=
        Fintype.sum_equiv (Equiv.addRight fun i => c⁻¹ * α (.inr i)) _ _ fun _ =>
          Fintype.sum_equiv (Equiv.addRight fun i => c⁻¹ * α (.inl i)) _ _ fun _ => by
            simp only [Equiv.coe_addRight, Pi.add_apply, AddChar.mulShift_apply, mul_comm]
      rw [hshift, sum_addChar_innerProd m ((AddChar.IsPrimitive.of_ne_one hψ) hc0), mul_comm]
    rw [sum_congr rfl hc_term, ← Finset.mul_sum]
  rw [hsum_S, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, Complex.norm_natCast]
  have htail : ‖∑ c ∈ univ.erase (0 : F), ψ (-(c⁻¹ * ∑ i, α (.inl i) * α (.inr i)))‖ ≤
      (qN : ℝ) - 1 :=
    (norm_sum_le _ _).trans_eq (by
      simp_rw [AddChar.norm_apply]
      rw [sum_const, card_erase_of_mem (mem_univ 0), card_univ, nsmul_eq_mul, mul_one,
        Nat.cast_sub (by omega : 1 ≤ qN), Nat.cast_one])
  calc (#S : ℝ)⁻¹ * ((qN : ℝ)⁻¹ * (qN : ℝ) ^ m * _)
      ≤ (#S : ℝ)⁻¹ * ((qN : ℝ)⁻¹ * (qN : ℝ) ^ m * ((qN : ℝ) - 1)) := by gcongr
    _ = ((qN : ℝ) - 1) / ((qN : ℝ) ^ m + (qN : ℝ) - 1) := by
        rw [hcard_S_R, show (qN : ℝ) ^ m = (qN : ℝ) * (qN : ℝ) ^ (m - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hm]]
        field_simp [hq_pos.ne', hden_pos.ne', (pow_pos hq_pos (m - 1)).ne']

/-- Quadratic fooling failure `1 - 1 / q ^ m` for `innerProdZeroPMF F m` against the inner-product
quadratic `∑ i, X (.inl i) * X (.inr i)`. -/
theorem innerProdZero_quad_fail (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    let q := (Fintype.card F : ℝ)
    let Q : MvPolynomial (Fin m ⊕ Fin m) F :=
      ∑ i : Fin m, MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i)
    Q.totalDegree ≤ 2 ∧
    (∀ ψ : AddChar F ℂ, ψ ≠ 1 →
      ‖(∑ x, ((innerProdZeroPMF F m x).toReal : ℂ) * ψ (MvPolynomial.eval x Q)) -
        (Fintype.card (Fin m ⊕ Fin m → F) : ℂ)⁻¹ * ∑ u, ψ (MvPolynomial.eval u Q)‖ =
        1 - 1 / q ^ m) := by
  classical
  dsimp only
  let Q : MvPolynomial (Fin m ⊕ Fin m) F :=
    ∑ i : Fin m, MvPolynomial.X (.inl i) * MvPolynomial.X (.inr i)
  refine ⟨by total_degree, fun ψ hψ => ?_⟩
  set qN := Fintype.card F
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hq_ge1 : (1 : ℝ) ≤ (qN : ℝ) := by exact_mod_cast (by omega : 1 ≤ qN)
  have hq_neC : (qN : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Finset (Fin m ⊕ Fin m → F) :=
    univ.filter fun z : Fin m ⊕ Fin m → F => ∑ i : Fin m, z (.inl i) * z (.inr i) = 0
  have hleft : ∑ x, ((innerProdZeroPMF F m x).toReal : ℂ) * ψ (MvPolynomial.eval x Q) = 1 := by
    have hterm (x : Fin m ⊕ Fin m → F) :
        ((innerProdZeroPMF F m x).toReal : ℂ) * ψ (MvPolynomial.eval x Q) =
          ((innerProdZeroPMF F m x).toReal : ℂ) := by
      have h : innerProdZeroPMF F m x = if x ∈ S then (#S : ENNReal)⁻¹ else 0 := by
        unfold innerProdZeroPMF
        convert PMF.uniformOfFinset_apply S ⟨0, by simp [S]⟩ x using 2
      rw [h]
      by_cases hx : x ∈ S
      · simp only [hx, ↓reduceIte, Q, map_sum, map_mul, MvPolynomial.eval_X,
          (mem_filter.1 hx).2, AddChar.map_zero_eq_one, mul_one]
      · simp [hx]
    simp_rw [hterm]
    exact sum_toReal_complex (innerProdZeroPMF F m)
  have hright : (Fintype.card (Fin m ⊕ Fin m → F) : ℂ)⁻¹ * ∑ u, ψ (MvPolynomial.eval u Q) =
      ((1 / (qN : ℝ) ^ m : ℝ) : ℂ) := by
    rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) F)
        (fun u => ψ (MvPolynomial.eval u Q))
        (fun xy => ψ (∑ i, xy.1 i * xy.2 i)) (fun u => by simp [Q]),
      Fintype.sum_prod_type, sum_addChar_innerProd m hψ,
      show Fintype.card (Fin m ⊕ Fin m → F) = qN ^ (2 * m) by simp [qN, two_mul, pow_add]]
    push_cast
    rw [two_mul, pow_add]
    field_simp [hq_neC]
    ring
  rw [hleft, hright, show (1 : ℂ) - ((1 / (qN : ℝ) ^ m : ℝ) : ℂ) =
      ((1 - 1 / (qN : ℝ) ^ m : ℝ) : ℂ) by simp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 (div_le_one_of_le₀ (one_le_pow₀ hq_ge1) (by positivity)))]

/-! ### Section 3: Random Finite-Field Small-Bias Spaces and `(d - 1)`-Summand Impossibility -/

/-- Probabilistic existence of an `ε`-biased sample space of size `M` over `Fin n → F` whenever
`4 * |F| ^ n * exp (-M * ε ^ 2 / 8) < 1`. -/
theorem exists_fieldSmallBias_uniform_map {F : Type*} [Field F] [Fintype F]
    {n M : ℕ} [NeZero M] {ε : ℝ} (hε : 0 ≤ ε)
    (hbound : 4 * (Fintype.card F : ℝ) ^ n * Real.exp (-(M : ℝ) * ε ^ 2 / 8) < 1) :
    ∃ s : Fin M → Fin n → F,
      IsFieldSmallBias F ε ((PMF.uniformOfFintype (Fin M)).map s) := by
  classical
  obtain ⟨ψ₀, hψ₀⟩ := exists_addChar_ne_one F
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have htail_proj (α : Fin n → F) (hα : α ≠ 0) (L : ℂ →ₗ[ℝ] ℝ)
      (hL : ∀ z : ℂ, |L z| ≤ ‖z‖) :
      (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ *
        (#(univ.filter fun s : Fin M → Fin n → F =>
          ε / 2 ≤ |(∑ j : Fin M, L (ψ₀ (∑ i : Fin n, α i * s j i))) / (M : ℝ)|) : ℝ) ≤
        2 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
    let g (x : Fin n → F) : ℝ := L (ψ₀ (∑ i : Fin n, α i * x i))
    have hg_mean : 𝔼 x : Fin n → F, g x = 0 := by
      rw [Fintype.expect_eq_sum_div_card]
      have hsum : ∑ x : Fin n → F, g x = 0 := by
        simpa only [g, map_sum, map_zero] using congrArg L (sum_addChar_dotProduct_eq_zero hψ₀ hα)
      simp [hsum]
    have hhoeff := uniform_abs_sum_div_sub_expect_ge_le (m := M) (NeZero.pos M) g
      (fun x => (hL _).trans_eq (AddChar.norm_apply ψ₀ _)) (γ := ε / 2) (by positivity)
    rw [ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) (by positivity),
      toOuterMeasure_uniformOfFintype_toReal,
      show -((M : ℝ) * (ε / 2) ^ 2) / 2 = -(M : ℝ) * ε ^ 2 / 8 by ring] at hhoeff
    simpa only [g, hg_mean, sub_zero, Set.mem_ofPred_eq, div_eq_inv_mul] using hhoeff
  let Bad (α : Fin n → F) : Finset (Fin M → Fin n → F) :=
    univ.filter fun s => ε < ‖(M : ℂ)⁻¹ * ∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i)‖
  have hBad_le (α : Fin n → F) (hα : α ∈ univ.erase (0 : Fin n → F)) :
      (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#(Bad α) : ℝ) ≤
        4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by
    have hsub : Bad α ⊆
        (univ.filter fun s : Fin M → Fin n → F =>
          ε / 2 ≤ |(∑ j, Complex.reCLM.toLinearMap (ψ₀ (∑ i, α i * s j i))) / (M : ℝ)|) ∪
        (univ.filter fun s : Fin M → Fin n → F =>
          ε / 2 ≤ |(∑ j, Complex.imCLM.toLinearMap (ψ₀ (∑ i, α i * s j i))) / (M : ℝ)|) := by
      intro s hs
      simp only [Bad, mem_union, mem_filter, mem_univ, true_and] at hs ⊢
      rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_eq_div] at hs
      have htri := Complex.norm_le_abs_re_add_abs_im (∑ j : Fin M, ψ₀ (∑ i : Fin n, α i * s j i))
      simp only [Complex.re_sum, Complex.im_sum] at htri
      by_contra hnot
      push Not at hnot
      change |(∑ j : Fin M, (ψ₀ (∑ i : Fin n, α i * s j i)).re) / (M : ℝ)| < ε / 2 ∧
        |(∑ j : Fin M, (ψ₀ (∑ i : Fin n, α i * s j i)).im) / (M : ℝ)| < ε / 2 at hnot
      simp only [abs_div, abs_of_pos hM_pos, div_lt_iff₀ hM_pos] at hnot
      rw [lt_div_iff₀ hM_pos] at hs
      linarith
    have hcard : (#(Bad α) : ℝ) ≤
        (#(univ.filter fun s : Fin M → Fin n → F =>
          ε / 2 ≤ |(∑ j, Complex.reCLM.toLinearMap (ψ₀ (∑ i, α i * s j i))) / (M : ℝ)|) : ℝ) +
        (#(univ.filter fun s : Fin M → Fin n → F =>
          ε / 2 ≤ |(∑ j, Complex.imCLM.toLinearMap (ψ₀ (∑ i, α i * s j i))) / (M : ℝ)|) : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hmul := mul_le_mul_of_nonneg_left hcard
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card (Fin M → Fin n → F))))
    rw [mul_add] at hmul
    have h1 := htail_proj α (mem_erase.1 hα).1 Complex.reCLM.toLinearMap Complex.abs_re_le_norm
    have h2 := htail_proj α (mem_erase.1 hα).1 Complex.imCLM.toLinearMap Complex.abs_im_le_norm
    linarith
  let AllBad := (univ.erase (0 : Fin n → F)).biUnion Bad
  have hAllBad_lt : #AllBad < Fintype.card (Fin M → Fin n → F) := by
    have htot_pos : (0 : ℝ) < Fintype.card (Fin M → Fin n → F) := Nat.cast_pos.mpr Fintype.card_pos
    have hfrac : (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#AllBad : ℝ) < 1 :=
      calc _ ≤ ∑ α ∈ univ.erase (0 : Fin n → F),
              (Fintype.card (Fin M → Fin n → F) : ℝ)⁻¹ * (#(Bad α) : ℝ) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _α ∈ univ.erase (0 : Fin n → F), (4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8)) :=
            sum_le_sum hBad_le
        _ ≤ (Fintype.card F : ℝ) ^ n * (4 * Real.exp (-(M : ℝ) * ε ^ 2 / 8)) := by
            rw [sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (card_erase_le.trans_eq (by simp : Fintype.card (Fin n → F) = _))
        _ = 4 * (Fintype.card F : ℝ) ^ n * Real.exp (-(M : ℝ) * ε ^ 2 / 8) := by ring
        _ < 1 := hbound
    rw [inv_mul_eq_div, div_lt_one htot_pos] at hfrac
    exact_mod_cast hfrac
  obtain ⟨s, _, hs⟩ : ∃ s ∈ (univ : Finset (Fin M → Fin n → F)), s ∉ AllBad :=
    exists_mem_notMem_of_card_lt_card (by simpa using hAllBad_lt)
  refine ⟨s, isFieldSmallBias_of_single_addChar ψ₀ fun α hα => ?_⟩
  rw [sum_map_mul_complex, sum_uniformOfFintype_mul_complex, Fintype.card_fin]
  have hnot : s ∉ Bad α := fun h => hs (mem_biUnion.mpr ⟨α, mem_erase.mpr ⟨hα, mem_univ α⟩, h⟩)
  simpa [Bad] using hnot

private theorem sum_modSumDist_map_eq_one_of_eq_one {α G : Type*} [Fintype α] [Nonempty α]
    [Fintype G] [AddCommMonoid G] (s : α → G) :
    ∀ {k : ℕ} (f : G → ℂ),
      (∀ t : Fin k → α, f (∑ j : Fin k, s (t j)) = 1) →
      ∑ x : G, ((modSumDist (fun _ : Fin k => (PMF.uniformOfFintype α).map s) x).toReal : ℂ) *
        f x = 1
  | 0, f, hf => by
    rw [modSumDist_zero, sum_pure_mul_complex]
    simpa using hf Fin.elim0
  | k + 1, f, hf => by
    rw [modSumDist_succ, sum_modBindAdd_mul_complex, sum_map_mul_complex,
      sum_uniformOfFintype_mul_complex]
    have hinner (a : α) :
        ∑ y : G, ((modSumDist (fun _ : Fin k => (PMF.uniformOfFintype α).map s) y).toReal : ℂ) *
          f (s a + y) = 1 :=
      sum_modSumDist_map_eq_one_of_eq_one s (fun y => f (s a + y)) fun t => by
        simpa [Fin.sum_univ_succ] using hf (Fin.cons a t)
    simp_rw [hinner, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Uniform character bias upper bound `1 - ((q - 1) / q) ^ (d - 1)` for any multilinear
degree-`≤ d` polynomial with a nonzero degree-`d` monomial. -/
private theorem norm_uniform_multilinear_le {F : Type*} [Field F] [Fintype F]
    {n d : ℕ} (hd : 1 ≤ d) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    (P : MvPolynomial (Fin n) F) (S : Finset (Fin n)) (hS : #S = d)
    (hml : ∀ s ∈ P.support, ∀ i, s i ≤ 1)
    (hdeg : ∀ s ∈ P.support, (s.sum fun _ e => e) ≤ d)
    (hcoeff : P.coeff (∑ i ∈ S, Finsupp.single i 1) ≠ 0) :
    ‖(Fintype.card (Fin n → F) : ℂ)⁻¹ * ∑ u : Fin n → F, ψ (MvPolynomial.eval u P)‖ ≤
      1 - (((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (d - 1) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < #S)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt (Fin.pos i₀))
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 i₀
  let P' : MvPolynomial (Fin (m + 1)) F := MvPolynomial.rename σ P
  let f : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m P'
  let Q : MvPolynomial (Fin m) F := f.coeff 1
  let R : MvPolynomial (Fin m) F := f.coeff 0
  have hP'_coeff (t : Fin (m + 1) →₀ ℕ) : P'.coeff t = P.coeff (Finsupp.mapDomain σ t) := by
    simpa [P', show Finsupp.mapDomain σ (Finsupp.mapDomain σ t) = t from
      Finsupp.ext fun i => by simp [Finsupp.mapDomain_equiv_apply, σ]] using
      MvPolynomial.coeff_rename_mapDomain σ σ.injective P (Finsupp.mapDomain σ t)
  have hf_deg : f.natDegree ≤ 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun j hj =>
    MvPolynomial.ext _ _ fun t => by
      rw [MvPolynomial.finSuccEquiv_coeff_coeff, hP'_coeff, AddMonoidAlgebra.coeff_zero]
      by_contra hne
      have hle := hml _ (MvPolynomial.mem_support_iff.2 hne) i₀
      rw [Finsupp.mapDomain_equiv_apply, show σ.symm i₀ = 0 by simp [σ], Finsupp.cons_zero] at hle
      omega
  have heval_split (a : F) (v : Fin m → F) :
      MvPolynomial.eval (Fin.cons a v) P' = a * MvPolynomial.eval v Q + MvPolynomial.eval v R := by
    rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_eq_sum_range' (n := 2)
        (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hf_deg)),
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Polynomial.coeff_map, pow_zero, mul_one, pow_one, Q, R]
    ring
  let S' : Finset (Fin m) := univ.filter fun j : Fin m => σ j.succ ∈ S
  have hS'_card : #S' = k := by
    have hcard := congrArg Finset.card (show S'.map ⟨Fin.succ, Fin.succ_injective m⟩ ∪ {0} =
        S.map σ.toEmbedding from Finset.ext fun i => by
          rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [S', hi₀, σ])
    rw [card_union_of_disjoint (by simp), card_map, card_singleton, card_map, hS] at hcard
    omega
  have hQ_supp (t : Fin m →₀ ℕ) (ht : t ∈ Q.support) :
      (∀ j, t j ≤ 1) ∧ (t.sum fun _ e => e) ≤ k := by
    have hmem : Finsupp.mapDomain σ (Finsupp.cons 1 t) ∈ P.support := MvPolynomial.mem_support_iff.2
      (by simpa [Q, f, MvPolynomial.finSuccEquiv_coeff_coeff, hP'_coeff] using
        MvPolynomial.mem_support_iff.1 ht)
    have hsum := hdeg _ hmem
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_cons] at hsum
    exact ⟨fun j => by simpa [Finsupp.mapDomain_equiv_apply] using hml _ hmem (σ j.succ), by omega⟩
  have hQ_coeff : Q.coeff (∑ j ∈ S', Finsupp.single j 1) ≠ 0 := by
    dsimp only [Q, f]
    rw [MvPolynomial.finSuccEquiv_coeff_coeff, hP'_coeff]
    convert hcoeff using 2
    ext i
    rw [Finsupp.mapDomain_equiv_apply, show σ.symm i = σ i from rfl]
    rcases Fin.eq_zero_or_eq_succ (σ i) with h0 | ⟨j, hj⟩
    · obtain rfl : i = i₀ := by simpa [σ] using congrArg σ h0
      simp [h0, hi₀, sum_apply, Finsupp.single_apply]
    · simp [hj, show j ∈ S' ↔ i ∈ S by simp [S', ← hj, σ], sum_apply, Finsupp.single_apply]
  have hQ_nz : (Fintype.card F - 1) ^ k * Fintype.card F ^ (m - k) ≤
      #(univ.filter fun v : Fin m → F => MvPolynomial.eval v Q ≠ 0) := by
    simpa only [Fintype.piFinset_univ, prod_const, card_univ, Fintype.card_fin, hS'_card] using
      card_filter_eval_ne_zero_piFinset_of_top_monomial (univ : Finset F) S' (p := Q)
        (d := fun _ => 1) (fun j _ => MvPolynomial.degreeOf_le_iff.2 fun t ht => (hQ_supp t ht).1 j)
        ((Finset.sup_le fun t ht => (hQ_supp t ht).2).trans_eq (by simp [hS'_card])) hQ_coeff
  have hsum_split : ∑ u : Fin (m + 1) → F, ψ (MvPolynomial.eval u P) =
      ∑ v : Fin m → F,
        if MvPolynomial.eval v Q = 0 then (Fintype.card F : ℂ) * ψ (MvPolynomial.eval v R)
        else 0 := by
    rw [Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ => F) σ) _ (fun u => ψ (P'.eval u))
        (fun u => by
          simpa [P', MvPolynomial.eval_rename] using congrArg (fun g => ψ (MvPolynomial.eval g P))
            (funext fun i => by simp [σ])),
      ← Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (m + 1) => F)
        (fun av => ψ (av.1 * MvPolynomial.eval av.2 Q + MvPolynomial.eval av.2 R)) _
        (fun av => congrArg ψ (heval_split av.1 av.2).symm),
      Fintype.sum_prod_type_right]
    refine sum_congr rfl fun v _ => by
      by_cases hQv : MvPolynomial.eval v Q = 0 <;>
        simp [hQv, AddChar.map_add_eq_mul, ← Finset.sum_mul,
          AddChar.sum_mulShift _ (AddChar.IsPrimitive.of_ne_one hψ)]
  set qN := Fintype.card F
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let ZeroV := univ.filter fun v : Fin m → F => MvPolynomial.eval v Q = 0
  have hnorm_sum : ‖∑ v : Fin m → F, if MvPolynomial.eval v Q = 0 then
      (qN : ℂ) * ψ (MvPolynomial.eval v R) else 0‖ ≤
      (qN : ℝ) * ((qN : ℝ) ^ m - ((qN - 1 : ℕ) : ℝ) ^ k * (qN : ℝ) ^ (m - k)) := by
    have hcomp : #ZeroV + #(univ.filter fun v : Fin m → F => MvPolynomial.eval v Q ≠ 0) = qN ^ m :=
      (card_filter_add_card_filter_not (s := (univ : Finset (Fin m → F)))
        (p := fun v => MvPolynomial.eval v Q = 0)).trans (by simp [qN])
    have hzeroR : (#ZeroV : ℝ) + ((qN - 1 : ℕ) : ℝ) ^ k * (qN : ℝ) ^ (m - k) ≤ (qN : ℝ) ^ m := by
      exact_mod_cast (by omega : #ZeroV + (qN - 1) ^ k * qN ^ (m - k) ≤ qN ^ m)
    refine le_trans (b := (qN : ℝ) * (#ZeroV : ℝ)) ((norm_sum_le _ _).trans_eq (by
      simp_rw [apply_ite norm, norm_mul, Complex.norm_natCast, AddChar.norm_apply, mul_one,
        norm_zero, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      rfl)) (mul_le_mul_of_nonneg_left (by linarith) hq_pos.le)
  rw [hsum_split, norm_mul, norm_inv, Complex.norm_natCast, Nat.add_sub_cancel,
    Fintype.card_fun, Fintype.card_fin, pow_succ', Nat.cast_mul, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left hnorm_sum (by positivity)).trans_eq ?_
  rw [show (qN : ℝ) ^ m = (qN : ℝ) ^ k * (qN : ℝ) ^ (m - k) by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_succ_le_succ
      (hS.symm.trans_le ((card_le_univ S).trans_eq (Fintype.card_fin _))))], div_pow]
  field_simp [hq_pos.ne', (pow_pos hq_pos _).ne']
  rfl

/-- Linear-algebraic multilinear annihilator: any subset `Supp ⊆ F ^ n` with `#Supp < C(n, d)` is
annihilated by a nonzero homogeneous degree-`d` multilinear polynomial. -/
private theorem exists_multilinear_annihilator {F : Type*} [Field F] {n d : ℕ}
    (Supp : Finset (Fin n → F)) (hSupp : #Supp < n.choose d) :
    ∃ (P : MvPolynomial (Fin n) F) (S₀ : Finset (Fin n)),
      #S₀ = d ∧ (∀ t ∈ P.support, ∀ i, t i ≤ 1) ∧
      (∀ t ∈ P.support, (t.sum fun _ e => e) ≤ d) ∧
      P.coeff (∑ i ∈ S₀, Finsupp.single i 1) ≠ 0 ∧
      ∀ x ∈ Supp, MvPolynomial.eval x P = 0 := by
  classical
  let Dom := {S : Finset (Fin n) // #S = d}
  have hDom_card : Fintype.card Dom = n.choose d := by
    rw [Fintype.card_subtype, show (univ.filter fun S : Finset (Fin n) => #S = d) =
      (univ : Finset (Fin n)).powersetCard d by ext S; simp [mem_powersetCard],
      card_powersetCard, card_univ, Fintype.card_fin]
  let ev : (Dom → F) →ₗ[F] (Supp → F) :=
    { toFun := fun c x => ∑ S : Dom, c S * ∏ i ∈ S.val, x.val i
      map_add' := fun _ _ => funext fun _ => by simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun _ _ => funext fun _ => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hker_ne : LinearMap.ker ev ≠ ⊥ := fun hbot => by
    have hrn := LinearMap.finrank_range_add_finrank_ker ev
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, hDom_card] at hrn
    have hle : Module.finrank F (LinearMap.range ev) ≤ #Supp :=
      (Submodule.finrank_le _).trans_eq
        (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe])
    omega
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨S₀, hS₀_ne⟩ := Function.ne_iff.mp hc_ne
  let P : MvPolynomial (Fin n) F :=
    ∑ S : Dom, MvPolynomial.monomial (∑ i ∈ S.val, Finsupp.single i 1) (c S)
  have hP_supp (t : Fin n →₀ ℕ) (ht : t ∈ P.support) :
      ∃ S : Dom, t = ∑ i ∈ S.val, Finsupp.single i 1 := by
    by_contra hall
    push Not at hall
    apply MvPolynomial.mem_support_iff.mp ht
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact sum_eq_zero fun S _ => ite_eq_right fun heq => hall S heq
  refine ⟨P, S₀.val, S₀.property, fun t ht i => ?_, fun t ht => ?_, ?_, fun x hx => ?_⟩
  · obtain ⟨S, rfl⟩ := hP_supp t ht
    simp only [sum_apply, Finsupp.single_apply, sum_ite_eq]
    split_ifs <;> omega
  · obtain ⟨S, rfl⟩ := hP_supp t ht
    rw [Finsupp.sum_of_support_subset _ (subset_univ _) _ (fun _ _ => rfl)]
    simp [sum_apply, Finsupp.single_apply, sum_ite_eq, S.property]
  · have hmon_inj : Function.Injective (fun S : Dom => ∑ i ∈ S.val, Finsupp.single i (1 : ℕ)) :=
      fun S₁ S₂ heq => Subtype.ext (Finset.ext fun i => by
        have hi := congrArg (fun f : Fin n →₀ ℕ => f i) heq
        simp only [sum_apply, Finsupp.single_apply, sum_ite_eq] at hi
        by_cases h1 : i ∈ S₁.val <;> by_cases h2 : i ∈ S₂.val <;> simp [h1, h2] at hi ⊢)
    rw [show P.coeff (∑ i ∈ S₀.val, Finsupp.single i 1) = c S₀ by
      simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [sum_eq_single S₀ (fun S _ hne => ite_eq_right fun h => hne (hmon_inj h.symm))
        (fun h => absurd (mem_univ S₀) h)]
      simp]
    exact hS₀_ne
  · have heval : MvPolynomial.eval x P = ∑ S : Dom, c S * ∏ i ∈ S.val, x i := by
      simp only [P, map_sum, MvPolynomial.eval_monomial]
      refine sum_congr rfl fun S _ => congrArg _ ?_
      rw [Finsupp.prod_of_support_subset _ (subset_univ _) _ (fun _ _ => pow_zero _)]
      simp [sum_apply, Finsupp.single_apply, sum_ite_eq]
    rw [heval]
    exact congrFun (LinearMap.mem_ker.mp hc_ker) ⟨x, hx⟩

/-- All-`(F, d ≥ 1, ε > 0)` `(d - 1)`-summand impossibility, extending
[BogdanovViola2010; Lovett2009] from `𝔽₂` (`d ≥ 2`) to arbitrary finite fields. -/
theorem exists_fieldSmallBias_sum_pred_not_fools (F : Type*) [Field F] [Fintype F]
    {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε0 : 0 < ε) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∃ (n : ℕ) (D : PMF (Fin n → F)) (P : MvPolynomial (Fin n) F),
      IsFieldSmallBias F ε D ∧ P.totalDegree ≤ d ∧
      (((Fintype.card F - 1 : ℕ) : ℝ) / (Fintype.card F : ℝ)) ^ (d - 1) ≤
        ‖(∑ x : Fin n → F,
            ((modSumDist (fun _ : Fin (d - 1) => D) x).toReal : ℂ) * ψ (MvPolynomial.eval x P)) -
          (Fintype.card (Fin n → F) : ℂ)⁻¹ * ∑ u : Fin n → F, ψ (MvPolynomial.eval u P)‖ := by
  classical
  set qN := Fintype.card F
  have hq2 : 2 ≤ qN := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (qN : ℝ) := Nat.cast_pos.mpr (by omega)
  let C : ℕ := ⌈8 * (Real.log (qN : ℝ) + Real.log 5) / ε ^ 2⌉₊ + 1
  let n : ℕ := max (2 * d) ((2 * C) ^ (d - 1) * Nat.factorial d * 2 ^ d + 1)
  have hn_2d : 2 * d ≤ n := le_max_left _ _
  have hn_big : (2 * C) ^ (d - 1) * Nat.factorial d * 2 ^ d < n :=
    Nat.lt_of_succ_le (le_max_right _ _)
  let M : ℕ := C * (n + 1)
  have : NeZero M := ⟨(Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)).ne'⟩
  have hhoeff : 4 * (qN : ℝ) ^ n * Real.exp (-(M : ℝ) * ε ^ 2 / 8) < 1 := by
    have hlogq : 0 ≤ Real.log (qN : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ qN))
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hC_ge : 8 * (Real.log (qN : ℝ) + Real.log 5) ≤ (C : ℝ) * ε ^ 2 :=
      (div_le_iff₀ (pow_pos hε0 2)).mp ((Nat.le_ceil _).trans (by simp [C]))
    have hM_ge : (n : ℝ) * Real.log (qN : ℝ) + Real.log 5 ≤ (M : ℝ) * ε ^ 2 / 8 := by
      have hM_cast : (M : ℝ) = (C : ℝ) * ((n : ℝ) + 1) := by simp [M]
      rw [hM_cast]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h45 : 4 * (qN : ℝ) ^ n < Real.exp ((M : ℝ) * ε ^ 2 / 8) :=
      (by linarith [pow_pos hq_pos n] : 4 * (qN : ℝ) ^ n < 5 * (qN : ℝ) ^ n).trans_le (by
        rw [show (5 : ℝ) * (qN : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log (qN : ℝ) + Real.log 5) by
          rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5), Real.exp_natCast_mul,
            Real.exp_log hq_pos, mul_comm]]
        exact Real.exp_le_exp.mpr hM_ge)
    rw [show -(M : ℝ) * ε ^ 2 / 8 = -((M : ℝ) * ε ^ 2 / 8) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact h45
  obtain ⟨s, hs_bias⟩ := exists_fieldSmallBias_uniform_map (M := M) hε0.le hhoeff
  let D : PMF (Fin n → F) := (PMF.uniformOfFintype (Fin M)).map s
  let Supp : Finset (Fin n → F) :=
    (univ : Finset (Fin (d - 1) → Fin M)).image fun t => ∑ j : Fin (d - 1), s (t j)
  have hSupp_lt : #Supp < n.choose d := by
    have hSupp_le : #Supp ≤ M ^ (d - 1) := card_image_le.trans_eq (by simp)
    have hM_le : M ≤ 2 * C * n := by
      have : 1 ≤ n := by omega
      dsimp only [M]
      nlinarith
    have hhalf (k : ℕ) (hk : k ≤ d) : n ^ k ≤ 2 ^ k * n.descFactorial k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.descFactorial_succ, pow_succ, pow_succ]
        exact (Nat.mul_le_mul (ih (by omega)) (by omega : n ≤ 2 * (n - k))).trans_eq (by ring)
    have hchoose_ge : n ^ d ≤ n.choose d * Nat.factorial d * 2 ^ d :=
      (hhalf d le_rfl).trans_eq (by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring)
    have hpow_lt : M ^ (d - 1) * Nat.factorial d * 2 ^ d < n ^ d :=
      calc M ^ (d - 1) * Nat.factorial d * 2 ^ d
          ≤ ((2 * C) ^ (d - 1) * Nat.factorial d * 2 ^ d) * n ^ (d - 1) :=
            (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              ((Nat.pow_le_pow_left hM_le _).trans_eq (mul_pow _ _ _)))).trans_eq (by ring)
        _ < n * n ^ (d - 1) := Nat.mul_lt_mul_of_pos_right hn_big (pow_pos (by omega) _)
        _ = n ^ d := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    exact Nat.lt_of_mul_lt_mul_right (a := Nat.factorial d * 2 ^ d) (by
      calc #Supp * (Nat.factorial d * 2 ^ d)
          ≤ M ^ (d - 1) * Nat.factorial d * 2 ^ d := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSupp_le)
        _ < n ^ d := hpow_lt
        _ ≤ n.choose d * (Nat.factorial d * 2 ^ d) := by rw [← mul_assoc]; exact hchoose_ge)
  obtain ⟨P, S₀, hS₀, hP_ml, hP_deg_s, hP_coeff, hP_vanish⟩ :=
    exists_multilinear_annihilator Supp hSupp_lt
  have hleft_one := sum_modSumDist_map_eq_one_of_eq_one s (k := d - 1)
    (fun x => ψ (MvPolynomial.eval x P)) fun t => by
      rw [hP_vanish _ (mem_image.mpr ⟨t, mem_univ t, rfl⟩), AddChar.map_zero_eq_one]
  have hright_le := norm_uniform_multilinear_le (by omega : 1 ≤ d) hψ P S₀ hS₀
    hP_ml hP_deg_s hP_coeff
  refine ⟨n, D, P, hs_bias, Finset.sup_le hP_deg_s, ?_⟩
  rw [hleft_one]
  have hrev := norm_sub_norm_le (1 : ℂ)
    ((Fintype.card (Fin n → F) : ℂ)⁻¹ * ∑ u : Fin n → F, ψ (MvPolynomial.eval u P))
  rw [norm_one] at hrev
  linarith

end Cslib.Probability.ViolaFiniteField
