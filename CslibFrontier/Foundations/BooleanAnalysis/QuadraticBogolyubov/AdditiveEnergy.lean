/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.Product
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Energy and Robust Linear Bogolyubov over `𝔽₂ⁿ`

This module builds the Fourier and additive-combinatorial primitives over `𝔽₂ⁿ = Fin n → ZMod 2`
atop `Cslib.Fourier` (`fourierCoeff`, `zmodPiChar`) and `QuadraticVariety`:

1. **Fourier bridge (`zmodPiChar_zmod2_apply`, `fourierCoeff_zmod2_eq`):** identifies
   `Cslib.Fourier.zmodPiChar α x` with `zmod2SignC (α ⬝ᵥ x)`.
2. **Robust Linear Bogolyubov Lemma (`robust_linear_bogolyubov`, Lemma 5.6 / `lem:rob_Bog` of
   ECCC TR26-360 / arXiv:2612.09000):** any dense set `A ⊆ 𝔽₂ⁿ` (`|A| ≥ α 2ⁿ`) has a large
   subspace `U = R^⊥` of dimension at least `n - 4 / α³` whose every element `u ∈ U` has at
   least `α⁵ 2^(3n)` four-fold additive representations `x₁ + x₂ + x₃ + x₄ = u` in `A⁴`.

## Main definitions

* `Cslib.BooleanAnalysis.QuadraticBogolyubov.fourSumCount`: number of quadruples
  `(x₀, x₁, x₂, x₃) ∈ A⁴` summing to `u`.
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.annihilatorSubmodule`: orthogonal complement
  `{u | ∀ r ∈ R, u ⬝ᵥ r = 0}`.

## Main results

* `zmodPiChar_zmod2_apply`: `Cslib.Fourier.zmodPiChar α x = zmod2SignC (dotProduct α x)`.
* `robust_linear_bogolyubov` (Lemma 5.6 / `lem:rob_Bog` of TR26-360).

## References

* D. Castro-Silva, A. Golovnev, T. Gur, and J. Wolf, *A Quadratic Bogolyubov Theorem and Quantum
  Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000 (Dec 2026), §5.3.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate Pointwise

/-! ### Bridge between `Cslib.Fourier.zmodPiChar` and `zmod2SignC` -/

/-- On `ZMod 2`, Mathlib's `ZMod.stdAddChar` agrees with `zmod2SignC`. -/
private theorem stdAddChar_zmod2 (a : ZMod 2) : ZMod.stdAddChar a = zmod2SignC a := by
  rcases ZMod.eq_zero_or_one a with rfl | rfl
  · simp [AddChar.map_zero_eq_one]
  · simp only [zmod2SignC_one]
    have hsq : ZMod.stdAddChar (1 : ZMod 2) * ZMod.stdAddChar (1 : ZMod 2) = 1 := by
      rw [← AddChar.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 by decide, AddChar.map_zero_eq_one]
    have hne : ZMod.stdAddChar (1 : ZMod 2) ≠ 1 := by
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 2))]
      exact ZMod.injective_stdAddChar.ne (by decide)
    exact (mul_self_eq_one_iff.mp hsq).resolve_left hne

/-- On `Fin n → ZMod 2`, `Cslib.Fourier.zmodPiChar α x` equals `zmod2SignC (α ⬝ᵥ x)`. -/
@[simp, scoped grind =]
theorem zmodPiChar_zmod2_apply {n : ℕ} (α x : Fin n → ZMod 2) :
    zmodPiChar α x = zmod2SignC (dotProduct α x) := by
  rw [zmodPiChar_apply, stdAddChar_zmod2]
  rfl

/-- Fourier coefficient on `𝔽₂ⁿ` written explicitly with `zmod2SignC`. -/
theorem fourierCoeff_zmod2_eq {n : ℕ} (f : (Fin n → ZMod 2) → ℂ) (α : Fin n → ZMod 2) :
    fourierCoeff f (zmodPiChar α) = 𝔼 x : Fin n → ZMod 2, f x * zmod2SignC (dotProduct α x) := by
  simp [fourierCoeff_apply]

/-- Injectivity of `zmod2SignC` on `ZMod 2`. -/
theorem zmod2SignC_injective : Function.Injective zmod2SignC := by
  intro a b h
  rcases ZMod.eq_zero_or_one a with rfl | rfl <;> rcases ZMod.eq_zero_or_one b with rfl | rfl
  · rfl
  · simp only [zmod2SignC_zero, zmod2SignC_one] at h
    norm_num at h
  · simp only [zmod2SignC_zero, zmod2SignC_one] at h
    norm_num at h
  · rfl

/-! ### Robust Linear Bogolyubov Lemma (Lemma 5.6 / `lem:rob_Bog` of TR26-360) -/

/-- Number of 4-tuples `(x₀, x₁, x₂, x₃) ∈ A⁴` summing to `u ∈ 𝔽₂ⁿ`. -/
def fourSumCount {n : ℕ} (A : Finset (Fin n → ZMod 2)) (u : Fin n → ZMod 2) : ℕ :=
  (univ.filter fun t : Fin 4 → (Fin n → ZMod 2) =>
    (∀ i, t i ∈ A) ∧ t 0 + t 1 + t 2 + t 3 = u).card

/-- Orthogonal annihilator subspace `{u ∈ 𝔽₂ⁿ | ∀ r ∈ R, u ⬝ᵥ r = 0}` of a finite set `R`,
defined via `Cslib.BitString.orthogonal`. -/
def annihilatorSubmodule {n : ℕ} (R : Finset (Fin n → ZMod 2)) :
    Submodule (ZMod 2) (Fin n → ZMod 2) :=
  Cslib.BitString.orthogonal (Submodule.span (ZMod 2) (R : Set (Fin n → ZMod 2)))

/-- Membership characterization for `annihilatorSubmodule`. -/
@[simp, scoped grind =]
theorem mem_annihilatorSubmodule {n : ℕ} {R : Finset (Fin n → ZMod 2)} {u : Fin n → ZMod 2} :
    u ∈ annihilatorSubmodule R ↔ ∀ r ∈ R, dotProduct u r = 0 := by
  simp only [annihilatorSubmodule, Cslib.BitString.mem_orthogonal]
  refine ⟨fun h r hr => by rw [dotProduct_comm]; exact h r (Submodule.subset_span hr),
    fun h x hx => ?_⟩
  rw [Submodule.mem_span_finset] at hx
  obtain ⟨f, _, rfl⟩ := hx
  rw [sum_dotProduct]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [smul_dotProduct, dotProduct_comm, h r hr, smul_zero]

/-- Dimension lower bound for an annihilator subspace:
`n ≤ finrank (annihilatorSubmodule R) + |R|`. -/
private theorem finrank_annihilatorSubmodule_add_card_ge {n : ℕ} (R : Finset (Fin n → ZMod 2)) :
    n ≤ Module.finrank (ZMod 2) (annihilatorSubmodule R) + R.card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have horth := Cslib.BitString.finrank_orthogonal_add_finrank
    (Submodule.span (ZMod 2) (R : Set (Fin n → ZMod 2)))
  have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (R : Set (Fin n → ZMod 2))) ≤
      R.card := by
    simpa using finrank_span_le_card (R := ZMod 2) (R : Set (Fin n → ZMod 2))
  rw [Fintype.card_fin] at horth
  change n ≤ Module.finrank (ZMod 2)
    (Cslib.BitString.orthogonal (Submodule.span (ZMod 2) (R : Set (Fin n → ZMod 2)))) + R.card
  omega

/-- Fourth power of a Fourier coefficient of `indicatorC A` expanded as a 4-tuple expectation. -/
private theorem fourierCoeff_indicator_pow_four_eq_expect {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (r : Fin n → ZMod 2) :
    fourierCoeff (indicatorC A) (zmodPiChar r) ^ 4 =
      𝔼 t : Fin 4 → (Fin n → ZMod 2),
        (∏ i : Fin 4, indicatorC A (t i)) *
          zmod2SignC (dotProduct r (t 0 + t 1 + t 2 + t 3)) := by
  have hprod :
      (𝔼 t : Fin 4 → (Fin n → ZMod 2),
        ∏ i : Fin 4, (indicatorC A (t i) * zmod2SignC (dotProduct r (t i)))) =
      ∏ _i : Fin 4, fourierCoeff (indicatorC A) (zmodPiChar r) := by
    rw [Fintype.expect_eq_sum_div_card]
    simp_rw [fourierCoeff_zmod2_eq, Fintype.expect_eq_sum_div_card]
    rw [Finset.prod_div_distrib, Fintype.prod_sum, Finset.prod_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  rw [← hprod]
  refine Finset.expect_congr rfl fun t _ => ?_
  rw [Finset.prod_mul_distrib, ← zmod2SignC_sum, Fin.sum_univ_four]
  simp only [dotProduct_add, add_assoc]

/-- Fourier expansion of the 4-fold sumset representation count over `𝔽₂ⁿ`:
`fourSumCount A u / 2 ^ (3 n) = ∑ r, (f̂_A(r))⁴ (-1) ^ (r ⬝ᵥ u)`. -/
private theorem fourSumCount_div_eq_sum_fourier_pow_four {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (u : Fin n → ZMod 2) :
    ((fourSumCount A u : ℝ) / ((2 : ℝ) ^ (3 * n)) : ℂ) =
      ∑ r : Fin n → ZMod 2,
        fourierCoeff (indicatorC A) (zmodPiChar r) ^ 4 * zmod2SignC (dotProduct r u) := by
  simp_rw [fourierCoeff_indicator_pow_four_eq_expect, Finset.expect_mul,
    Fintype.expect_eq_sum_div_card]
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ t : Fin 4 → (Fin n → ZMod 2),
      (∑ r : Fin n → ZMod 2,
        (∏ i : Fin 4, indicatorC A (t i)) *
          zmod2SignC (dotProduct r (t 0 + t 1 + t 2 + t 3)) * zmod2SignC (dotProduct r u)) =
      if (∀ i, t i ∈ A) ∧ t 0 + t 1 + t 2 + t 3 = u then ((2 : ℝ) ^ n : ℂ) else 0 := fun t => by
    have hmul : ∀ r : Fin n → ZMod 2,
        (∏ i : Fin 4, indicatorC A (t i)) *
          zmod2SignC (dotProduct r (t 0 + t 1 + t 2 + t 3)) * zmod2SignC (dotProduct r u) =
        (∏ i : Fin 4, indicatorC A (t i)) *
          zmod2SignC (∑ j : Fin n, r j * (t 0 + t 1 + t 2 + t 3 + u) j) := fun r => by
      rw [mul_assoc, ← zmod2SignC_add, ← dotProduct_add]
      rfl
    simp_rw [hmul, ← Finset.mul_sum]
    have horth := expect_zmod2SignC_linComb (t 0 + t 1 + t 2 + t 3 + u)
    rw [Fintype.expect_eq_sum_div_card,
      div_eq_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at horth
    rw [horth, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have heq_iff : (∀ j : Fin n, (t 0 + t 1 + t 2 + t 3 + u) j = 0) ↔
        t 0 + t 1 + t 2 + t 3 = u := by
      rw [funext_iff]
      refine forall_congr' fun j => ?_
      simp only [Pi.add_apply]
      exact CharTwo.add_eq_zero
    simp only [heq_iff]
    by_cases hA : ∀ i, t i ∈ A
    · have hprod1 : (∏ i : Fin 4, indicatorC A (t i)) = 1 :=
        Finset.prod_eq_one fun i _ => by simp [indicatorC, hA i]
      rw [hprod1, one_mul]
      by_cases hu : t 0 + t 1 + t 2 + t 3 = u <;> simp [hA, hu]
    · push Not at hA
      obtain ⟨i₀, hi₀⟩ := hA
      have hprod0 : (∏ i : Fin 4, indicatorC A (t i)) = 0 :=
        Finset.prod_eq_zero (mem_univ i₀) (by simp [indicatorC, hi₀])
      rw [hprod0, zero_mul]
      simp [show ¬ (∀ i, t i ∈ A) from fun h => hi₀ (h i₀)]
  simp_rw [hinner]
  have hsum :
      (∑ t : Fin 4 → (Fin n → ZMod 2),
        if (∀ i, t i ∈ A) ∧ t 0 + t 1 + t 2 + t 3 = u then ((2 : ℝ) ^ n : ℂ) else 0) =
      (fourSumCount A u : ℂ) * ((2 : ℝ) ^ n : ℂ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [hsum]
  have hcard : (Fintype.card (Fin 4 → (Fin n → ZMod 2)) : ℂ) = ((2 : ℝ) ^ (4 * n) : ℂ) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm n 4]
    norm_cast
  have h4n : ((2 : ℝ) ^ (4 * n) : ℂ) = ((2 : ℝ) ^ (3 * n) : ℂ) * ((2 : ℝ) ^ n : ℂ) := by
    rw [show 4 * n = 3 * n + n by omega, pow_add]
  rw [hcard, h4n, mul_div_mul_right _ _ (by positivity)]
  push_cast
  rfl

/-- Real-valued Fourier coefficients of an indicator function on `𝔽₂ⁿ`: its fourth power equals
`‖f̂_A(r)‖⁴`. -/
private theorem fourierCoeff_indicator_pow_four_eq_norm {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (r : Fin n → ZMod 2) :
    fourierCoeff (indicatorC A) (zmodPiChar r) ^ 4 =
      ((‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 : ℝ) : ℂ) := by
  have hreal : (fourierCoeff (indicatorC A) (zmodPiChar r)).im = 0 := by
    rw [fourierCoeff_zmod2_eq, Fintype.expect_eq_sum_div_card, ← Complex.ofReal_natCast,
      Complex.div_ofReal_im, Complex.im_sum]
    have h0 : ∑ x : Fin n → ZMod 2,
        (indicatorC A x * zmod2SignC (dotProduct r x)).im = 0 :=
      Finset.sum_eq_zero fun x _ => by
        simp only [indicatorC, zmod2SignC]
        split_ifs <;> simp
    rw [h0, zero_div]
  have heq : fourierCoeff (indicatorC A) (zmodPiChar r) =
      ((fourierCoeff (indicatorC A) (zmodPiChar r)).re : ℂ) :=
    Complex.ext rfl (by simp [hreal])
  conv_lhs => rw [heq]
  rw [← Complex.ofReal_pow]
  congr 1
  have hnorm : ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ =
      |(fourierCoeff (indicatorC A) (zmodPiChar r)).re| := by
    conv_lhs => rw [heq]
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]

/-- Parseval identity for an indicator function on `𝔽₂ⁿ`: `∑ r, ‖f̂_A(r)‖² = |A| / 2ⁿ`. -/
private theorem parseval_indicatorC_zmod2 {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    ∑ r : Fin n → ZMod 2, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 =
      (A.card : ℝ) / (2 : ℝ) ^ n := by
  rw [sum_norm_sq_fourierCoeff_zmodPiChar, Fintype.expect_eq_sum_div_card]
  have hsum : ∑ x : Fin n → ZMod 2, ‖indicatorC A x‖ ^ 2 = (A.card : ℝ) := by
    rw [show (A.card : ℝ) = ∑ x : Fin n → ZMod 2, if x ∈ A then (1 : ℝ) else 0 by simp]
    refine Finset.sum_congr rfl fun x _ => by
      simp only [indicatorC]
      split_ifs <;> simp
  rw [hsum, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  norm_cast

/-- Zero-frequency Fourier coefficient of an indicator equals its density `|A| / 2ⁿ`. -/
private theorem norm_fourierCoeff_indicatorC_zero {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    ‖fourierCoeff (indicatorC A) (zmodPiChar 0)‖ = (A.card : ℝ) / (2 : ℝ) ^ n := by
  rw [fourierCoeff_zmod2_eq]
  simp only [zero_dotProduct, zmod2SignC_zero, mul_one, Fintype.expect_eq_sum_div_card]
  have hsum : ∑ x : Fin n → ZMod 2, indicatorC A x = (A.card : ℂ) := by simp [indicatorC]
  rw [hsum, Fintype.card_fun, Fintype.card_fin, ZMod.card, norm_div, Complex.norm_natCast,
    Complex.norm_natCast]
  norm_cast

/-- Parseval bound on the cardinality of a large-Fourier spectrum set `R`. -/
private theorem card_large_fourier_le {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (R : Finset (Fin n → ZMod 2)) {c : ℝ} (hc : 0 < c)
    (hR : ∀ r ∈ R, c ≤ ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖) :
    (R.card : ℝ) ≤ 1 / c ^ 2 := by
  have hδ_le : (A.card : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one (by positivity)).mpr (by
    have hle : A.card ≤ Fintype.card (Fin n → ZMod 2) := Finset.card_le_univ A
    simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using (Nat.cast_le (α := ℝ)).mpr hle)
  have h1 : (R.card : ℝ) * c ^ 2 ≤
      ∑ r ∈ R, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 := by
    calc (R.card : ℝ) * c ^ 2 = ∑ _r ∈ R, c ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r ∈ R, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 :=
          Finset.sum_le_sum fun r hr => pow_le_pow_left₀ hc.le (hR r hr) 2
  have h2 : ∑ r ∈ R, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans
      ((parseval_indicatorC_zmod2 A).le.trans hδ_le)
  exact (le_div_iff₀ (by positivity)).mpr (h1.trans h2)

/-- Tail fourth-moment Fourier bound outside a spectrum set containing `0`. -/
private theorem sum_tail_fourier_pow_four_le {n : ℕ} (A : Finset (Fin n → ZMod 2))
    (S : Finset (Fin n → ZMod 2)) (h0S : (0 : Fin n → ZMod 2) ∈ S) {c : ℝ} (hc : 0 ≤ c)
    (hsmall : ∀ r ∈ univ \ S, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 ≤ c) :
    ∑ r ∈ univ \ S, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 ≤
      c * ((A.card : ℝ) / (2 : ℝ) ^ n - ((A.card : ℝ) / (2 : ℝ) ^ n) ^ 2) := by
  calc ∑ r ∈ univ \ S, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4
      = ∑ r ∈ univ \ S, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 *
          ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ r ∈ univ \ S, c * ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_right (hsmall r hr) (sq_nonneg _)
    _ = c * ∑ r ∈ univ \ S, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ c * ∑ r ∈ univ.erase 0, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => sq_nonneg _) hc
        intro r hr
        exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hr).right (h ▸ h0S), mem_univ r⟩
    _ = c * ((A.card : ℝ) / (2 : ℝ) ^ n - ((A.card : ℝ) / (2 : ℝ) ^ n) ^ 2) := by
        congr 1
        have hsum0 := Finset.add_sum_erase univ
          (fun r : Fin n → ZMod 2 => ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 2)
          (mem_univ 0)
        rw [norm_fourierCoeff_indicatorC_zero, parseval_indicatorC_zmod2] at hsum0
        linarith

/-- **Lemma 5.6 (`lem:rob_Bog`) of TR26-360 — Robust Linear Bogolyubov Lemma**:
if `A ⊆ 𝔽₂ⁿ` has `|A| ≥ α · 2ⁿ` (`0 < α`) and `R` captures the large nonzero Fourier
coefficients `{r ≠ 0 | ‖f̂_A(r)‖ ≥ α^(3/2)} ⊆ R ⊆ {r ≠ 0 | ‖f̂_A(r)‖ ≥ α^(3/2) / 2}`, then
`U = annihilatorSubmodule R` satisfies `dim(U) ≥ n - 4 / α³` and every `u ∈ U` has at least
`α⁵ · 2^(3n)` representations as `x₁ + x₂ + x₃ + x₄` with `xᵢ ∈ A`. -/
theorem robust_linear_bogolyubov {n : ℕ} (A : Finset (Fin n → ZMod 2)) {α : ℝ}
    (hα0 : 0 < α) (hA : α * (2 : ℝ) ^ n ≤ (A.card : ℝ))
    (R : Finset (Fin n → ZMod 2))
    (hR_lo : ∀ r : Fin n → ZMod 2, r ≠ 0 →
      α ^ ((3 : ℝ) / 2) ≤ ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ → r ∈ R)
    (hR_hi : ∀ r ∈ R,
      r ≠ 0 ∧ α ^ ((3 : ℝ) / 2) / 2 ≤ ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖) :
    ((n : ℝ) - 4 / α ^ 3 ≤ (Module.finrank (ZMod 2) (annihilatorSubmodule R) : ℝ)) ∧
    ∀ u ∈ annihilatorSubmodule R, α ^ 5 * (2 : ℝ) ^ (3 * n) ≤ (fourSumCount A u : ℝ) := by
  set δ : ℝ := (A.card : ℝ) / (2 : ℝ) ^ n
  have hδ_ge : α ≤ δ := (le_div_iff₀ (by positivity)).mpr hA
  have hα3 : (α ^ ((3 : ℝ) / 2)) ^ 2 = α ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hα0.le]
    norm_num
  constructor
  · have hR_card : (R.card : ℝ) ≤ 4 / α ^ 3 := by
      have h := card_large_fourier_le A R (c := α ^ ((3 : ℝ) / 2) / 2) (by positivity)
        fun r hr => (hR_hi r hr).right
      rwa [div_pow, hα3, show (1 : ℝ) / (α ^ 3 / 2 ^ 2) = 4 / α ^ 3 by ring] at h
    have hfinR : (n : ℝ) ≤
        (Module.finrank (ZMod 2) (annihilatorSubmodule R) : ℝ) + (R.card : ℝ) := by
      exact_mod_cast finrank_annihilatorSubmodule_add_card_ge R
    linarith
  · intro u hu
    rw [← le_div_iff₀ (by positivity)]
    have hre := congrArg Complex.re (fourSumCount_div_eq_sum_fourier_pow_four A u)
    have hlhs : ((fourSumCount A u : ℝ) / ((2 : ℝ) ^ (3 * n)) : ℂ).re =
        (fourSumCount A u : ℝ) / (2 : ℝ) ^ (3 * n) := by
      have hcast : ((fourSumCount A u : ℝ) / ((2 : ℝ) ^ (3 * n)) : ℂ) =
          (((fourSumCount A u : ℝ) / (2 : ℝ) ^ (3 * n) : ℝ) : ℂ) := by norm_cast
      rw [hcast, Complex.ofReal_re]
    rw [hlhs, Complex.re_sum] at hre
    rw [hre]
    have hterm_re : ∀ r : Fin n → ZMod 2,
        (fourierCoeff (indicatorC A) (zmodPiChar r) ^ 4 * zmod2SignC (dotProduct r u)).re =
          ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 *
            (zmod2Sign (dotProduct r u) : ℝ) := fun r => by
      rw [fourierCoeff_indicator_pow_four_eq_norm, zmod2SignC]
      have hcast : ((‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 : ℝ) : ℂ) *
          ((zmod2Sign (dotProduct r u) : ℤ) : ℂ) =
          (((‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 *
            (zmod2Sign (dotProduct r u) : ℝ)) : ℝ) : ℂ) := by norm_cast
      rw [hcast, Complex.ofReal_re]
    simp_rw [hterm_re]
    let S_good : Finset (Fin n → ZMod 2) := insert 0 R
    have h0_not_R : (0 : Fin n → ZMod 2) ∉ R := fun h0 => (hR_hi 0 h0).left rfl
    have hsplit :
        (∑ r : Fin n → ZMod 2,
          ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 * (zmod2Sign (dotProduct r u) : ℝ)) =
        (∑ r ∈ S_good,
          ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 * (zmod2Sign (dotProduct r u) : ℝ)) +
        (∑ r ∈ univ \ S_good,
          ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 * (zmod2Sign (dotProduct r u) : ℝ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      ext r
      simp
    have hgood_ge : δ ^ 4 ≤ ∑ r ∈ S_good,
        ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 * (zmod2Sign (dotProduct r u) : ℝ) := by
      dsimp only [S_good, δ]
      rw [Finset.sum_insert h0_not_R, norm_fourierCoeff_indicatorC_zero, zero_dotProduct,
        zmod2Sign_zero]
      simp only [Int.cast_one, mul_one, le_add_iff_nonneg_right]
      refine Finset.sum_nonneg fun r hr => ?_
      have hdot : dotProduct r u = 0 := by
        rw [dotProduct_comm]
        exact (mem_annihilatorSubmodule.mp hu) r hr
      rw [hdot, zmod2Sign_zero]
      simp only [Int.cast_one, mul_one]
      positivity
    have htail_le : ∑ r ∈ univ \ S_good, ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 ≤
        α ^ 3 * (δ - δ ^ 2) :=
      sum_tail_fourier_pow_four_le A S_good (mem_insert_self 0 R) (by positivity) fun r hr => by
        have hr_not : r ∉ S_good := (mem_sdiff.mp hr).right
        have hr0 : r ≠ 0 := fun h => hr_not (by simp [S_good, h])
        have hrR : r ∉ R := fun h => hr_not (mem_insert_of_mem h)
        have hlt : ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ < α ^ ((3 : ℝ) / 2) :=
          lt_of_not_ge fun hge => hrR (hR_lo r hr0 hge)
        rw [← hα3]
        exact pow_le_pow_left₀ (norm_nonneg _) hlt.le 2
    have htail_ge : -(α ^ 3 * (δ - δ ^ 2)) ≤ ∑ r ∈ univ \ S_good,
        ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 * (zmod2Sign (dotProduct r u) : ℝ) := by
      have h1 : ∑ r ∈ univ \ S_good,
          ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 * (-(1 : ℝ)) ≤
          ∑ r ∈ univ \ S_good,
            ‖fourierCoeff (indicatorC A) (zmodPiChar r)‖ ^ 4 * (zmod2Sign (dotProduct r u) : ℝ) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
          (by unfold zmod2Sign; split_ifs <;> norm_num) (by positivity)
      simp only [mul_neg_one, Finset.sum_neg_distrib] at h1
      linarith
    have halg : α ^ 5 ≤ δ ^ 4 - α ^ 3 * (δ - δ ^ 2) := by
      have h1 : 0 ≤ δ * (δ ^ 3 - α ^ 3) :=
        mul_nonneg (hα0.le.trans hδ_ge) (sub_nonneg.mpr (pow_le_pow_left₀ hα0.le hδ_ge 3))
      have hsq : α ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ hα0.le hδ_ge 2
      nlinarith [pow_pos hα0 3]
    rw [hsplit]
    linarith

end Cslib.BooleanAnalysis.QuadraticBogolyubov
