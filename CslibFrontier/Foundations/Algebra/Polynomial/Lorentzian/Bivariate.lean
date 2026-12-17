/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Operators
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bivariate Lorentzian Criterion and Newton's Ultra-Log-Concavity

Characterizes Lorentzian bivariate homogeneous polynomials in terms of coefficient nonnegativity,
no internal zeros, and ultra-log-concavity, and derives Newton's ultra-log-concavity theorem for
real-rooted nonnegative univariate polynomials.

## Main results

* `Cslib.Lorentzian.coeff_bivHomog`, `Cslib.Lorentzian.bivHomog_isHomogeneous`: coefficient
  formula and homogeneity of the bivariate homogenization `bivHomog d a`.
* `Cslib.Lorentzian.isLorentzian_bivHomog_iff`: exact characterization of Lorentzian bivariate
  homogeneous polynomials (nonnegativity, no internal zeros, and ultra-log-concavity).
* `Cslib.Lorentzian.newton_ultraLogConcave_of_splits`: Newton's ultra-log-concavity theorem for
  real-rooted nonnegative univariate polynomials.

## Implementation notes

The two-variable normal-form lemmas `single0_add_single1_apply_zero` and
`single0_add_single1_apply_one` eliminate repetitive `Fin 2 →₀ ℕ` coordinate simplifications across
`coeff_bivHomog`, `isLorentzian_bivHomog_iff`, and `bivHomog_mul_poly`. Real-rooted univariate
polynomials factor into linear factors `X - C r` with `r ≤ 0`, whose bivariate homogenizations
are Lorentzian of degree `1` and combine via `IsLorentzian.mul`.
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open scoped BigOperators

section Bivariate

private lemma fin2_ext {α β : Fin 2 →₀ ℕ} (h0 : α 0 = β 0) (h1 : α 1 = β 1) : α = β := by
  ext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

private lemma single0_add_single1_apply_zero (a b : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b : Fin 2 →₀ ℕ) 0 = a := by
  rw [add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero]

private lemma single0_add_single1_apply_one (a b : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single (1 : Fin 2) b : Fin 2 →₀ ℕ) 1 = b := by
  rw [add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]

/-- Coefficient formula for the bivariate homogenization `bivHomog d a`. -/
theorem coeff_bivHomog (d : ℕ) (a : ℕ → ℝ) (α : Fin 2 →₀ ℕ) :
    (bivHomog d a).coeff α = if α 0 + α 1 = d then a (α 1) else 0 := by
  unfold bivHomog
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ k ∈ Finset.range (d + 1),
      (MvPolynomial.C (a k) * MvPolynomial.X (0 : Fin 2) ^ (d - k) *
        MvPolynomial.X (1 : Fin 2) ^ k).coeff α =
      if α = Finsupp.single 0 (d - k) + Finsupp.single 1 k then a k else 0 := fun k _ => by
    have hmon : MvPolynomial.C (a k) * MvPolynomial.X (0 : Fin 2) ^ (d - k) *
        MvPolynomial.X (1 : Fin 2) ^ k =
        MvPolynomial.monomial (Finsupp.single 0 (d - k) + Finsupp.single 1 k) (a k) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  by_cases hdeg : α 0 + α 1 = d
  · simp only [hdeg, ↓reduceIte]
    have hmem : α 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    have hiff : ∀ k ∈ Finset.range (d + 1),
        (if α = Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single 1 k then a k else 0) =
        if k = α 1 then a k else 0 := fun k hk => by
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases h : k = α 1
      · rcases h with rfl
        have hαeq : α = Finsupp.single (0 : Fin 2) (d - α 1) + Finsupp.single 1 (α 1) := by
          refine fin2_ext ?_ ?_
          · rw [single0_add_single1_apply_zero]
            omega
          · rw [single0_add_single1_apply_one]
        rw [← hαeq]
        simp only [↓reduceIte]
      · have hne : ¬ α = Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single 1 k := fun heq => by
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          rw [single0_add_single1_apply_one] at h1
          exact h h1.symm
        simp only [h, hne, ↓reduceIte]
    rw [Finset.sum_congr rfl hiff]
    simp only [Finset.sum_ite_eq', hmem, ↓reduceIte]
  · simp only [hdeg, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hne : ¬ α = Finsupp.single (0 : Fin 2) (d - k) + Finsupp.single 1 k := fun heq => by
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
      have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
      rw [single0_add_single1_apply_zero] at h0
      rw [single0_add_single1_apply_one] at h1
      omega
    simp only [hne, ↓reduceIte]

/-- The bivariate homogenization `bivHomog d a` is homogeneous of degree `d`. -/
theorem bivHomog_isHomogeneous (d : ℕ) (a : ℕ → ℝ) :
    (bivHomog d a).IsHomogeneous d := by
  intro α hα
  rw [coeff_bivHomog] at hα
  split_ifs at hα with hdeg
  · rw [finsupp_weight_one_eq_sum, Fin.sum_univ_two]
    exact hdeg
  · exact absurd rfl hα

private lemma hasAtMostOnePosEig_fin2_iff {H : Matrix (Fin 2) (Fin 2) ℝ}
    (hHsym : H.IsSymm) (hH00 : 0 ≤ H 0 0) :
    HasAtMostOnePosEig H ↔ H 0 0 * H 1 1 ≤ H 0 1 ^ 2 := by
  have h10 : H 1 0 = H 0 1 := hHsym.apply 0 1
  constructor
  · intro hH
    rcases eq_or_lt_of_le hH00 with h0 | hpos
    · rw [← h0, zero_mul]
      exact sq_nonneg _
    · have hu : dotProduct (Pi.single 0 1) (H.mulVec (Pi.single 0 1)) = H 0 0 := by
        simp [dotProduct, mulVec, Pi.single_apply]
      have hv : dotProduct (Pi.single 1 1) (H.mulVec (Pi.single 1 1)) = H 1 1 := by
        simp [dotProduct, mulVec, Pi.single_apply]
      have huv : dotProduct (Pi.single 0 1) (H.mulVec (Pi.single 1 1)) = H 0 1 := by
        simp [dotProduct, mulVec, Pi.single_apply]
      have hcs := hH.cauchy_sylvester (Pi.single 0 1) (Pi.single 1 1) (hu ▸ hpos)
      rwa [hu, hv, huv] at hcs
  · intro hdet
    refine ⟨hHsym, fun u v _ => ?_⟩
    have hid : dotProduct u (H.mulVec u) * dotProduct v (H.mulVec v) -
        (dotProduct u (H.mulVec v)) ^ 2 =
        (H 0 0 * H 1 1 - H 0 1 ^ 2) * (u 0 * v 1 - u 1 * v 0) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, h10]
      ring
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0)]

private lemma mem_support_bivHomog_iff {d : ℕ} {a : ℕ → ℝ} {α : Fin 2 →₀ ℕ} :
    α ∈ (bivHomog d a).support ↔ α 0 + α 1 = d ∧ a (α 1) ≠ 0 := by
  rw [MvPolynomial.mem_support_iff, coeff_bivHomog]
  split_ifs with h <;> simp [h]

private lemma factorial_add_two (n : ℕ) :
    (n + 2).factorial = (n + 2) * (n + 1) * n.factorial := by
  rw [Nat.factorial_succ, Nat.factorial_succ, mul_assoc]

/-- Exact bivariate Lorentzian characterization (nonnegativity, no internal zeros, ULC). -/
theorem isLorentzian_bivHomog_iff {d : ℕ} {a : ℕ → ℝ} :
    IsLorentzian d (bivHomog d a) ↔
      (∀ k ≤ d, 0 ≤ a k) ∧
      (∀ i k j, i < k → k < j → j ≤ d → 0 < a i → 0 < a j → 0 < a k) ∧
      (∀ k, 1 ≤ k → k < d →
        ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) ≤
          (k : ℝ) * ((d - k : ℕ) : ℝ) * a k ^ 2) := by
  have hnn_iff : (∀ α, 0 ≤ (bivHomog d a).coeff α) ↔ ∀ k ≤ d, 0 ≤ a k := by
    constructor
    · intro hnn k hk
      have h := hnn (Finsupp.single 0 (d - k) + Finsupp.single 1 k)
      rw [coeff_bivHomog, single0_add_single1_apply_zero, single0_add_single1_apply_one,
        Nat.sub_add_cancel hk] at h
      simpa only [↓reduceIte] using h
    · intro hnn α
      rw [coeff_bivHomog]
      split_ifs with hdeg
      · exact hnn (α 1) (by omega)
      · exact le_refl 0
  have hhess_iff : (∀ k ≤ d, 0 ≤ a k) →
      ((∀ γ : Fin 2 →₀ ℕ, (∑ i : Fin 2, γ i) + 2 = d →
          HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)))) ↔
        ∀ k, 1 ≤ k → k < d →
          ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) ≤
            (k : ℝ) * ((d - k : ℕ) : ℝ) * a k ^ 2) := by
    intro hnn
    have hcalc : ∀ (γ : Fin 2 →₀ ℕ) (k : ℕ), γ 1 = k - 1 → γ 0 = d - k - 1 → 1 ≤ k → k < d →
        (HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a))) ↔
          ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) ≤
            (k : ℝ) * ((d - k : ℕ) : ℝ) * a k ^ 2) := by
      intro γ k hγ1 hγ0 hk1 hkd
      obtain ⟨p, hp⟩ : ∃ p, d - k = p + 1 := ⟨d - k - 1, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, k = q + 1 := ⟨k - 1, by omega⟩
      have hγ0' : γ 0 = p := by omega
      have hγ1' : γ 1 = q := by omega
      have hHentry : ∀ i j : Fin 2,
          MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) i j =
            a ((γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) 1) *
              (((γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) 0).factorial : ℝ) *
              (((γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) 1).factorial : ℝ) := by
        intro i j
        rw [hessian_iterPDeriv_zero_entry, coeff_bivHomog, Fin.prod_univ_two]
        have hdeg : (γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) 0 +
            (γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) 1 = d := by
          rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi <;>
            rcases (by omega : j.val = 0 ∨ j.val = 1) with hj | hj
          all_goals
            have hi' : i = 0 ∨ i = 1 := by
              first | exact Or.inl (Fin.ext hi) | exact Or.inr (Fin.ext hi)
            have hj' : j = 0 ∨ j = 1 := by
              first | exact Or.inl (Fin.ext hj) | exact Or.inr (Fin.ext hj)
            rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
              (simp only [add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, hγ0', hγ1']
               omega)
        simp only [hdeg, ↓reduceIte, mul_assoc]
      have hH00 : MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) 0 0 =
          a q * ((p + 2).factorial : ℝ) * (q.factorial : ℝ) := by
        simpa [Finsupp.single_apply, hγ0', hγ1', add_assoc] using hHentry 0 0
      have hH01 : MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) 0 1 =
          a (q + 1) * ((p + 1).factorial : ℝ) * ((q + 1).factorial : ℝ) := by
        simpa [Finsupp.single_apply, hγ0', hγ1'] using hHentry 0 1
      have hH11 : MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) 1 1 =
          a (q + 2) * (p.factorial : ℝ) * ((q + 2).factorial : ℝ) := by
        simpa [Finsupp.single_apply, hγ0', hγ1', add_assoc] using hHentry 1 1
      have hH00_nn : 0 ≤ MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) 0 0 := by
        rw [hH00]
        exact mul_nonneg (mul_nonneg (hnn q (by omega)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      rw [hasAtMostOnePosEig_fin2_iff (hessian_isSymm _ 0) hH00_nn, hH00, hH01, hH11,
        factorial_add_two p, factorial_add_two q, Nat.factorial_succ p, Nat.factorial_succ q,
        hp, hq]
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      set C : ℝ := (p.factorial : ℝ) ^ 2 * (q.factorial : ℝ) ^ 2 * ((p : ℝ) + 1) * ((q : ℝ) + 1)
      have hC_pos : 0 < C := by
        have hp' : (0 : ℝ) < (p.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        have hq' : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        positivity
      have hlhs : a q * (((p : ℝ) + 2) * ((p : ℝ) + 1) * (p.factorial : ℝ)) * (q.factorial : ℝ) *
          (a (q + 2) * (p.factorial : ℝ) * (((q : ℝ) + 2) * ((q : ℝ) + 1) * (q.factorial : ℝ))) =
          C * (((q : ℝ) + 1 + 1) * ((p : ℝ) + 1 + 1) * a q * a (q + 1 + 1)) := by
        dsimp only [C]
        ring
      have hrhs : (a (q + 1) * (((p : ℝ) + 1) * (p.factorial : ℝ)) *
            (((q : ℝ) + 1) * (q.factorial : ℝ))) ^ 2 =
          C * (((q : ℝ) + 1) * ((p : ℝ) + 1) * a (q + 1) ^ 2) := by
        dsimp only [C]
        ring
      rw [hlhs, hrhs]
      exact mul_le_mul_iff_right₀ hC_pos
    constructor
    · intro hH k hk1 hkd
      let γ : Fin 2 →₀ ℕ := Finsupp.single 0 (d - k - 1) + Finsupp.single 1 (k - 1)
      have hγ0 : γ 0 = d - k - 1 := single0_add_single1_apply_zero _ _
      have hγ1 : γ 1 = k - 1 := single0_add_single1_apply_one _ _
      exact (hcalc γ k hγ1 hγ0 hk1 hkd).mp (hH γ (by rw [Fin.sum_univ_two, hγ0, hγ1]; omega))
    · intro hulc γ hγ
      rw [Fin.sum_univ_two] at hγ
      exact (hcalc γ (γ 1 + 1) (by omega) (by omega) (by omega) (by omega)).mpr
        (hulc (γ 1 + 1) (by omega) (by omega))
  constructor
  · intro hL
    have hnn := hnn_iff.mp hL.coeff_nonneg
    refine ⟨hnn, ?_, (hhess_iff hnn).mp hL.hessian_hasAtMostOnePosEig⟩
    intro i k j hik hkj hjd hai haj
    have hstep_ind : ∀ m : ℕ, i + m ≤ j → 0 < a (i + m) := by
      intro m
      induction m with
      | zero => exact fun _ => by simpa only [add_zero] using hai
      | succ m ih =>
        intro hle
        by_cases heq : i + (m + 1) = j
        · exact heq ▸ haj
        · have hprev : 0 < a (i + m) := ih (by omega)
          let α : Fin 2 →₀ ℕ := Finsupp.single 0 (d - (i + m)) + Finsupp.single 1 (i + m)
          let β : Fin 2 →₀ ℕ := Finsupp.single 0 (d - j) + Finsupp.single 1 j
          have hα0 : α 0 = d - (i + m) := single0_add_single1_apply_zero _ _
          have hα1 : α 1 = i + m := single0_add_single1_apply_one _ _
          have hβ0 : β 0 = d - j := single0_add_single1_apply_zero _ _
          have hβ1 : β 1 = j := single0_add_single1_apply_one _ _
          have hαsupp : α ∈ (bivHomog d a).support :=
            mem_support_bivHomog_iff.mpr ⟨by omega, by simpa only [hα1] using hprev.ne'⟩
          have hβsupp : β ∈ (bivHomog d a).support :=
            mem_support_bivHomog_iff.mpr ⟨by omega, by simpa only [hβ1] using haj.ne'⟩
          obtain ⟨r, hr, hnext⟩ := hL.mConvexSupport α hαsupp β hβsupp 0 (by omega)
          rcases (show r = 0 ∨ r = 1 by
            rcases r with ⟨_ | _ | _, h⟩ <;> [left; right; omega] <;> rfl) with rfl | rfl
          · exact absurd hr (by omega)
          · have hne := (mem_support_bivHomog_iff.mp hnext).2
            have hn1 : (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
                Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = i + (m + 1) := by
              simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq,
                ↓reduceIte, hα1]
              omega
            rw [hn1] at hne
            exact lt_of_le_of_ne (hnn _ (by omega)) (Ne.symm hne)
    simpa only [Nat.add_sub_cancel' hik.le] using hstep_ind (k - i) (by omega)
  · rintro ⟨hnn, hnozero, hulc⟩
    refine ⟨bivHomog_isHomogeneous d a, hnn_iff.mpr hnn, ?_, (hhess_iff hnn).mpr hulc⟩
    intro α hα β hβ r hr
    obtain ⟨hdegα, hαne⟩ := mem_support_bivHomog_iff.mp hα
    obtain ⟨hdegβ, hβne⟩ := mem_support_bivHomog_iff.mp hβ
    have haα : 0 < a (α 1) := lt_of_le_of_ne (hnn (α 1) (by omega)) (Ne.symm hαne)
    have haβ : 0 < a (β 1) := lt_of_le_of_ne (hnn (β 1) (by omega)) (Ne.symm hβne)
    rcases (show r = 0 ∨ r = 1 by
      rcases r with ⟨_ | _ | _, h⟩ <;> [left; right; omega] <;> rfl) with rfl | rfl
    · refine ⟨1, by omega, mem_support_bivHomog_iff.mpr ⟨?_, ?_⟩⟩
      · simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
        omega
      · have hn1 : (α - Finsupp.single (0 : Fin 2) (1 : ℕ) +
            Finsupp.single (1 : Fin 2) (1 : ℕ)) 1 = α 1 + 1 := by
          simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            Nat.sub_zero]
        rw [hn1]
        rcases eq_or_lt_of_le (show α 1 + 1 ≤ β 1 by omega) with heq | hlt
        · exact heq ▸ haβ.ne'
        · exact (hnozero (α 1) (α 1 + 1) (β 1) (by omega) hlt (by omega) haα haβ).ne'
    · refine ⟨0, by omega, mem_support_bivHomog_iff.mpr ⟨?_, ?_⟩⟩
      · simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte]
        omega
      · have hn1 : (α - Finsupp.single (1 : Fin 2) (1 : ℕ) +
            Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = α 1 - 1 := by
          simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero]
        rw [hn1]
        rcases eq_or_lt_of_le (show β 1 ≤ α 1 - 1 by omega) with heq | hlt
        · exact heq ▸ haβ.ne'
        · exact (hnozero (β 1) (α 1 - 1) (α 1) hlt (by omega) (by omega) haβ haα).ne'

private lemma bivHomog_mul_poly {d₁ d₂ : ℕ} {p q : Polynomial ℝ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    bivHomog (d₁ + d₂) (p * q).coeff = bivHomog d₁ p.coeff * bivHomog d₂ q.coeff := by
  ext α
  rw [coeff_bivHomog, MvPolynomial.coeff_mul]
  by_cases hdeg : α 0 + α 1 = d₁ + d₂
  · simp only [hdeg, ↓reduceIte, Polynomial.coeff_mul]
    set f : ℕ × ℕ → (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) := fun y =>
      (Finsupp.single 0 (d₁ - y.1) + Finsupp.single 1 y.1,
        Finsupp.single 0 (d₂ - y.2) + Finsupp.single 1 y.2)
    set S := (Finset.antidiagonal (α 1)).filter (fun y => y.1 ≤ d₁ ∧ y.2 ≤ d₂)
    set T := (Finset.antidiagonal α).filter
      (fun x => x.1 0 + x.1 1 = d₁ ∧ x.2 0 + x.2 1 = d₂)
    have hS : ∑ y ∈ Finset.antidiagonal (α 1), p.coeff y.1 * q.coeff y.2 =
        ∑ y ∈ S, p.coeff y.1 * q.coeff y.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
      have hgt : d₁ < y.1 ∨ d₂ < y.2 := by
        by_contra hall
        push Not at hall
        exact hnot (Finset.mem_filter.mpr ⟨hy, hall⟩)
      rcases hgt with hgt1 | hgt2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt1), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq hgt2), mul_zero]
    have hT : ∑ x ∈ Finset.antidiagonal α, (bivHomog d₁ p.coeff).coeff x.1 *
          (bivHomog d₂ q.coeff).coeff x.2 =
        ∑ x ∈ T, (bivHomog d₁ p.coeff).coeff x.1 * (bivHomog d₂ q.coeff).coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
      rw [coeff_bivHomog, coeff_bivHomog]
      by_cases h1 : x.1 0 + x.1 1 = d₁
      · have h2 : ¬ x.2 0 + x.2 1 = d₂ := fun h2 => hnot (Finset.mem_filter.mpr ⟨hx, h1, h2⟩)
        simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]
    rw [hS, hT]
    refine Finset.sum_nbij' f (fun x => (x.1 1, x.2 1)) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      obtain ⟨hyA, hy1, hy2⟩ := Finset.mem_filter.mp hy
      have hysum : y.1 + y.2 = α 1 := Finset.mem_antidiagonal.mp hyA
      refine Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, ?_, ?_⟩
      · refine fin2_ext ?_ ?_
        · rw [add_apply]
          simp only [f, single0_add_single1_apply_zero]
          omega
        · rw [add_apply]
          simp only [f, single0_add_single1_apply_one]
          omega
      · simp only [f, single0_add_single1_apply_zero, single0_add_single1_apply_one]
        omega
      · simp only [f, single0_add_single1_apply_zero, single0_add_single1_apply_one]
        omega
    · intro x hx
      obtain ⟨hxA, hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hadd : x.1 + x.2 = α := Finset.mem_antidiagonal.mp hxA
      have h1 : x.1 1 + x.2 1 = α 1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hadd
      exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr h1, by omega, by omega⟩
    · intro y _
      ext
      · exact single0_add_single1_apply_one _ _
      · exact single0_add_single1_apply_one _ _
    · intro x hx
      obtain ⟨_, hx1, hx2⟩ := Finset.mem_filter.mp hx
      refine Prod.ext (fin2_ext ?_ ?_) (fin2_ext ?_ ?_)
      · simp only [f, single0_add_single1_apply_zero]
        omega
      · exact single0_add_single1_apply_one _ _
      · simp only [f, single0_add_single1_apply_zero]
        omega
      · exact single0_add_single1_apply_one _ _
    · intro y hy
      obtain ⟨_, hy1, hy2⟩ := Finset.mem_filter.mp hy
      rw [coeff_bivHomog, coeff_bivHomog]
      simp [f, Nat.sub_add_cancel hy1, Nat.sub_add_cancel hy2]
  · simp only [hdeg, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [coeff_bivHomog, coeff_bivHomog]
    have hadd : x.1 + x.2 = α := Finset.mem_antidiagonal.mp hx
    have h0 : x.1 0 + x.2 0 = α 0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) hadd
    have h1 : x.1 1 + x.2 1 = α 1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) hadd
    split_ifs with c1 c2
    · omega
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

/-- **Newton's Ultra-Log-Concavity Theorem** for real-rooted nonnegative univariate polynomials. -/
theorem newton_ultraLogConcave_of_splits {d : ℕ} {p : Polynomial ℝ}
    (hsplit : p.Splits) (hdeg : p.natDegree ≤ d) (hnn : ∀ k, 0 ≤ p.coeff k) :
    IsLorentzian d (bivHomog d p.coeff) ∧
      ∀ k, 1 ≤ k → k < d →
        ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * p.coeff (k - 1) * p.coeff (k + 1) ≤
          (k : ℝ) * ((d - k : ℕ) : ℝ) * p.coeff k ^ 2 := by
  have hlor : IsLorentzian d (bivHomog d p.coeff) := by
    by_cases hp0 : p = 0
    · subst hp0
      have hb0 : bivHomog d (0 : Polynomial ℝ).coeff = 0 := by
        ext α
        rw [coeff_bivHomog]
        simp only [ite_self, AddMonoidAlgebra.coeff_zero, zero_apply]
      rw [hb0]
      exact IsLorentzian.zero d
    · -- Nonzero polynomial: every real root is nonpositive, so each linear factor is Lorentzian.
      have hlc_pos : 0 < p.leadingCoeff :=
        lt_of_le_of_ne (hnn p.natDegree) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hp0))
      have hroots_nonpos : ∀ r ∈ p.roots, r ≤ 0 := by
        intro r hr
        by_contra hpos
        push Not at hpos
        have heval0 : p.eval r = 0 := (Polynomial.mem_roots hp0).mp hr
        have heval_pos : 0 < p.eval r := by
          rw [Polynomial.eval_eq_sum_range]
          refine Finset.sum_pos' (fun k _ => mul_nonneg (hnn k) (pow_nonneg hpos.le k))
            ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _),
              mul_pos hlc_pos (pow_pos hpos _)⟩
        linarith
      have hfac := hsplit.eq_prod_roots
      have hcard : p.roots.card = p.natDegree := hsplit.natDegree_eq_card_roots.symm
      have hprod_lor : ∀ (S : Multiset ℝ), (∀ r ∈ S, r ≤ 0) →
          IsLorentzian S.card
            (bivHomog S.card (S.map fun r => Polynomial.X - Polynomial.C r).prod.coeff) := by
        intro S
        induction S using Multiset.induction_on with
        | empty =>
          intro _
          simp only [Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero]
          rw [isLorentzian_bivHomog_iff]
          refine ⟨fun k hk => ?_, fun _ _ _ _ _ _ => by omega, fun _ _ _ => by omega⟩
          obtain rfl : k = 0 := by omega
          simp only [Polynomial.coeff_one, ↓reduceIte, zero_le_one]
        | cons r S ih =>
          intro hS
          have hr : r ≤ 0 := hS r (Multiset.mem_cons_self r S)
          have hS' := ih fun x hx => hS x (Multiset.mem_cons_of_mem hx)
          rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, add_comm S.card 1,
            bivHomog_mul_poly (d₁ := 1) (d₂ := S.card)
              (Polynomial.natDegree_X_sub_C r).le
              (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card (s := S)).le]
          have hlin : IsLorentzian 1 (bivHomog 1 (Polynomial.X - Polynomial.C r).coeff) := by
            rw [isLorentzian_bivHomog_iff]
            refine ⟨fun k hk => ?_, fun _ _ _ _ _ _ => by omega, fun _ _ _ => by omega⟩
            rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
            · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
                zero_sub]
              linarith
            · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ,
                sub_zero, zero_le_one]
          exact hlin.mul hS'
      have hC_lor : IsLorentzian 0 (bivHomog 0 (Polynomial.C p.leadingCoeff).coeff) := by
        rw [isLorentzian_bivHomog_iff]
        refine ⟨fun k hk => ?_, fun _ _ _ _ _ _ => by omega, fun _ _ _ => by omega⟩
        obtain rfl : k = 0 := by omega
        simpa only [Polynomial.coeff_C_zero] using hlc_pos.le
      -- Multiply the leading-coefficient, root-product, and degree-padding factors.
      have hp_deg_lor : IsLorentzian p.natDegree (bivHomog p.natDegree p.coeff) := by
        have hfac_biv : bivHomog p.natDegree p.coeff =
            bivHomog 0 (Polynomial.C p.leadingCoeff).coeff *
              bivHomog p.roots.card
                (p.roots.map fun r => Polynomial.X - Polynomial.C r).prod.coeff := by
          rw [← bivHomog_mul_poly (d₁ := 0) (d₂ := p.roots.card) (Polynomial.natDegree_C _).le
            (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card (s := p.roots)).le,
            zero_add, hcard, ← hfac]
        simpa only [hfac_biv, zero_add, hcard] using
          hC_lor.mul (hprod_lor p.roots hroots_nonpos)
      have hpad_lor : IsLorentzian (d - p.natDegree)
          (bivHomog (d - p.natDegree) (1 : Polynomial ℝ).coeff) := by
        rw [isLorentzian_bivHomog_iff]
        refine ⟨fun k _ => ?_, fun i k j hik hkj _ _ haj => ?_, fun k hk1 _ => ?_⟩
        · rw [Polynomial.coeff_one]
          split_ifs <;> norm_num
        · have hj0 : j ≠ 0 := by omega
          simp [Polynomial.coeff_one, hj0] at haj
        · have hk1ne : k + 1 ≠ 0 := by omega
          simp only [Polynomial.coeff_one, hk1ne, ↓reduceIte, mul_zero]
          positivity
      have hpad_eq : bivHomog d p.coeff =
          bivHomog p.natDegree p.coeff * bivHomog (d - p.natDegree) (1 : Polynomial ℝ).coeff := by
        simpa only [mul_one, Nat.add_sub_cancel' hdeg] using
          bivHomog_mul_poly (d₁ := p.natDegree) (d₂ := d - p.natDegree) (p := p)
            (q := (1 : Polynomial ℝ)) le_rfl (by simp only [Polynomial.natDegree_one, Nat.zero_le])
      simpa only [hpad_eq, Nat.add_sub_cancel' hdeg] using hp_deg_lor.mul hpad_lor
  obtain ⟨_, _, hulc⟩ := isLorentzian_bivHomog_iff.mp hlor
  exact ⟨hlor, hulc⟩

end Bivariate

end Cslib.Lorentzian
