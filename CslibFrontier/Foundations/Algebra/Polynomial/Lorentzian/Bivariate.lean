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
  have hterm (k : ℕ) :
      (MvPolynomial.C (a k) * MvPolynomial.X (0 : Fin 2) ^ (d - k) *
        MvPolynomial.X (1 : Fin 2) ^ k).coeff α =
      if α 0 = d - k ∧ α 1 = k then a k else 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, mul_assoc,
      MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    simp only [Finsupp.ext_iff, Fin.forall_fin_two, single0_add_single1_apply_zero,
      single0_add_single1_apply_one]
  simp_rw [hterm]
  split_ifs with hdeg
  · rw [Finset.sum_eq_single (α 1)]
    · simp only [show α 0 = d - α 1 by omega, and_self, ↓reduceIte]
    · exact fun k _ hk => by simp only [hk.symm, and_false, ↓reduceIte]
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  · exact Finset.sum_eq_zero fun k hk => by
      have : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [show ¬ (α 0 = d - k ∧ α 1 = k) by omega, ↓reduceIte]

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
    · have hbasis (i j : Fin 2) :
          dotProduct (Pi.single i 1) (H.mulVec (Pi.single j 1)) = H i j := by
        simp [dotProduct, mulVec, Pi.single_apply]
      simpa only [hbasis] using hH.cauchy_sylvester (Pi.single 0 1) (Pi.single 1 1)
        (by rwa [hbasis])
  · refine fun hdet => ⟨hHsym, fun u v _ => ?_⟩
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

/-- Exact bivariate Lorentzian characterization (nonnegativity, no internal zeros, ULC). -/
theorem isLorentzian_bivHomog_iff {d : ℕ} {a : ℕ → ℝ} :
    IsLorentzian d (bivHomog d a) ↔
      (∀ k ≤ d, 0 ≤ a k) ∧
      (∀ i k j, i < k → k < j → j ≤ d → 0 < a i → 0 < a j → 0 < a k) ∧
      (∀ k, 1 ≤ k → k < d →
        ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) ≤
          (k : ℝ) * ((d - k : ℕ) : ℝ) * a k ^ 2) := by
  have hnn_iff : (∀ α, 0 ≤ (bivHomog d a).coeff α) ↔ ∀ k ≤ d, 0 ≤ a k := by
    refine ⟨fun h k hk => ?_, fun h α => ?_⟩
    · have hk' := h (Finsupp.single 0 (d - k) + Finsupp.single 1 k)
      rw [coeff_bivHomog, single0_add_single1_apply_zero, single0_add_single1_apply_one,
        Nat.sub_add_cancel hk] at hk'
      simpa only [↓reduceIte] using hk'
    · rw [coeff_bivHomog]
      split_ifs with hdeg
      · exact h (α 1) (by omega)
      · exact le_rfl
  have hhess_iff (hnn : ∀ k ≤ d, 0 ≤ a k) :
      (∀ γ : Fin 2 →₀ ℕ, (∑ i : Fin 2, γ i) + 2 = d →
        HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)))) ↔
      ∀ k, 1 ≤ k → k < d →
        ((k + 1 : ℕ) : ℝ) * ((d - k + 1 : ℕ) : ℝ) * a (k - 1) * a (k + 1) ≤
          (k : ℝ) * ((d - k : ℕ) : ℝ) * a k ^ 2 := by
    have hcalc (γ : Fin 2 →₀ ℕ) (hγ : γ 0 + γ 1 + 2 = d) :
        HasAtMostOnePosEig (MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a))) ↔
          ((γ 1 + 1 + 1 : ℕ) : ℝ) * ((γ 0 + 1 + 1 : ℕ) : ℝ) * a (γ 1) * a (γ 1 + 1 + 1) ≤
            ((γ 1 + 1 : ℕ) : ℝ) * ((γ 0 + 1 : ℕ) : ℝ) * a (γ 1 + 1) ^ 2 := by
      have hH00_nn : 0 ≤ MvPolynomial.hessian 0 (iterPDeriv γ (bivHomog d a)) 0 0 := by
        rw [hessian_iterPDeriv_zero_entry, coeff_bivHomog]
        split_ifs with h
        · exact mul_nonneg (hnn _ (by omega)) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
        · simp only [zero_mul, le_rfl]
      rw [hasAtMostOnePosEig_fin2_iff (hessian_isSymm _ 0) hH00_nn]
      simp only [hessian_iterPDeriv_zero_entry, coeff_bivHomog, Fin.prod_univ_two, add_apply,
        Finsupp.single_apply, Fin.reduceEq, ↓reduceIte, add_zero,
        show γ 0 + 1 + 1 + γ 1 = d by omega, show γ 0 + 1 + (γ 1 + 1) = d by omega,
        show γ 0 + (γ 1 + 1 + 1) = d by omega, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hfp : (0 : ℝ) < (γ 0).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hfq : (0 : ℝ) < (γ 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      conv_rhs =>
        rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) <
          ((γ 0).factorial : ℝ) ^ 2 * ((γ 1).factorial : ℝ) ^ 2 *
            ((γ 0 : ℝ) + 1) * ((γ 1 : ℝ) + 1) by positivity)]
      exact Iff.of_eq (congrArg₂ (· ≤ ·) (by ring) (by ring))
    refine ⟨fun hH k hk1 hkd => ?_, fun hulc γ hγ => ?_⟩
    · let γ : Fin 2 →₀ ℕ := Finsupp.single 0 (d - k - 1) + Finsupp.single 1 (k - 1)
      have hγ0 : γ 0 = d - k - 1 := single0_add_single1_apply_zero _ _
      have hγ1 : γ 1 = k - 1 := single0_add_single1_apply_one _ _
      simpa only [hγ0, hγ1, show k - 1 + 1 = k by omega, show d - k - 1 + 1 = d - k by omega] using
        (hcalc γ (by omega)).mp (hH γ (by
          rw [Fin.sum_univ_two]
          omega))
    · rw [Fin.sum_univ_two] at hγ
      exact (hcalc γ hγ).mpr <| by
        simpa only [Nat.add_sub_cancel, show d - (γ 1 + 1) = γ 0 + 1 by omega] using
          hulc (γ 1 + 1) (by omega) (by omega)
  constructor
  · intro hL
    have hnn := hnn_iff.mp hL.coeff_nonneg
    refine ⟨hnn, ?_, (hhess_iff hnn).mp hL.hessian_hasAtMostOnePosEig⟩
    intro i k j hik hkj hjd hai haj
    have hmem_s {n : ℕ} (hn : n ≤ d) (ha : 0 < a n) :
        Finsupp.single (0 : Fin 2) (d - n) + Finsupp.single 1 n ∈ (bivHomog d a).support := by
      simp only [mem_support_bivHomog_iff, single0_add_single1_apply_zero,
        single0_add_single1_apply_one, Nat.sub_add_cancel hn, true_and]
      exact ha.ne'
    have hstep_ind : ∀ m : ℕ, i + m < j → 0 < a (i + m) := fun m => by
      induction m with
      | zero => exact fun _ => by simpa only [add_zero] using hai
      | succ m ih =>
        intro hlt
        obtain ⟨r, hr, hnext⟩ := hL.mConvexSupport _ (hmem_s (by omega) (ih (by omega)))
          _ (hmem_s hjd haj) 0 (by
            simp only [single0_add_single1_apply_zero]
            omega)
        fin_cases r
        · simp only [Fin.zero_eta, single0_add_single1_apply_zero] at hr
          omega
        · have hne := (mem_support_bivHomog_iff.mp hnext).2
          simp only [Fin.mk_one, add_apply, Finsupp.tsub_apply, Finsupp.single_apply, Fin.reduceEq,
            ↓reduceIte, Nat.sub_zero, zero_add, add_assoc] at hne
          exact lt_of_le_of_ne (hnn _ (by omega)) (Ne.symm hne)
    simpa only [Nat.add_sub_cancel' hik.le] using hstep_ind (k - i) (by omega)
  · rintro ⟨hnn, hnozero, hulc⟩
    refine ⟨bivHomog_isHomogeneous d a, hnn_iff.mpr hnn, ?_, (hhess_iff hnn).mpr hulc⟩
    intro α hα β hβ
    obtain ⟨hdegα, hαne⟩ := mem_support_bivHomog_iff.mp hα
    obtain ⟨hdegβ, hβne⟩ := mem_support_bivHomog_iff.mp hβ
    have haα : 0 < a (α 1) := lt_of_le_of_ne (hnn (α 1) (by omega)) (Ne.symm hαne)
    have haβ : 0 < a (β 1) := lt_of_le_of_ne (hnn (β 1) (by omega)) (Ne.symm hβne)
    refine Fin.forall_fin_two.mpr ⟨fun hr => ⟨1, by omega, ?_⟩, fun hr => ⟨0, by omega, ?_⟩⟩
    · simp only [mem_support_bivHomog_iff, add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        Fin.reduceEq, ↓reduceIte, Nat.sub_zero, add_zero]
      exact ⟨by omega, (eq_or_lt_of_le (show α 1 + 1 ≤ β 1 by omega)).elim (· ▸ haβ.ne') fun h =>
        (hnozero _ _ _ (by omega) h (by omega) haα haβ).ne'⟩
    · simp only [mem_support_bivHomog_iff, add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
        Fin.reduceEq, ↓reduceIte, Nat.sub_zero, add_zero]
      exact ⟨by omega, (eq_or_lt_of_le (show β 1 ≤ α 1 - 1 by omega)).elim (· ▸ haβ.ne') fun h =>
        (hnozero _ _ _ h (by omega) (by omega) haβ haα).ne'⟩

private lemma bivHomog_mul_poly {d₁ d₂ : ℕ} {p q : Polynomial ℝ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    bivHomog (d₁ + d₂) (p * q).coeff = bivHomog d₁ p.coeff * bivHomog d₂ q.coeff := by
  have hmon (d m : ℕ) (hm : m ≤ d) (c : ℝ) :
      bivHomog d (Polynomial.monomial m c).coeff =
        MvPolynomial.C c * MvPolynomial.X 0 ^ (d - m) * MvPolynomial.X 1 ^ m := by
    rw [bivHomog, Finset.sum_eq_single m]
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same]
    · exact fun k _ hk => by
        simp only [Polynomial.coeff_monomial, Finsupp.single_eq_of_ne hk, map_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  have hsum (s : Finset ℕ) (d : ℕ) (f : ℕ → Polynomial ℝ) :
      bivHomog d (∑ i ∈ s, f i).coeff = ∑ i ∈ s, bivHomog d (f i).coeff := by
    simp only [bivHomog, Polynomial.finsetSum_coeff, map_sum, Finset.sum_mul]
    exact Finset.sum_comm
  have hmul_eq : p * q = ∑ i ∈ Finset.range (d₁ + 1), ∑ j ∈ Finset.range (d₂ + 1),
      Polynomial.monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs =>
      rw [Polynomial.as_sum_range' p (d₁ + 1) (Nat.lt_succ_of_le hp),
        Polynomial.as_sum_range' q (d₂ + 1) (Nat.lt_succ_of_le hq)]
    simp only [Finset.mul_sum, Finset.sum_mul, Polynomial.monomial_mul_monomial]
    exact Finset.sum_comm
  rw [hmul_eq, hsum, bivHomog, bivHomog, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hi' : i ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [hmon (d₁ + d₂) (i + j) (by omega), map_mul,
    show d₁ + d₂ - (i + j) = (d₁ - i) + (d₂ - j) by omega, pow_add, pow_add]
  ring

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
      have hb0 : bivHomog d (0 : Polynomial ℝ).coeff = 0 := by simp [bivHomog]
      exact hb0 ▸ IsLorentzian.zero d
    · have hlc_pos : 0 < p.leadingCoeff :=
        lt_of_le_of_ne (hnn p.natDegree) (Ne.symm (Polynomial.leadingCoeff_ne_zero.mpr hp0))
      have hroots_nonpos : ∀ r ∈ p.roots, r ≤ 0 := fun r hr => by
        by_contra hpos
        push Not at hpos
        have heval0 : p.eval r = 0 := (Polynomial.mem_roots hp0).mp hr
        have heval_pos : 0 < p.eval r := by
          rw [Polynomial.eval_eq_sum_range]
          exact Finset.sum_pos' (fun k _ => mul_nonneg (hnn k) (pow_nonneg hpos.le k))
            ⟨p.natDegree, Finset.mem_range.mpr (Nat.lt_succ_self _),
              mul_pos hlc_pos (pow_pos hpos _)⟩
        linarith
      have hC_lor (m : ℕ) {c : ℝ} (hc : 0 ≤ c) :
          IsLorentzian m (bivHomog m (Polynomial.C c).coeff) := by
        rw [isLorentzian_bivHomog_iff]
        refine ⟨fun k _ => ?_, fun i k j hik hkj _ _ haj => ?_, fun k hk1 _ => ?_⟩
        · rw [Polynomial.coeff_C]
          split_ifs <;> linarith
        · simp [Polynomial.coeff_C, show j ≠ 0 by omega] at haj
        · simp only [Polynomial.coeff_C, show k + 1 ≠ 0 by omega, ↓reduceIte, mul_zero]
          positivity
      have hprod_lor : ∀ (S : Multiset ℝ), (∀ r ∈ S, r ≤ 0) →
          IsLorentzian S.card
            (bivHomog S.card (S.map fun r => Polynomial.X - Polynomial.C r).prod.coeff) := by
        intro S
        induction S using Multiset.induction_on with
        | empty =>
          intro _
          simpa only [Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero, map_one] using
            hC_lor 0 zero_le_one
        | cons r S ih =>
          intro hS
          have hr : r ≤ 0 := hS r (Multiset.mem_cons_self r S)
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
          exact hlin.mul (ih fun x hx => hS x (Multiset.mem_cons_of_mem hx))
      have hcard : p.roots.card = p.natDegree := hsplit.natDegree_eq_card_roots.symm
      have hmul := (hC_lor (d - p.natDegree) hlc_pos.le).mul (hprod_lor p.roots hroots_nonpos)
      rw [← bivHomog_mul_poly (d₁ := d - p.natDegree) (d₂ := p.roots.card)
        (by simp only [Polynomial.natDegree_C, Nat.zero_le])
        (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card (s := p.roots)).le,
        ← hsplit.eq_prod_roots, hcard, Nat.sub_add_cancel hdeg] at hmul
      exact hmul
  exact ⟨hlor, (isLorentzian_bivHomog_iff.mp hlor).2.2⟩

end Bivariate

end Cslib.Lorentzian
