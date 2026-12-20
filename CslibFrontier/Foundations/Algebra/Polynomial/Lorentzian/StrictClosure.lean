/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Operators
public import CslibFrontier.Init
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closure of Strictly Lorentzian Polynomials

Proves that `IsLorentzian d` coincides with `InStrictLorentzianClosure d`, the coefficientwise
topological closure of `IsStrictlyLorentzian d` (Brändén–Huh 2020, Theorems 2.25 & 2.30).

## Main results

* `Cslib.Lorentzian.isLorentzian_iff_inStrictLorentzianClosure`: a degree-`d` homogeneous
  polynomial is Lorentzian if and only if it is a coefficientwise limit of strictly Lorentzian
  polynomials.

## Implementation notes

The forward direction uses a zero-Puiseux perturbation without Puiseux series: given a nonzero
Lorentzian polynomial `P`, first apply a strictly positive linear perturbation
`Q_k = linearSubst (1 + ε_k J) P` so every degree-`d` monomial has strictly positive coefficient
(`linearSubst_pos_isAllPosCoeff`), then scale each monomial `x^α` by the falling-weight factor
`∏ i, wFac ε_k (α i)` (`strictPerturb`). The Hessian of every `(d - 2)`-th derivative of
`strictPerturb ε Q` decomposes as `c • (Dᵀ H_Q D) - c • E` with `E` strictly positive definite,
which yields strict Lorentzian signature via `HasAtMostOnePosEig.strict_sub_of_quad_pos`.
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open Cslib.ForMathlib.MvPolynomial (linearSubst linearSubst_one)
open scoped BigOperators

section StrictClosure

private def wFac (ε : ℝ) (n : ℕ) : ℝ :=
  ∏ r ∈ Finset.range n, (1 - (r : ℝ) * ε)

private lemma wFac_pos {ε : ℝ} {d n : ℕ} (hε : 0 ≤ ε) (hεd : (d : ℝ) * ε < 1) (hn : n ≤ d) :
    0 < wFac ε n :=
  Finset.prod_pos fun r hr => by
    have hrle : (r : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.mp hr).le.trans hn
    nlinarith

variable {σ : Type*} [Fintype σ]

private noncomputable def strictPerturb (ε : ℝ) (Q : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ α ∈ Q.support, MvPolynomial.monomial α ((∏ i : σ, wFac ε (α i)) * Q.coeff α)

private lemma coeff_strictPerturb (ε : ℝ) (Q : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    (strictPerturb ε Q).coeff α = (∏ i : σ, wFac ε (α i)) * Q.coeff α := by
  classical
  simp only [strictPerturb, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq]
  split_ifs with hα
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]

/-- Equivalent iterated-derivative characterization of `IsStrictlyLorentzian`. -/
private lemma isStrictlyLorentzian_iff_iterPDeriv {d : ℕ} {R : MvPolynomial σ ℝ} :
    IsStrictlyLorentzian d R ↔
      IsAllPosCoeff d R ∧
        ∀ γ : σ →₀ ℕ, (∑ i : σ, γ i) + 2 = d →
          ∀ u v : σ → ℝ,
            0 < dotProduct u ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec u) →
            (∀ c : ℝ, v ≠ c • u) →
            dotProduct u ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec u) *
              dotProduct v ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec v) <
            (dotProduct u ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec v)) ^ 2 := by
  classical
  induction d generalizing R with
  | zero => exact ⟨fun h => ⟨h, fun _ hγ => by omega⟩, And.left⟩
  | succ d ih =>
    match d with
    | 0 => exact ⟨fun h => ⟨h, fun _ hγ => by omega⟩, And.left⟩
    | 1 =>
      simp only [IsStrictlyLorentzian]
      refine ⟨fun ⟨hpos, hstrict⟩ => ⟨hpos, fun γ hγ u v hu huv => ?_⟩,
        fun ⟨hpos, hstrict⟩ => ⟨hpos, fun u v hu huv => ?_⟩⟩
      · rw [finsupp_eq_zero_of_sum_eq_zero (by omega : ∑ i : σ, γ i = 0), iterPDeriv_zero] at hu ⊢
        exact hstrict u v hu huv
      · simpa only [iterPDeriv_zero] using hstrict 0
          (by simp only [FunLike.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_add]) u v
          (by simpa only [iterPDeriv_zero] using hu) huv
    | d + 2 =>
      simp only [IsStrictlyLorentzian]
      refine ⟨fun ⟨hpos, hpderiv⟩ => ⟨hpos, fun γ hγ => ?_⟩,
        fun ⟨hpos, hstrict⟩ => ⟨hpos, fun i => ih.mpr ⟨hpos.pderiv i, fun γ' hγ' => ?_⟩⟩⟩
      · obtain ⟨i, hγ_eq, hsum'⟩ :=
          finsupp_exists_sub_single (m := d) (by omega : ∑ i : σ, γ i = d + 1)
        have hiter : iterPDeriv γ R =
            iterPDeriv (γ - Finsupp.single i 1) (MvPolynomial.pderiv i R) := by
          rw [iterPDeriv_pderiv, ← iterPDeriv_add_single, ← hγ_eq]
        rw [hiter]
        exact (ih.mp (hpderiv i)).2 _ (by omega)
      · rw [iterPDeriv_pderiv, ← iterPDeriv_add_single]
        refine hstrict _ ?_
        rw [finsupp_sum_add_single]
        omega

/-- Applying `strictPerturb ε` (`0 < ε < 1 / d`) to a Lorentzian polynomial with all positive
top-degree coefficients yields a strictly Lorentzian polynomial. -/
private lemma strictPerturb_isStrictlyLorentzian
    {d : ℕ} {Q : MvPolynomial σ ℝ} (hQlor : IsLorentzian d Q) (hQpos : IsAllPosCoeff d Q)
    {ε : ℝ} (hε : 0 < ε) (hεd : (d : ℝ) * ε < 1) :
    IsStrictlyLorentzian d (strictPerturb ε Q) := by
  classical
  rw [isStrictlyLorentzian_iff_iterPDeriv]
  -- Step 1: all degree-`d` coefficients of `strictPerturb ε Q` remain strictly positive.
  have hposF : IsAllPosCoeff d (strictPerturb ε Q) :=
    ⟨fun {α} hα => hQpos.isHomogeneous fun h => hα (by rw [coeff_strictPerturb, h, mul_zero]),
      fun α hα => by
        rw [coeff_strictPerturb]
        exact mul_pos (Finset.prod_pos fun i _ => wFac_pos hε.le hεd <|
          hα ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
          (hQpos.coeff_pos α hα)⟩
  -- Step 2: decompose each degree-`2` Hessian as `c • (Dᵀ H_Q D) - c • E` with `E ≻ 0`.
  refine ⟨hposF, fun γ hγ u v hu huv => ?_⟩
  set H_F := MvPolynomial.hessian 0 (iterPDeriv γ (strictPerturb ε Q))
  let H_Q := MvPolynomial.hessian 0 (iterPDeriv γ Q)
  let c : ℝ := ∏ k : σ, wFac ε (γ k)
  have hc : 0 < c := Finset.prod_pos fun k _ => wFac_pos hε.le hεd <|
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans (by omega)
  let D : Matrix σ σ ℝ := Matrix.diagonal fun i => 1 - (γ i : ℝ) * ε
  let E : Matrix σ σ ℝ := Matrix.diagonal fun i => ε * (1 - (γ i : ℝ) * ε) * H_Q i i
  have hstep (δ : σ →₀ ℕ) (m : σ) :
      ∏ k : σ, wFac ε ((δ + Finsupp.single m (1 : ℕ)) k) =
        (∏ k : σ, wFac ε (δ k)) * (1 - (δ m : ℝ) * ε) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ m),
      Finset.prod_congr rfl fun k hk => by
        rw [add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hk), add_zero]]
    simp only [add_apply, Finsupp.single_eq_same, wFac, Finset.prod_range_succ]
    ring
  have hHF_eq : H_F = c • (Dᵀ * H_Q * D) - c • E := by
    ext i j
    simp only [H_F, H_Q, D, E, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_transpose,
      Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply, smul_eq_mul,
      hessian_iterPDeriv_zero_entry, coeff_strictPerturb]
    rw [hstep, hstep]
    simp only [c, add_apply, Finsupp.single_apply, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      ring
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      ring
  have hK : HasAtMostOnePosEig (c • (Dᵀ * H_Q * D)) :=
    hasAtMostOnePosEig_smul ((hQlor.hessian_hasAtMostOnePosEig γ hγ).transpose_mul D) hc.le
  have hEsym : (c • E).IsSymm := by
    simp only [Matrix.IsSymm, transpose_smul, E, Matrix.diagonal_transpose]
  have hEpos : ∀ w : σ → ℝ, w ≠ 0 → 0 < dotProduct w ((c • E).mulVec w) := by
    intro w hw0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
    have hdiag (i : σ) : 0 < c * (ε * (1 - (γ i : ℝ) * ε) * H_Q i i) := by
      have hγi : (γ i : ℝ) < d := by
        have : γ i ≤ ∑ m : σ, γ m :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        exact_mod_cast (by omega : γ i < d)
      have hHQ : 0 < H_Q i i := by
        rw [show H_Q i i = _ from hessian_iterPDeriv_zero_entry γ Q i i]
        exact mul_pos (hQpos.coeff_pos _ (by
            rw [finsupp_sum_add_single, finsupp_sum_add_single]
            omega))
          (Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      exact mul_pos hc (mul_pos (mul_pos hε (by nlinarith)) hHQ)
    have hdot : dotProduct w ((c • E).mulVec w) =
        ∑ i : σ, c * (ε * (1 - (γ i : ℝ) * ε) * H_Q i i) * (w i) ^ 2 := by
      simp only [dotProduct, smul_mulVec, Pi.smul_apply, smul_eq_mul, E, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hdot]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hdiag i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hdiag i₀) (sq_pos_of_ne_zero hi₀)⟩
  rw [hHF_eq] at hu ⊢
  exact hK.strict_sub_of_quad_pos hEsym hEpos hu huv

private lemma isAllPosCoeff_mul {d₁ d₂ : ℕ}
    {P Q : MvPolynomial σ ℝ} (hP : IsAllPosCoeff d₁ P) (hQ : IsAllPosCoeff d₂ Q) :
    IsAllPosCoeff (d₁ + d₂) (P * Q) := by
  classical
  refine ⟨hP.isHomogeneous.mul hQ.isHomogeneous, fun α hα => ?_⟩
  have hsplit : ∀ (m : ℕ) (γ : σ →₀ ℕ), m ≤ ∑ i : σ, γ i →
      ∃ γ₁ γ₂ : σ →₀ ℕ, γ₁ + γ₂ = γ ∧ ∑ i : σ, γ₁ i = m := by
    intro m
    induction m with
    | zero => exact fun γ _ => ⟨0, γ, zero_add γ, by simp⟩
    | succ m ih =>
      intro γ hγ
      obtain ⟨γ₁, γ₂, rfl, hsum1⟩ := ih γ (by omega)
      have hsum2 : ∑ i : σ, γ₂ i ≠ 0 := by
        simp only [add_apply, Finset.sum_add_distrib] at hγ
        omega
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum2
      refine ⟨γ₁ + Finsupp.single i 1, γ₂ - Finsupp.single i 1, ?_, by
        rw [finsupp_sum_add_single, hsum1]⟩
      rw [add_assoc, add_comm (Finsupp.single i 1),
        tsub_add_cancel_of_le (finsupp_single_le_of_pos (Nat.pos_of_ne_zero hi))]
  obtain ⟨α₁, α₂, rfl, hsum1⟩ := hsplit d₁ α (by omega)
  simp only [add_apply, Finset.sum_add_distrib] at hα
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_pos' (fun p _ => mul_nonneg (hP.coeff_nonneg p.1) (hQ.coeff_nonneg p.2))
    ⟨(α₁, α₂), Finset.mem_antidiagonal.mpr rfl,
      mul_pos (hP.coeff_pos α₁ hsum1) (hQ.coeff_pos α₂ (by omega))⟩

private lemma isAllPosCoeff_pow {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : IsAllPosCoeff d P) (n : ℕ) :
    IsAllPosCoeff (n * d) (P ^ n) := by
  classical
  induction n with
  | zero =>
    refine ⟨by simpa only [zero_mul, pow_zero, map_one] using
        MvPolynomial.isHomogeneous_C σ (1 : ℝ),
      fun α hα => ?_⟩
    simp [finsupp_eq_zero_of_sum_eq_zero (by omega : ∑ i : σ, α i = 0)]
  | succ n ih => simpa only [pow_succ, Nat.succ_mul] using isAllPosCoeff_mul ih hP

/-- Substituting a strictly positive matrix into any nonzero nonnegative homogeneous polynomial
yields strictly positive coefficients on every degree-`d` monomial. -/
private lemma linearSubst_pos_isAllPosCoeff
    {d : ℕ} {P : MvPolynomial σ ℝ} (hdeg : P.IsHomogeneous d) (hnn : ∀ α, 0 ≤ P.coeff α)
    (hne : P ≠ 0) {A : Matrix σ σ ℝ} (hA : ∀ i j, 0 < A i j) :
    IsAllPosCoeff d (linearSubst A P) := by
  classical
  refine ⟨isHomogeneous_linearSubst A hdeg, fun β hβ => ?_⟩
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hne
  have hα₀_pos : 0 < P.coeff α₀ :=
    lt_of_le_of_ne (hnn α₀) (Ne.symm (MvPolynomial.mem_support_iff.mp hα₀))
  have hdegα₀ : ∑ i ∈ α₀.support, α₀ i = d := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using
      hdeg (MvPolynomial.mem_support_iff.mp hα₀)
  have hlin_pos (i : σ) : IsAllPosCoeff 1 (linearSubst A (MvPolynomial.X i)) := by
    rw [linearSubst, MvPolynomial.aeval_X]
    refine ⟨MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ => by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C σ (A i j)).mul (MvPolynomial.isHomogeneous_X ℝ j),
      fun γ hγ => ?_⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : σ, γ k ≠ 0)
    rw [finsupp_eq_single_of_sum_eq_one hγ hj₀, MvPolynomial.coeff_sum]
    simpa only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj Nat.one_ne_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hA i j₀
  have hprod_pos : ∀ s : Finset σ,
      IsAllPosCoeff (∑ i ∈ s, α₀ i) (∏ i ∈ s, linearSubst A (MvPolynomial.X i) ^ α₀ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simpa only [Finset.sum_empty, Finset.prod_empty, map_one] using
          MvPolynomial.isHomogeneous_C σ (1 : ℝ), fun γ hγ => ?_⟩
      simp [finsupp_eq_zero_of_sum_eq_zero (by simpa only [Finset.sum_empty] using hγ)]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact isAllPosCoeff_mul (by simpa only [mul_one] using isAllPosCoeff_pow (hlin_pos i) (α₀ i))
        ih
  have hmon_pos : 0 < (linearSubst A (MvPolynomial.monomial α₀ (P.coeff α₀))).coeff β := by
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C, Algebra.algebraMap_eq_smul_one,
      ← MvPolynomial.C_eq_smul_one, MvPolynomial.coeff_C_mul, map_finsuppProd, Finsupp.prod,
      Finset.prod_congr rfl fun i _ => map_pow (linearSubst A) (MvPolynomial.X i) (α₀ i)]
    exact mul_pos hα₀_pos ((hdegα₀ ▸ hprod_pos α₀.support).coeff_pos β hβ)
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_pos' (fun α _ => isNonnegCoeff_linearSubst (fun i j => (hA i j).le)
    (fun γ => by
      rw [MvPolynomial.coeff_monomial]
      split_ifs
      · exact hnn α
      · exact le_rfl) β) ⟨α₀, hα₀, hmon_pos⟩

private lemma sum_X_pow_isLorentzian (d : ℕ) :
    IsLorentzian d ((∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) ^ d) := by
  let A : Matrix (Fin 1) σ ℝ := Matrix.of fun _ _ => 1
  have hX0 : IsLorentzian d ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d) := by
    have hdeg : ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d).IsHomogeneous d := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 1)).pow d
    refine ⟨hdeg, isNonnegCoeff_pow (fun α => by
      rw [MvPolynomial.coeff_X]
      split_ifs <;> positivity) d, ?_, fun α _ => ⟨hessian_isSymm _ 0, fun u v _ => ?_⟩⟩
    · intro α hα β hβ i hi
      have hdegα : ∑ k : Fin 1, α k = d :=
        (finsupp_weight_one_eq_sum α).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hα))
      have hdegβ : ∑ k : Fin 1, β k = d :=
        (finsupp_weight_one_eq_sum β).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hβ))
      obtain rfl : i = 0 := Subsingleton.elim i 0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hdegα hdegβ
      omega
    · simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      exact le_of_eq (by ring)
  have heq : linearSubst A ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d) =
      (∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) ^ d := by
    rw [map_pow, linearSubst, MvPolynomial.aeval_X]
    simp [A]
  exact heq ▸ hX0.linearSubst (A := A) (fun _ _ => zero_le_one)

/-- **Brändén–Huh Theorems 2.25 & 2.30 (Lorentzian ↔ Closure of Strictly Lorentzian)**. -/
theorem isLorentzian_iff_inStrictLorentzianClosure {d : ℕ} {P : MvPolynomial σ ℝ} :
    IsLorentzian d P ↔ InStrictLorentzianClosure d P := by
  classical
  constructor
  · intro hP
    refine ⟨hP.isHomogeneous, ?_⟩
    by_cases hP0 : P = 0
    · -- Zero polynomial: scale a strictly Lorentzian perturbation of `(∑ X_i)^d` to `0`.
      subst hP0
      cases d with
      | zero =>
        refine ⟨fun k => MvPolynomial.C (1 / ((k : ℝ) + 1)), fun k =>
          ⟨MvPolynomial.isHomogeneous_C σ _, fun α hα => by
            rw [finsupp_eq_zero_of_sum_eq_zero hα, MvPolynomial.coeff_C]
            simp only [↓reduceIte]
            positivity⟩,
          fun α => by
            simp only [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_C]
            split_ifs
            · exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            · exact tendsto_const_nhds⟩
      | succ d =>
        by_cases hσ : IsEmpty σ
        · refine ⟨fun _ => 0, fun _ => isStrictlyLorentzian_iff_iterPDeriv.mpr
            ⟨⟨MvPolynomial.isHomogeneous_zero _ _ _, fun α hα => by
                have : ∑ i : σ, α i = 0 := Finset.sum_eq_zero fun i _ => (hσ.false i).elim
                omega⟩,
              fun γ _ u _ hu _ => by
                simp only [iterPDeriv_zero_poly, hessian_zero, zero_mulVec, dotProduct_zero,
                  lt_self_iff_false] at hu⟩,
            fun _ => tendsto_const_nhds⟩
        · rw [not_isEmpty_iff] at hσ
          let Q : MvPolynomial σ ℝ := (∑ i : σ, MvPolynomial.X i) ^ (d + 1)
          have hQlor : IsLorentzian (d + 1) Q := sum_X_pow_isLorentzian (d + 1)
          have hQne : Q ≠ 0 := fun h => by
            have := congrArg (MvPolynomial.eval (fun _ : σ => (1 : ℝ))) h
            simp only [Q, map_pow, map_sum, MvPolynomial.eval_X, map_zero, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul, mul_one] at this
            exact pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) this
          have hε₀d : ((d + 1 : ℕ) : ℝ) * (1 / (d + 2 : ℝ)) < 1 := by
            rw [mul_one_div, div_lt_one (by positivity)]
            push_cast
            linarith
          let Bseq : ℕ → Matrix σ σ ℝ := fun k _ _ => 1 / ((k : ℝ) + 1)
          have hBpos (k : ℕ) (i j : σ) : 0 < Bseq k i j := by positivity
          have hBlim (i j : σ) : Filter.Tendsto (fun k => Bseq k i j) Filter.atTop
              (nhds ((0 : Matrix σ σ ℝ) i j)) := tendsto_one_div_add_atTop_nhds_zero_nat
          have hB0 : linearSubst (0 : Matrix σ σ ℝ) Q = 0 := by simp [Q, linearSubst]
          refine ⟨fun k => strictPerturb (1 / (d + 2 : ℝ)) (linearSubst (Bseq k) Q), fun k =>
            strictPerturb_isStrictlyLorentzian
              (hQlor.linearSubst fun i j => (hBpos k i j).le)
              (linearSubst_pos_isAllPosCoeff hQlor.isHomogeneous hQlor.coeff_nonneg hQne (hBpos k))
              (by positivity) hε₀d, fun α => ?_⟩
          simp_rw [coeff_strictPerturb]
          simpa only [hB0, AddMonoidAlgebra.coeff_zero, zero_apply, mul_zero] using
            (tendsto_coeff_linearSubst hBlim Q α).const_mul
              (∏ i : σ, wFac (1 / (d + 2 : ℝ)) (α i))
    · -- Nonzero polynomial: apply `strictPerturb ε_k` to `linearSubst (1 + ε_k J) P`.
      let εseq : ℕ → ℝ := fun k => 1 / ((d + 2 : ℝ) * ((k : ℝ) + 1))
      have hε_pos (k : ℕ) : 0 < εseq k := by positivity
      have hε_d (k : ℕ) : (d : ℝ) * εseq k < 1 := by
        dsimp only [εseq]
        rw [mul_one_div, div_lt_one (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hε_lim : Filter.Tendsto εseq Filter.atTop (nhds 0) := by
        simpa only [εseq, one_div_mul_one_div, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (d + 2 : ℝ))
      let Aseq : ℕ → Matrix σ σ ℝ := fun k i j => (1 : Matrix σ σ ℝ) i j + εseq k
      have hA_pos (k : ℕ) (i j : σ) : 0 < Aseq k i j := by
        simp only [Aseq, Matrix.one_apply]
        split_ifs <;> linarith [hε_pos k]
      have hA_lim (i j : σ) : Filter.Tendsto (fun k => Aseq k i j) Filter.atTop
          (nhds ((1 : Matrix σ σ ℝ) i j)) := by
        simpa only [Aseq, add_zero] using hε_lim.const_add ((1 : Matrix σ σ ℝ) i j)
      refine ⟨fun k => strictPerturb (εseq k) (linearSubst (Aseq k) P), fun k =>
        strictPerturb_isStrictlyLorentzian (hP.linearSubst fun i j => (hA_pos k i j).le)
          (linearSubst_pos_isAllPosCoeff hP.isHomogeneous hP.coeff_nonneg hP0 (hA_pos k))
          (hε_pos k) (hε_d k), fun α => ?_⟩
      simp_rw [coeff_strictPerturb]
      have hwlim :
          Filter.Tendsto (fun k => ∏ i : σ, wFac (εseq k) (α i)) Filter.atTop (nhds 1) := by
        have h1 (i : σ) : Filter.Tendsto (fun k => wFac (εseq k) (α i)) Filter.atTop (nhds 1) := by
          have h := tendsto_finsetProd (Finset.range (α i)) fun r _ => by
            simpa only [mul_zero, sub_zero] using (hε_lim.const_mul (r : ℝ)).const_sub 1
          rwa [Finset.prod_const_one] at h
        have h2 := tendsto_finsetProd Finset.univ fun i _ => h1 i
        rwa [Finset.prod_const_one] at h2
      simpa only [one_mul, linearSubst_one] using hwlim.mul (tendsto_coeff_linearSubst hA_lim P α)
  · rintro ⟨hdeg, seq, hseq, hlim⟩
    exact isLorentzian_of_tendsto hdeg (fun k => (hseq k).isLorentzian) hlim

end StrictClosure

end Cslib.Lorentzian
