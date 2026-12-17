/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Operators
public import CslibFrontier.Init
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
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

private lemma wFac_zero (ε : ℝ) : wFac ε 0 = 1 := by
  simp only [wFac, Finset.range_zero, Finset.prod_empty]

private lemma wFac_succ (ε : ℝ) (n : ℕ) : wFac ε (n + 1) = wFac ε n * (1 - (n : ℝ) * ε) := by
  simp only [wFac, Finset.prod_range_succ]

private lemma wFac_pos {ε : ℝ} {d n : ℕ} (hε : 0 ≤ ε) (hεd : (d : ℝ) * ε < 1) (hn : n ≤ d) :
    0 < wFac ε n := by
  unfold wFac
  refine Finset.prod_pos fun r hr => ?_
  have hrlt : r < d := lt_of_lt_of_le (Finset.mem_range.mp hr) hn
  have hcast : (r : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hrlt
  have hmul : (r : ℝ) * ε ≤ (d : ℝ) * ε := mul_le_mul_of_nonneg_right hcast.le hε
  linarith

private lemma tendsto_wFac {εseq : ℕ → ℝ} (hlim : Filter.Tendsto εseq Filter.atTop (nhds 0))
    (n : ℕ) : Filter.Tendsto (fun k => wFac (εseq k) n) Filter.atTop (nhds 1) := by
  induction n with
  | zero =>
    simp only [wFac_zero]
    exact tendsto_const_nhds
  | succ n ih =>
    simp_rw [wFac_succ]
    have h1 : Filter.Tendsto (fun k => 1 - (n : ℝ) * εseq k) Filter.atTop (nhds 1) := by
      simpa only [mul_zero, sub_zero] using (hlim.const_mul (n : ℝ)).const_sub 1
    simpa only [mul_one] using ih.mul h1

variable {σ : Type*} [Fintype σ]

private noncomputable def strictPerturb (ε : ℝ) (Q : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ α ∈ Q.support, MvPolynomial.monomial α ((∏ i : σ, wFac ε (α i)) * Q.coeff α)

private lemma coeff_strictPerturb (ε : ℝ) (Q : MvPolynomial σ ℝ) (α : σ →₀ ℕ) :
    (strictPerturb ε Q).coeff α = (∏ i : σ, wFac ε (α i)) * Q.coeff α := by
  classical
  unfold strictPerturb
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ Q.support
  · simp only [Finset.sum_ite_eq, hα, ↓reduceIte]
  · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero]
    exact Finset.sum_eq_zero fun β hβ => by
      have hne : ¬ β = α := fun h => hα (h ▸ hβ)
      simp only [Ne.symm hne, ↓reduceIte]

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
  | zero =>
    simp only [IsStrictlyLorentzian]
    exact ⟨fun h => ⟨h, fun _ hγ => by omega⟩, fun h => h.1⟩
  | succ d ih =>
    cases d with
    | zero =>
      simp only [IsStrictlyLorentzian]
      exact ⟨fun h => ⟨h, fun _ hγ => by omega⟩, fun h => h.1⟩
    | succ d =>
      cases d with
      | zero =>
        simp only [IsStrictlyLorentzian]
        constructor
        · rintro ⟨hpos, hstrict⟩
          refine ⟨hpos, fun γ hγ u v hu huv => ?_⟩
          rw [finsupp_eq_zero_of_sum_eq_zero (by omega : ∑ i : σ, γ i = 0), iterPDeriv_zero]
            at hu ⊢
          exact hstrict u v hu huv
        · rintro ⟨hpos, hstrict⟩
          refine ⟨hpos, fun u v hu huv => ?_⟩
          have h0 := hstrict 0 (by
            simp only [FunLike.coe_zero, Pi.zero_apply, Finset.sum_const_zero, zero_add])
          rw [iterPDeriv_zero] at h0
          exact h0 u v hu huv
      | succ d =>
        simp only [IsStrictlyLorentzian]
        constructor
        · rintro ⟨hpos, hpderiv⟩
          refine ⟨hpos, fun γ hγ => ?_⟩
          obtain ⟨i, hγ_eq, hsum'⟩ := finsupp_exists_sub_single (m := d) (by omega :
            ∑ i : σ, γ i = d + 1)
          have hiter : iterPDeriv γ R =
              iterPDeriv (γ - Finsupp.single i (1 : ℕ)) (MvPolynomial.pderiv i R) := by
            conv_lhs => rw [hγ_eq]
            rw [add_comm, iterPDeriv_add, iterPDeriv_single]
          rw [hiter]
          exact ((ih.mp (hpderiv i)).2) _ (by omega)
        · rintro ⟨hpos, hstrict⟩
          refine ⟨hpos, fun i => ih.mpr ⟨hpos.pderiv i, fun γ' hγ' => ?_⟩⟩
          rw [iterPDeriv_pderiv, ← iterPDeriv_add_single]
          have hsum : (∑ j : σ, (γ' + Finsupp.single i (1 : ℕ)) j) + 2 = d + 3 := by
            rw [finsupp_sum_add_single]
            omega
          exact hstrict _ hsum

/-- Applying `strictPerturb ε` (`0 < ε < 1 / d`) to a Lorentzian polynomial with all positive
top-degree coefficients yields a strictly Lorentzian polynomial. -/
private lemma strictPerturb_isStrictlyLorentzian
    {d : ℕ} {Q : MvPolynomial σ ℝ} (hQlor : IsLorentzian d Q) (hQpos : IsAllPosCoeff d Q)
    {ε : ℝ} (hε : 0 < ε) (hεd : (d : ℝ) * ε < 1) :
    IsStrictlyLorentzian d (strictPerturb ε Q) := by
  classical
  rw [isStrictlyLorentzian_iff_iterPDeriv]
  -- Step 1: all degree-`d` coefficients of `strictPerturb ε Q` remain strictly positive.
  have hposF : IsAllPosCoeff d (strictPerturb ε Q) := by
    refine ⟨?_, ?_⟩
    · intro α hα
      rw [coeff_strictPerturb] at hα
      have hne : Q.coeff α ≠ 0 := fun h => hα (by rw [h, mul_zero])
      exact hQpos.isHomogeneous hne
    · intro α hα
      rw [coeff_strictPerturb]
      refine mul_pos (Finset.prod_pos fun i _ => ?_) (hQpos.coeff_pos α hα)
      have hle : α i ≤ d := by
        rw [← hα]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      exact wFac_pos hε.le hεd hle
  -- Step 2: decompose each degree-`2` Hessian as `c • (Dᵀ H_Q D) - c • E` with `E ≻ 0`.
  refine ⟨hposF, fun γ hγ u v hu huv => ?_⟩
  let H_F := MvPolynomial.hessian 0 (iterPDeriv γ (strictPerturb ε Q))
  let H_Q := MvPolynomial.hessian 0 (iterPDeriv γ Q)
  let c : ℝ := ∏ k : σ, wFac ε (γ k)
  have hc : 0 < c := Finset.prod_pos fun k _ => by
    have hle : γ k ≤ d := by
      have : γ k ≤ ∑ m : σ, γ m :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    exact wFac_pos hε.le hεd hle
  let D : Matrix σ σ ℝ := Matrix.diagonal fun i => 1 - (γ i : ℝ) * ε
  let E : Matrix σ σ ℝ := Matrix.diagonal fun i => ε * (1 - (γ i : ℝ) * ε) * H_Q i i
  have hHF_eq : H_F = c • (Dᵀ * H_Q * D) - c • E := by
    ext i j
    have hDT : Dᵀ = D := Matrix.diagonal_transpose _
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, hDT,
      Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [H_F, H_Q, smul_eq_mul, hessian_iterPDeriv_zero_entry, coeff_strictPerturb,
      E, Matrix.diagonal_apply]
    have hprod_split :
        ∏ k : σ, wFac ε ((γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) k) =
        c * if i = j then (1 - (γ i : ℝ) * ε) * (1 - ((γ i : ℝ) + 1) * ε)
          else (1 - (γ i : ℝ) * ε) * (1 - (γ j : ℝ) * ε) := by
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, c]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        have hrest : ∏ k ∈ Finset.univ.erase i,
              wFac ε ((γ + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) k) =
            ∏ k ∈ Finset.univ.erase i, wFac ε (γ k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hne : k ≠ i := Finset.ne_of_mem_erase hk
          rw [add_apply, add_apply, Finsupp.single_eq_of_ne hne, add_zero, add_zero]
        have hi_eq : (γ + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) i = γ i + 1 + 1 := by
          simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
        rw [hrest, hi_eq, wFac_succ, wFac_succ]
        push_cast
        ring
      · simp only [hij, ↓reduceIte, c]
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hj_mem,
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hj_mem]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
              wFac ε ((γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) k) =
            ∏ k ∈ (Finset.univ.erase i).erase j, wFac ε (γ k) := by
          refine Finset.prod_congr rfl fun k hk => ?_
          have hkj : k ≠ j := Finset.ne_of_mem_erase hk
          have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
          rw [add_apply, add_apply, Finsupp.single_eq_of_ne hki,
            Finsupp.single_eq_of_ne hkj, add_zero, add_zero]
        have hi_eq : (γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) i = γ i + 1 := by
          rw [add_apply, add_apply, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hij, add_zero]
        have hj_eq : (γ + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)) j = γ j + 1 := by
          rw [add_apply, add_apply, Finsupp.single_eq_of_ne (Ne.symm hij),
            Finsupp.single_eq_same, add_zero]
        rw [hrest, hi_eq, hj_eq, wFac_succ, wFac_succ]
        ring
    rw [hprod_split]
    split_ifs with hij
    · subst hij
      ring
    · ring
  have hK : HasAtMostOnePosEig (c • (Dᵀ * H_Q * D)) :=
    hasAtMostOnePosEig_smul ((hQlor.hessian_hasAtMostOnePosEig γ hγ).transpose_mul D) hc.le
  have hEsym : (c • E).IsSymm := by
    have hET : Eᵀ = E := Matrix.diagonal_transpose _
    rw [Matrix.IsSymm, transpose_smul, hET]
  have hEpos : ∀ w : σ → ℝ, w ≠ 0 → 0 < dotProduct w ((c • E).mulVec w) := by
    intro w hw0
    have hex : ∃ i : σ, w i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw0 (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hdiag_pos : ∀ i : σ, 0 < c * (ε * (1 - (γ i : ℝ) * ε) * H_Q i i) := fun i => by
      have hγi_lt : γ i < d := by
        have : γ i ≤ ∑ m : σ, γ m :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have h1 : 0 < 1 - (γ i : ℝ) * ε := by
        have hcast : (γ i : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hγi_lt
        have hmul : (γ i : ℝ) * ε ≤ (d : ℝ) * ε := mul_le_mul_of_nonneg_right hcast.le hε.le
        linarith
      have hHQ_pos : 0 < H_Q i i := by
        dsimp only [H_Q]
        rw [hessian_iterPDeriv_zero_entry]
        have hsum_d :
            ∑ k : σ, (γ + Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ)) k = d := by
          rw [finsupp_sum_add_single, finsupp_sum_add_single]
          omega
        exact mul_pos (hQpos.coeff_pos _ hsum_d)
          (Finset.prod_pos fun k _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
      exact mul_pos hc (mul_pos (mul_pos hε h1) hHQ_pos)
    have hdot_eq : dotProduct w ((c • E).mulVec w) =
        ∑ i : σ, c * (ε * (1 - (γ i : ℝ) * ε) * H_Q i i) * (w i) ^ 2 := by
      sum_ring [dotProduct, smul_mulVec, Pi.smul_apply, smul_eq_mul, E, Matrix.mulVec_diagonal]
    rw [hdot_eq]
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hdiag_pos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hdiag_pos i₀) (sq_pos_of_ne_zero hi₀)⟩
  change dotProduct u (H_F.mulVec u) * dotProduct v (H_F.mulVec v) <
      (dotProduct u (H_F.mulVec v)) ^ 2
  change 0 < dotProduct u (H_F.mulVec u) at hu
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
    | zero =>
      intro γ _
      exact ⟨0, γ, zero_add γ, by simp only [FunLike.coe_zero, Pi.zero_apply,
        Finset.sum_const_zero]⟩
    | succ m ih =>
      intro γ hγ
      obtain ⟨γ₁, γ₂, hadd, hsum1⟩ := ih γ (by omega)
      have hsum2 : 0 < ∑ i : σ, γ₂ i := by
        have htot : ∑ i : σ, γ₁ i + ∑ i : σ, γ₂ i = ∑ i : σ, γ i := by
          rw [← Finset.sum_add_distrib, ← hadd]
          rfl
        omega
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum2.ne'
      have hle : Finsupp.single i (1 : ℕ) ≤ γ₂ := finsupp_single_le_of_pos (Nat.pos_of_ne_zero hi)
      refine ⟨γ₁ + Finsupp.single i (1 : ℕ), γ₂ - Finsupp.single i (1 : ℕ), ?_, ?_⟩
      · rw [add_assoc, add_comm (Finsupp.single i (1 : ℕ)), tsub_add_cancel_of_le hle, hadd]
      · rw [finsupp_sum_add_single, hsum1]
  obtain ⟨α₁, α₂, hadd, hsum1⟩ := hsplit d₁ α (by omega)
  have hsum2 : ∑ i : σ, α₂ i = d₂ := by
    have htot : ∑ i : σ, α₁ i + ∑ i : σ, α₂ i = ∑ i : σ, α i := by
      rw [← Finset.sum_add_distrib, ← hadd]
      rfl
    omega
  rw [MvPolynomial.coeff_mul]
  have hmem : (α₁, α₂) ∈ Finset.antidiagonal α := Finset.mem_antidiagonal.mpr hadd
  refine Finset.sum_pos' (fun p _ => mul_nonneg (hP.coeff_nonneg p.1) (hQ.coeff_nonneg p.2))
    ⟨(α₁, α₂), hmem, mul_pos (hP.coeff_pos α₁ hsum1) (hQ.coeff_pos α₂ hsum2)⟩

private lemma isAllPosCoeff_pow {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : IsAllPosCoeff d P) (n : ℕ) :
    IsAllPosCoeff (n * d) (P ^ n) := by
  classical
  induction n with
  | zero =>
    rw [zero_mul, pow_zero]
    refine ⟨by simpa only [map_one] using MvPolynomial.isHomogeneous_C σ (1 : ℝ), fun α hα => ?_⟩
    rw [finsupp_eq_zero_of_sum_eq_zero hα, MvPolynomial.coeff_one]
    simp only [↓reduceIte, zero_lt_one]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact isAllPosCoeff_mul ih hP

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
  have hdegα₀ : ∑ i : σ, α₀ i = d :=
    (finsupp_weight_one_eq_sum α₀).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hα₀))
  have hlin_pos : ∀ i : σ, IsAllPosCoeff 1 (linearSubst A (MvPolynomial.X i)) := by
    intro i
    have hval : linearSubst A (MvPolynomial.X i) =
        ∑ j : σ, MvPolynomial.C (A i j) * MvPolynomial.X j := by
      unfold linearSubst
      rw [MvPolynomial.aeval_X]
    rw [hval]
    refine ⟨MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun j _ => by
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C σ (A i j)).mul (MvPolynomial.isHomogeneous_X ℝ j),
      fun γ hγ => ?_⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ k : σ, γ k ≠ 0)
    rw [finsupp_eq_single_of_sum_eq_one hγ hj₀, MvPolynomial.coeff_sum]
    have hterm : ∀ j : σ, (MvPolynomial.C (A i j) * MvPolynomial.X j).coeff (Finsupp.single j₀ 1) =
        if j = j₀ then A i j else 0 := fun j => by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      by_cases h : j = j₀
      · subst h
        simp only [↓reduceIte, mul_one]
      · have hne_s : ¬ Finsupp.single j (1 : ℕ) = Finsupp.single j₀ (1 : ℕ) := fun heq => by
          have := congrArg (fun f : σ →₀ ℕ => f j) heq
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at this
          omega
        simp only [h, Ne.symm hne_s, ↓reduceIte, mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hA i j₀
  have hprod_pos :
      IsAllPosCoeff d (∏ i : σ, (linearSubst A (MvPolynomial.X i)) ^ α₀ i) := by
    have hgen : ∀ s : Finset σ,
        IsAllPosCoeff (∑ i ∈ s, α₀ i)
          (∏ i ∈ s, (linearSubst A (MvPolynomial.X i)) ^ α₀ i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.prod_empty]
        refine ⟨by simpa only [map_one] using MvPolynomial.isHomogeneous_C σ (1 : ℝ),
          fun γ hγ => ?_⟩
        rw [finsupp_eq_zero_of_sum_eq_zero hγ, MvPolynomial.coeff_one]
        simp only [↓reduceIte, zero_lt_one]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi]
        have hpi := isAllPosCoeff_pow (hlin_pos i) (α₀ i)
        rw [mul_one] at hpi
        exact isAllPosCoeff_mul hpi ih
    simpa only [hdegα₀] using hgen Finset.univ
  have hmon_pos :
      0 < (linearSubst A (MvPolynomial.monomial α₀ (P.coeff α₀))).coeff β := by
    rw [MvPolynomial.monomial_eq, map_mul, linearSubst, MvPolynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one, MvPolynomial.coeff_C_mul,
      map_finsuppProd]
    have hprod_eq : Finsupp.prod α₀ (fun i k =>
          (MvPolynomial.aeval (fun j => ∑ l : σ, MvPolynomial.C (A j l) * MvPolynomial.X l)
            ((MvPolynomial.X i : MvPolynomial σ ℝ) ^ k))) =
        ∏ i : σ, (linearSubst A (MvPolynomial.X i)) ^ α₀ i := by
      rw [Finsupp.prod]
      have hcongr : ∏ i ∈ α₀.support,
            (MvPolynomial.aeval (fun j => ∑ l : σ, MvPolynomial.C (A j l) * MvPolynomial.X l)
              ((MvPolynomial.X i : MvPolynomial σ ℝ) ^ α₀ i)) =
          ∏ i ∈ α₀.support, (linearSubst A (MvPolynomial.X i)) ^ α₀ i :=
        Finset.prod_congr rfl fun i _ => map_pow _ _ _
      rw [hcongr]
      refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    rw [hprod_eq]
    exact mul_pos hα₀_pos (hprod_pos.coeff_pos β hβ)
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_pos' (fun α _ => ?_) ⟨α₀, hα₀, hmon_pos⟩
  have hnn_mon : ∀ γ, 0 ≤ (MvPolynomial.monomial α (P.coeff α)).coeff γ := fun γ => by
    rw [MvPolynomial.coeff_monomial]
    split_ifs
    · exact hnn α
    · exact le_refl 0
  exact isNonnegCoeff_linearSubst (fun i j => (hA i j).le) hnn_mon β

private lemma sum_X_pow_isLorentzian (d : ℕ) :
    IsLorentzian d ((∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) ^ d) := by
  let A : Matrix (Fin 1) σ ℝ := Matrix.of fun _ _ => 1
  have hX0 : IsLorentzian d ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d) := by
    have hdeg : ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d).IsHomogeneous d := by
      simpa only [one_mul] using (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 1)).pow d
    have hnn : ∀ α, 0 ≤ ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d).coeff α := by
      refine isNonnegCoeff_pow (fun α => ?_) d
      rw [MvPolynomial.coeff_X]
      split_ifs <;> norm_num
    refine ⟨hdeg, hnn, ?_, ?_⟩
    · intro α hα β hβ i hi
      have hdegα : ∑ k : Fin 1, α k = d :=
        (finsupp_weight_one_eq_sum α).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hα))
      have hdegβ : ∑ k : Fin 1, β k = d :=
        (finsupp_weight_one_eq_sum β).symm.trans (hdeg (MvPolynomial.mem_support_iff.mp hβ))
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hdegα hdegβ
      omega
    · intro α _
      refine ⟨hessian_isSymm _ 0, fun u v _ => ?_⟩
      have h1 : ∀ x y : Fin 1 → ℝ,
          dotProduct x ((MvPolynomial.hessian 0 (iterPDeriv α ((MvPolynomial.X 0) ^ d))).mulVec y) =
            x 0 * y 0 * MvPolynomial.hessian 0 (iterPDeriv α ((MvPolynomial.X 0) ^ d)) 0 0 :=
        fun x y => by
          simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero,
            Finset.sum_singleton]
          ring
      rw [h1 u u, h1 v v, h1 u v]
      linarith [sq_nonneg (u 0 * v 0 *
        MvPolynomial.hessian 0 (iterPDeriv α ((MvPolynomial.X 0) ^ d)) 0 0)]
  have hsubst := hX0.linearSubst (A := A) (fun _ _ => zero_le_one)
  have heq :
      linearSubst A ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) ^ d) =
      (∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) ^ d := by
    rw [map_pow]
    congr 1
    unfold linearSubst
    rw [MvPolynomial.aeval_X]
    exact Finset.sum_congr rfl fun i _ => by simp only [A, Matrix.of_apply, map_one, one_mul]
  rwa [heq] at hsubst

/-- **Brändén–Huh Theorems 2.25 & 2.30 (Lorentzian ↔ Closure of Strictly Lorentzian)**. -/
theorem isLorentzian_iff_inStrictLorentzianClosure {d : ℕ} {P : MvPolynomial σ ℝ} :
    IsLorentzian d P ↔ InStrictLorentzianClosure d P := by
  classical
  constructor
  · intro hP
    refine ⟨hP.isHomogeneous, ?_⟩
    by_cases hP0 : P = 0
    · -- Zero polynomial: scale a strictly Lorentzian witness `strictPerturb ε₀ (∑ X_i)^d` to `0`.
      subst hP0
      cases d with
      | zero =>
        refine ⟨fun k => MvPolynomial.C (1 / ((k : ℝ) + 1)), fun k => ?_, fun α => ?_⟩
        · refine ⟨MvPolynomial.isHomogeneous_C σ _, fun α hα => ?_⟩
          rw [finsupp_eq_zero_of_sum_eq_zero hα, MvPolynomial.coeff_C]
          simp only [↓reduceIte]
          positivity
        · simp only [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_C]
          split_ifs
          · exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          · exact tendsto_const_nhds
      | succ d =>
        by_cases hσ : IsEmpty σ
        · refine ⟨fun _ => 0, fun _ => ?_, fun _ => tendsto_const_nhds⟩
          have hpos0 : IsAllPosCoeff (d + 1) (0 : MvPolynomial σ ℝ) :=
            ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun α hα => by
              have hsum0 : ∑ i : σ, α i = 0 := Finset.sum_eq_zero fun i _ => (hσ.false i).elim
              omega⟩
          rw [isStrictlyLorentzian_iff_iterPDeriv]
          refine ⟨hpos0, fun γ _ u _ hu _ => ?_⟩
          rw [iterPDeriv_zero_poly, hessian_zero, zero_mulVec, dotProduct_zero] at hu
          exact absurd hu (lt_irrefl 0)
        · rw [not_isEmpty_iff] at hσ
          let Q : MvPolynomial σ ℝ := (∑ i : σ, MvPolynomial.X i) ^ (d + 1)
          have hQlor : IsLorentzian (d + 1) Q := sum_X_pow_isLorentzian (d + 1)
          have hQpos : IsAllPosCoeff (d + 1) Q := by
            have h1 : IsAllPosCoeff 1 (∑ i : σ, MvPolynomial.X i : MvPolynomial σ ℝ) := by
              refine ⟨MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ =>
                MvPolynomial.isHomogeneous_X ℝ i, fun γ hγ => ?_⟩
              obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega :
                ∑ k : σ, γ k ≠ 0)
              rw [finsupp_eq_single_of_sum_eq_one hγ hj₀, MvPolynomial.coeff_sum]
              have hterm : ∀ j : σ, (MvPolynomial.X j : MvPolynomial σ ℝ).coeff
                  (Finsupp.single j₀ 1) = if j = j₀ then 1 else 0 := fun j => by
                rw [MvPolynomial.coeff_X]
                by_cases h : j = j₀
                · subst h
                  simp only [↓reduceIte]
                · have hne_s : ¬ Finsupp.single j (1 : ℕ) = Finsupp.single j₀ (1 : ℕ) :=
                    fun heq => by
                      have := congrArg (fun f : σ →₀ ℕ => f j) heq
                      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at this
                      omega
                  simp only [h, Ne.symm hne_s, ↓reduceIte]
              simp_rw [hterm]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, zero_lt_one]
            simpa only [mul_one] using isAllPosCoeff_pow h1 (d + 1)
          let ε₀ : ℝ := 1 / ((d + 2 : ℝ))
          have hε₀ : 0 < ε₀ := by positivity
          have hε₀d : ((d + 1 : ℕ) : ℝ) * ε₀ < 1 := by
            dsimp only [ε₀]
            rw [mul_one_div, div_lt_one (by positivity)]
            cast_linarith
          let R := strictPerturb ε₀ Q
          obtain ⟨hRpos, hRhess⟩ :=
            isStrictlyLorentzian_iff_iterPDeriv.mp
              (strictPerturb_isStrictlyLorentzian hQlor hQpos hε₀ hε₀d)
          refine ⟨fun k => MvPolynomial.C (1 / ((k : ℝ) + 1)) * R, fun k => ?_, fun α => ?_⟩
          · have hck : 0 < 1 / ((k : ℝ) + 1) := by positivity
            rw [isStrictlyLorentzian_iff_iterPDeriv]
            refine ⟨⟨by simpa only [zero_add] using
              (MvPolynomial.isHomogeneous_C σ _).mul hRpos.isHomogeneous, fun α hα => by
                rw [MvPolynomial.coeff_C_mul]
                exact mul_pos hck (hRpos.coeff_pos α hα)⟩,
              fun γ hγ u v hu huv => ?_⟩
            have hiter_C : iterPDeriv γ (MvPolynomial.C (1 / ((k : ℝ) + 1)) * R) =
                MvPolynomial.C (1 / ((k : ℝ) + 1)) * iterPDeriv γ R := by
              ext β
              rw [coeff_iterPDeriv, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
                coeff_iterPDeriv, mul_assoc]
            have hH_C :
                MvPolynomial.hessian 0 (iterPDeriv γ (MvPolynomial.C (1 / ((k : ℝ) + 1)) * R)) =
                (1 / ((k : ℝ) + 1)) • MvPolynomial.hessian 0 (iterPDeriv γ R) := by
              rw [hiter_C]
              ext i j
              simp [MvPolynomial.hessian]
            rw [hH_C] at hu ⊢
            simp only [smul_mulVec, dotProduct_smul, smul_eq_mul] at hu ⊢
            have hu' : 0 < dotProduct u ((MvPolynomial.hessian 0 (iterPDeriv γ R)).mulVec u) :=
              pos_of_mul_pos_right hu hck.le
            have hstrict := hRhess γ hγ u v hu' huv
            have hck2 : 0 < (1 / ((k : ℝ) + 1)) ^ 2 := sq_pos_of_pos hck
            nlinarith
          · simp only [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_C_mul]
            simpa only [zero_mul] using
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (R.coeff α)
    · -- Nonzero polynomial: apply `strictPerturb ε_k` to `linearSubst (1 + ε_k J) P`.
      let εseq : ℕ → ℝ := fun k => 1 / (((d + 2 : ℝ)) * ((k : ℝ) + 1))
      have hε_pos : ∀ k, 0 < εseq k := fun k => by
        dsimp only [εseq]
        positivity
      have hε_d : ∀ k, (d : ℝ) * εseq k < 1 := fun k => by
        dsimp only [εseq]
        rw [mul_one_div, div_lt_one (by positivity)]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      have hε_lim : Filter.Tendsto εseq Filter.atTop (nhds 0) := by
        have h1 : εseq = fun k : ℕ => (1 / (d + 2 : ℝ)) * (1 / ((k : ℝ) + 1)) := by
          funext k
          dsimp only [εseq]
          field_simp
        rw [h1]
        simpa only [mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / (d + 2 : ℝ))
      let Aseq : ℕ → Matrix σ σ ℝ := fun k =>
        Matrix.of fun i j => (if i = j then 1 else 0) + εseq k
      have hA_pos : ∀ k i j, 0 < Aseq k i j := fun k i j => by
        simp only [Aseq, Matrix.of_apply]
        split_ifs <;> linarith [hε_pos k]
      have hA_lim : ∀ i j, Filter.Tendsto (fun k => Aseq k i j) Filter.atTop
          (nhds ((1 : Matrix σ σ ℝ) i j)) := fun i j => by
        simp only [Aseq, Matrix.of_apply, Matrix.one_apply]
        simpa only [add_zero] using hε_lim.const_add (if i = j then (1 : ℝ) else 0)
      let Qseq : ℕ → MvPolynomial σ ℝ := fun k => linearSubst (Aseq k) P
      refine ⟨fun k => strictPerturb (εseq k) (Qseq k), fun k => ?_, fun α => ?_⟩
      · exact strictPerturb_isStrictlyLorentzian
          (hP.linearSubst (fun i j => (hA_pos k i j).le))
          (linearSubst_pos_isAllPosCoeff hP.isHomogeneous hP.coeff_nonneg hP0 (hA_pos k))
          (hε_pos k) (hε_d k)
      · simp_rw [coeff_strictPerturb]
        have hQlim : Filter.Tendsto (fun k => (Qseq k).coeff α) Filter.atTop
            (nhds (P.coeff α)) := by
          have h1 := tendsto_coeff_linearSubst hA_lim P α
          rwa [linearSubst_one] at h1
        have hwlim : Filter.Tendsto (fun k => ∏ i : σ, wFac (εseq k) (α i))
            Filter.atTop (nhds 1) := by
          have hgen : ∀ s : Finset σ,
              Filter.Tendsto (fun k => ∏ i ∈ s, wFac (εseq k) (α i)) Filter.atTop (nhds 1) := by
            intro s
            induction s using Finset.induction_on with
            | empty =>
              simp only [Finset.prod_empty]
              exact tendsto_const_nhds
            | insert i s hi ih =>
              have hfun : (fun k => ∏ j ∈ insert i s, wFac (εseq k) (α j)) =
                  fun k => wFac (εseq k) (α i) * ∏ j ∈ s, wFac (εseq k) (α j) := by
                funext k
                exact Finset.prod_insert hi
              rw [hfun]
              simpa only [mul_one] using (tendsto_wFac hε_lim (α i)).mul ih
          exact hgen Finset.univ
        simpa only [one_mul] using hwlim.mul hQlim
  · rintro ⟨hdeg, seq, hseq, hlim⟩
    exact isLorentzian_of_tendsto hdeg (fun k => (hseq k).isLorentzian) hlim

end StrictClosure

end Cslib.Lorentzian
