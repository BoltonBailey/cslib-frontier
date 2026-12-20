/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.Lorentzian.Equivalence
public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Rename
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivConst
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lorentzian-Preserving Linear and Algebraic Operators

Proves that `IsLorentzian` is closed under nonnegative directional derivatives (`dirDeriv`),
nonnegative linear variable substitutions (`Cslib.ForMathlib.MvPolynomial.linearSubst`),
variable renamings
(`MvPolynomial.rename`), and polynomial products (`*`) (Brändén–Huh 2020, Theorem 2.10 and
Corollary 2.32).

## Main results

* `Cslib.Lorentzian.IsLorentzian.dirDeriv`: nonnegative directional derivatives preserve
  `IsLorentzian`.
* `Cslib.Lorentzian.IsLorentzian.linearSubst`: nonnegative linear substitutions preserve
  `IsLorentzian` (Brändén–Huh 2020, Theorem 2.10).
* `Cslib.Lorentzian.IsLorentzian.rename`: variable identification / diagonalization preserves
  `IsLorentzian`.
* `Cslib.Lorentzian.IsLorentzian.mul`: products preserve `IsLorentzian`
  (Brändén–Huh 2020, Corollary 2.32).

## Implementation notes

Strict positivity cases (`w ∈ posOrthant σ` for `dirDeriv`, entrywise positive `A` for
`linearSubst`) are proved directly via M-convexity, Euler's identity, and strong log-concavity,
and then extended to all nonnegative weights/matrices by coefficientwise limit closure
(`isLorentzian_of_tendsto`). Product closure lifts `P` and `Q` to disjoint variable blocks
`σ ⊕ σ`, applies strong log-concavity, and diagonalizes via `IsLorentzian.rename`.
-/

public section

namespace Cslib.Lorentzian

open Finset Matrix MvPolynomial
open Cslib.ForMathlib.MvPolynomial (linearSubst pderiv_linearSubst)
open scoped BigOperators

/-! ### Directional Derivatives -/

section DirDeriv

variable {σ : Type*} [Fintype σ]

private lemma dirDeriv_isHomogeneous {d : ℕ}
    {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous (d + 1)) (w : σ → ℝ) :
    (dirDeriv w P).IsHomogeneous d := by
  unfold dirDeriv
  refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun i _ => ?_
  have hC : (MvPolynomial.C (w i) : MvPolynomial σ ℝ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C σ (w i)
  simpa only [zero_add] using hC.mul (isHomogeneous_pderiv hP i)

private lemma dirDeriv_isNonnegCoeff
    {P : MvPolynomial σ ℝ} (hP : ∀ α, 0 ≤ P.coeff α) {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ α, 0 ≤ (dirDeriv w P).coeff α := by
  intro α
  unfold dirDeriv
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun i _ => by
    rw [MvPolynomial.coeff_C_mul]
    exact mul_nonneg (hw i) (isNonnegCoeff_pderiv hP i α)

private lemma dirDeriv_pderiv (w : σ → ℝ) (i : σ) (P : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv i (dirDeriv w P) = dirDeriv w (MvPolynomial.pderiv i P) := by
  unfold dirDeriv
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_comm]

private lemma iterPDeriv_dirDeriv (α : σ →₀ ℕ) (w : σ → ℝ) (P : MvPolynomial σ ℝ) :
    iterPDeriv α (dirDeriv w P) = dirDeriv w (iterPDeriv α P) := by
  refine finsupp_induction_single_one
    (p := fun α => iterPDeriv α (dirDeriv w P) = dirDeriv w (iterPDeriv α P)) ?_ ?_ α
  · rw [iterPDeriv_zero, iterPDeriv_zero]
  · intro γ i ih
    rw [iterPDeriv_add_single, iterPDeriv_add_single, ih, dirDeriv_pderiv]

private lemma dirDeriv_isLorentzian_of_posOrthant
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian (d + 1) P)
    {w : σ → ℝ} (hw : w ∈ posOrthant σ) :
    IsLorentzian d (dirDeriv w P) := by
  classical
  refine ⟨dirDeriv_isHomogeneous hP.isHomogeneous w,
    dirDeriv_isNonnegCoeff hP.coeff_nonneg (fun i => (hw i).le), ?_, ?_⟩
  · -- Part 1: M-convexity of the downward shadow `{γ | ∃ k, γ + e_k ∈ P.support}`.
    have hmem : ∀ γ : σ →₀ ℕ,
        γ ∈ (dirDeriv w P).support ↔ ∃ k : σ, γ + Finsupp.single k (1 : ℕ) ∈ P.support := by
      intro γ
      rw [MvPolynomial.mem_support_iff, dirDeriv, MvPolynomial.coeff_sum, ← not_iff_not, not_not,
        not_exists, Finset.sum_eq_zero_iff_of_nonneg fun k _ => by
          rw [MvPolynomial.coeff_C_mul]
          exact mul_nonneg (hw k).le (isNonnegCoeff_pderiv hP.coeff_nonneg k γ)]
      refine ⟨fun h k => MvPolynomial.notMem_support_iff.mpr ?_, fun h k _ => ?_⟩
      · have htk := h k (Finset.mem_univ k)
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv] at htk
        exact (mul_eq_zero.mp ((mul_eq_zero.mp htk).resolve_left (hw k).ne')).resolve_right
          (by positivity)
      · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv,
          MvPolynomial.notMem_support_iff.mp (h k), zero_mul, mul_zero]
    intro α hα β hβ i hi
    obtain ⟨k₁, hα'⟩ := (hmem α).mp hα
    obtain ⟨k₂, hβ'⟩ := (hmem β).mp hβ
    set α' := α + Finsupp.single k₁ (1 : ℕ)
    set β' := β + Finsupp.single k₂ (1 : ℕ)
    -- Unified finish when `γ := α - e_i + e_{k₁} + e_{k₂} ∈ P.support` with `k₁ ≠ k₂`
    -- and `γ k₂ = β' k₂` and `β' i ≤ γ i`.
    have hfinish : ∀ (γ : σ →₀ ℕ), γ ∈ P.support →
        γ = α - Finsupp.single i (1 : ℕ) + Finsupp.single k₁ (1 : ℕ) + Finsupp.single k₂ (1 : ℕ) →
        k₁ ≠ k₂ → γ k₂ = β' k₂ → β' i ≤ γ i →
        ∃ j, α j < β j ∧
          α - Finsupp.single i 1 + Finsupp.single j 1 ∈ (dirDeriv w P).support := by
      intro γ hγ hγ_eq hk₁k₂ hγk₂ hγi
      by_cases hk₁_lt : α k₁ < β k₁
      · exact ⟨k₁, hk₁_lt, (hmem _).mpr ⟨k₂, hγ_eq ▸ hγ⟩⟩
      · have hk₁_gt : β' k₁ < γ k₁ := by
          rw [hγ_eq]
          simp only [β', add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
            Finsupp.single_eq_of_ne hk₁k₂]
          split_ifs <;> subst_vars <;> omega
        obtain ⟨j₂, hj₂', hstep2⟩ := hP.mConvexSupport γ hγ β' hβ' k₁ hk₁_gt
        have hj₂_lt : α j₂ < β j₂ := by
          by_cases hj₂k₂ : j₂ = k₂
          · subst hj₂k₂
            omega
          · by_cases hj₂i : j₂ = i
            · subst hj₂i
              omega
            · rw [hγ_eq] at hj₂'
              simp only [β', add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
                Finsupp.single_eq_of_ne hj₂k₂, Finsupp.single_eq_of_ne hj₂i] at hj₂'
              split_ifs at hj₂' <;> subst_vars <;> omega
        refine ⟨j₂, hj₂_lt, (hmem _).mpr ⟨k₂, ?_⟩⟩
        rwa [hγ_eq, add_right_comm _ (Finsupp.single k₁ 1), add_tsub_cancel_right,
          add_right_comm] at hstep2
    by_cases hi' : β' i < α' i
    · obtain ⟨j, hj', hstep⟩ := hP.mConvexSupport α' hα' β' hβ' i hi'
      by_cases hj : α j < β j
      · exact ⟨j, hj, (hmem _).mpr ⟨k₁,
          finsupp_add_single_sub_add_single (α := α) (i := i) (j := j) (k := k₁) (by omega) ▸
            hstep⟩⟩
      · have hjk₂ : j = k₂ := by
          simp only [α', β', add_apply, Finsupp.single_apply] at hj'
          split_ifs at hj' <;> subst_vars <;> first | rfl | omega
        subst hjk₂
        refine hfinish _ hstep
          ((finsupp_add_single_sub_add_single (α := α) (k := k₁) (by omega)).trans
            (add_right_comm _ _ _)) (by
          rintro rfl
          simp only [α', β', add_apply, Finsupp.single_eq_same] at hj'
          omega) (by
          simp only [α', β', add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hj' ⊢
          split_ifs at hj' ⊢ <;> subst_vars <;> omega) (by
          simp only [α', β', add_apply, Finsupp.tsub_apply, Finsupp.single_apply] at hi' hj' ⊢
          split_ifs at hi' hj' ⊢ <;> subst_vars <;> omega)
    · have hik₂ : i = k₂ := by
        simp only [α', β', add_apply, Finsupp.single_apply] at hi'
        split_ifs at hi' <;> subst_vars <;> first | rfl | omega
      subst hik₂
      have hα'k₂ : α' i = β' i := by
        simp only [α', β', add_apply, Finsupp.single_apply] at hi' ⊢
        split_ifs at hi' ⊢ <;> subst_vars <;> omega
      refine hfinish α' hα'
        (by rw [add_right_comm, tsub_add_cancel_of_le (finsupp_single_le_of_pos (by omega))]) (by
        rintro rfl
        simp only [α', β', add_apply, Finsupp.single_eq_same] at hi'
        omega) hα'k₂ hα'k₂.ge
  · -- Part 2: Degree-2 Hessian equals `hessian w (iterPDeriv α P)` by Euler's identity.
    intro α hα
    rw [iterPDeriv_dirDeriv]
    have hQ : IsLorentzian 3 (iterPDeriv α P) := by
      simpa only [show d + 1 - ∑ i : σ, α i = 3 by omega] using hP.iterPDeriv α (by omega)
    have hH_eq : MvPolynomial.hessian 0 (dirDeriv w (iterPDeriv α P)) =
        MvPolynomial.hessian w (iterPDeriv α P) := Matrix.ext fun i j => by
      have hdeg1 := isHomogeneous_pderiv (isHomogeneous_pderiv hQ.isHomogeneous j) i
      simp only [MvPolynomial.hessian, dirDeriv_pderiv]
      rw [dirDeriv, map_sum, ← one_mul (MvPolynomial.eval w _), ← Nat.cast_one (R := ℝ),
        ← euler_identity hdeg1 w]
      exact Finset.sum_congr rfl fun k _ => by
        rw [map_mul, MvPolynomial.eval_C,
          eval_eq_eval_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hdeg1 k) w]
    rw [hH_eq]
    exact hQ.concaveOn_log_and_hessian.2 w hw

/-- Nonnegative directional derivatives `∂_w` (`w ≥ 0`) preserve `IsLorentzian`. -/
theorem IsLorentzian.dirDeriv
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian (d + 1) P)
    {w : σ → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsLorentzian d (Lorentzian.dirDeriv w P) := by
  let wseq : ℕ → σ → ℝ := fun k i => w i + 1 / ((k : ℝ) + 1)
  have hwseq : ∀ k, wseq k ∈ posOrthant σ := fun k i => by
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith [hw i]
  refine isLorentzian_of_tendsto (dirDeriv_isHomogeneous hP.isHomogeneous w)
    (fun k => dirDeriv_isLorentzian_of_posOrthant hP (hwseq k)) fun α => ?_
  have hcoeff : ∀ v : σ → ℝ, (Lorentzian.dirDeriv v P).coeff α =
      ∑ i : σ, v i * (MvPolynomial.pderiv i P).coeff α := fun v => by
    unfold Lorentzian.dirDeriv
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun i _ => MvPolynomial.coeff_C_mul _ _ _
  simp_rw [hcoeff]
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hwlim : Filter.Tendsto (fun k : ℕ => w i + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds (w i)) := by
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (w i)
  exact hwlim.mul_const _

end DirDeriv

/-! ### Linear Substitutions -/

section LinearSubst

variable {σ τ : Type*}

private lemma eval_linearSubst [Fintype τ] (A : Matrix σ τ ℝ)
    (P : MvPolynomial σ ℝ) (x : τ → ℝ) :
    MvPolynomial.eval x (linearSubst A P) =
      MvPolynomial.eval (A.mulVec x) P := by
  rw [← MvPolynomial.coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval]
  change ((MvPolynomial.aeval x).comp (linearSubst A)) P = MvPolynomial.aeval (A.mulVec x) P
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i => ?_) P
  simp only [AlgHom.comp_apply, linearSubst, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, mulVec, dotProduct]

private lemma linearSubst_monomial [Fintype τ] (A : Matrix σ τ ℝ) (α : σ →₀ ℕ) (c : ℝ) :
    linearSubst A (MvPolynomial.monomial α c) =
      MvPolynomial.C c *
        ∏ i ∈ α.support, (∑ l : τ, MvPolynomial.C (A i l) * MvPolynomial.X l) ^ α i := by
  rw [linearSubst, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
    ← MvPolynomial.C_eq_smul_one, Finsupp.prod]

/-- Linear variable substitutions preserve homogeneity of degree `d`. -/
lemma isHomogeneous_linearSubst [Fintype τ] (A : Matrix σ τ ℝ)
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) :
    (linearSubst A P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum P.support _ _ fun α hα => ?_
  rw [linearSubst_monomial]
  have hprod := MvPolynomial.IsHomogeneous.prod α.support _ (fun i => α i) fun i _ => by
    have hlin : (∑ l : τ, MvPolynomial.C (A i l) * MvPolynomial.X l :
        MvPolynomial τ ℝ).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun l _ => by
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C τ (A i l)).mul (MvPolynomial.isHomogeneous_X ℝ l)
    simpa only [one_mul] using hlin.pow (α i)
  have hdeg : ∑ i ∈ α.support, α i = d := by
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using
      hP (MvPolynomial.mem_support_iff.mp hα)
  simpa only [zero_add, hdeg] using (MvPolynomial.isHomogeneous_C τ (P.coeff α)).mul hprod

private lemma isNonnegCoeff_mul {P Q : MvPolynomial σ ℝ}
    (hP : ∀ α, 0 ≤ P.coeff α) (hQ : ∀ α, 0 ≤ Q.coeff α) : ∀ α, 0 ≤ (P * Q).coeff α := fun α => by
  classical
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hP p.1) (hQ p.2)

/-- Natural-number powers of a polynomial with nonnegative coefficients have nonnegative
coefficients. -/
lemma isNonnegCoeff_pow {P : MvPolynomial σ ℝ}
    (hP : ∀ α, 0 ≤ P.coeff α) (n : ℕ) : ∀ α, 0 ≤ (P ^ n).coeff α := by
  classical
  induction n with
  | zero =>
    intro α
    rw [pow_zero, MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [pow_succ]
    exact isNonnegCoeff_mul ih hP

private lemma isNonnegCoeff_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, ∀ α, 0 ≤ (f i).coeff α) : ∀ α, 0 ≤ (∑ i ∈ s, f i).coeff α := fun α => by
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun i hi => hf i hi α

/-- Nonnegative linear substitutions preserve coefficient nonnegativity. -/
lemma isNonnegCoeff_linearSubst [Fintype τ]
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {P : MvPolynomial σ ℝ} (hP : ∀ α, 0 ≤ P.coeff α) :
    ∀ α, 0 ≤ (linearSubst A P).coeff α := by
  classical
  rw [P.as_sum, map_sum]
  refine isNonnegCoeff_sum P.support fun α _ => ?_
  rw [linearSubst_monomial]
  refine isNonnegCoeff_mul (fun β => by
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hP α
    · exact le_refl 0) ?_
  refine Finset.prod_induction _ (fun Q : MvPolynomial τ ℝ => ∀ β, 0 ≤ Q.coeff β)
    (fun _ _ => isNonnegCoeff_mul) (fun β => by
      rw [MvPolynomial.coeff_one]
      split_ifs <;> norm_num) fun i _ => ?_
  refine isNonnegCoeff_pow (isNonnegCoeff_sum Finset.univ fun l _ β => ?_) (α i)
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
  split_ifs
  · linarith [hA i l]
  · simp only [mul_zero, le_refl]

private lemma linearSubst_isLorentzian_of_pos [Fintype σ] [Fintype τ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P)
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 < A i j) :
    IsLorentzian d (linearSubst A P) := by
  classical
  by_cases hτ : IsEmpty τ
  · cases d with
    | zero =>
      refine ⟨isHomogeneous_linearSubst A hP.isHomogeneous,
        isNonnegCoeff_linearSubst (fun i j => (hA i j).le) hP.coeff_nonneg,
        fun _ _ _ _ i _ => (hτ.false i).elim, fun _ h => by omega⟩
    | succ d =>
      have h0 : linearSubst A P = 0 := by
        ext α
        have hsum0 : ∑ j : τ, α j = 0 := Finset.sum_eq_zero fun j _ => (hτ.false j).elim
        rw [isHomogeneous_coeff_eq_zero (isHomogeneous_linearSubst A hP.isHomogeneous) (by omega)]
        simp only [AddMonoidAlgebra.coeff_zero, zero_apply]
      rw [h0]
      exact IsLorentzian.zero (d + 1)
  · rw [not_isEmpty_iff] at hτ
    rw [isLorentzian_iff_isStronglyLogConcave]
    refine ⟨isHomogeneous_linearSubst A hP.isHomogeneous,
      isNonnegCoeff_linearSubst (fun i j => (hA i j).le) hP.coeff_nonneg, fun β => ?_⟩
    by_cases hle : (∑ j : τ, β j) ≤ d
    · -- Commute `iterPDeriv β` past `linearSubst A` via directional derivatives.
      have hstep : ∀ γ : τ →₀ ℕ, (∑ j : τ, γ j) ≤ d →
          ∃ Q : MvPolynomial σ ℝ, IsLorentzian (d - ∑ j : τ, γ j) Q ∧
            iterPDeriv γ (linearSubst A P) = linearSubst A Q := by
        refine finsupp_induction_single_one ?_ ?_
        · exact fun _ => ⟨P, by
            simpa only [FunLike.coe_zero, Pi.zero_apply, Finset.sum_const_zero, Nat.sub_zero]
              using hP, iterPDeriv_zero _⟩
        · intro γ j ih hle'
          obtain ⟨Q, hQlor, hQeq⟩ := ih (by grind)
          have hQ1 : IsLorentzian ((d - ∑ l : τ, (γ + Finsupp.single j (1 : ℕ)) l) + 1) Q := by
            simpa only [show (d - ∑ l : τ, (γ + Finsupp.single j (1 : ℕ)) l) + 1 =
              d - ∑ l : τ, γ l by grind] using hQlor
          refine ⟨dirDeriv (fun i => A i j) Q, hQ1.dirDeriv (fun i => (hA i j).le), ?_⟩
          rw [iterPDeriv_add_single, hQeq, pderiv_linearSubst, dirDeriv, map_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [map_mul, linearSubst, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
              smul_mul_assoc, one_mul]
      obtain ⟨Q, hQlor, hQeq⟩ := hstep β hle
      rw [hQeq]
      rcases hQlor.concaveOn_log_and_hessian.1 with hQ0 | hconcQ
      · exact Or.inl (by rw [hQ0, map_zero])
      · right
        have hAmem : ∀ {z : τ → ℝ}, z ∈ posOrthant τ → A.mulVec z ∈ posOrthant σ := fun hz i =>
          Finset.sum_pos (fun j _ => mul_pos (hA i j) (hz j)) Finset.univ_nonempty
        refine ⟨convex_posOrthant τ, fun x hx y hy a b ha hb hab => ?_⟩
        simp_rw [eval_linearSubst, mulVec_add, mulVec_smul]
        exact hconcQ.2 (hAmem hx) (hAmem hy) ha hb hab
    · exact Or.inl
        (iterPDeriv_eq_zero_of_lt (isHomogeneous_linearSubst A hP.isHomogeneous) (by omega))

/-- Entrywise convergence of matrices implies coefficientwise convergence of `linearSubst`. -/
lemma tendsto_coeff_linearSubst [Fintype τ]
    {Aseq : ℕ → Matrix σ τ ℝ} {A : Matrix σ τ ℝ}
    (hlim : ∀ i j, Filter.Tendsto (fun k => Aseq k i j) Filter.atTop (nhds (A i j)))
    (P : MvPolynomial σ ℝ) :
    ∀ α : τ →₀ ℕ, Filter.Tendsto (fun k => (linearSubst (Aseq k) P).coeff α)
      Filter.atTop (nhds ((linearSubst A P).coeff α)) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C r =>
    intro α
    simp only [linearSubst, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact tendsto_const_nhds
  | add P Q ihP ihQ =>
    intro α
    simp only [map_add, AddMonoidAlgebra.coeff_add]
    exact (ihP α).add (ihQ α)
  | mul_X P i ihP =>
    intro α
    have hXi : ∀ B : Matrix σ τ ℝ,
        linearSubst B (P * MvPolynomial.X i) =
          linearSubst B P * ∑ j : τ, MvPolynomial.C (B i j) * MvPolynomial.X j := by
      intro B
      rw [map_mul]
      unfold linearSubst
      rw [MvPolynomial.aeval_X]
    simp_rw [hXi, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine tendsto_finsetSum Finset.univ fun j _ => ?_
    have hterm : ∀ B : Matrix σ τ ℝ,
        (linearSubst B P * (MvPolynomial.C (B i j) * MvPolynomial.X j)).coeff α =
          B i j * (if j ∈ α.support then
            (linearSubst B P).coeff (α - Finsupp.single j 1) else 0) := by
      intro B
      rw [← mul_assoc, mul_comm (linearSubst B P), mul_assoc,
        MvPolynomial.coeff_C_mul, mul_comm (linearSubst B P),
        MvPolynomial.coeff_X_mul']
    simp_rw [hterm]
    by_cases hmem : j ∈ α.support
    · simp only [hmem, ↓reduceIte]
      exact (hlim i j).mul (ihP _)
    · simp only [hmem, ↓reduceIte, mul_zero]
      exact tendsto_const_nhds

/-- Nonnegative linear substitutions `Cslib.ForMathlib.MvPolynomial.linearSubst A` (`A ≥ 0`)
preserve
`IsLorentzian` (Brändén–Huh 2020, Theorem 2.10). -/
theorem IsLorentzian.linearSubst [Fintype σ] [Fintype τ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P)
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    IsLorentzian d (linearSubst A P) := by
  let Aseq : ℕ → Matrix σ τ ℝ := fun k => Matrix.of fun i j => A i j + 1 / ((k : ℝ) + 1)
  have hAseq_pos : ∀ k i j, 0 < Aseq k i j := fun k i j => by
    simp only [Aseq, Matrix.of_apply]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith [hA i j]
  have hAlim : ∀ i j, Filter.Tendsto (fun k => Aseq k i j) Filter.atTop (nhds (A i j)) := by
    intro i j
    simp only [Aseq, Matrix.of_apply]
    simpa only [add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (A i j)
  exact isLorentzian_of_tendsto (isHomogeneous_linearSubst A hP.isHomogeneous)
    (fun k => linearSubst_isLorentzian_of_pos hP (hAseq_pos k))
    (tendsto_coeff_linearSubst hAlim P)

end LinearSubst

/-! ### Variable Renaming and Product Closure -/

section RenameMul

variable {σ τ : Type*}

/-- Diagonalization / variable identification `MvPolynomial.rename f` preserves `IsLorentzian`. -/
theorem IsLorentzian.rename [Fintype σ] [Fintype τ]
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : IsLorentzian d P) (f : σ → τ) :
    IsLorentzian d (MvPolynomial.rename f P) := by
  classical
  let A : Matrix σ τ ℝ := Matrix.of fun i j => if f i = j then 1 else 0
  have hA : ∀ i j, 0 ≤ A i j := fun i j => by
    simp only [A, Matrix.of_apply]
    split_ifs <;> norm_num
  have heq : MvPolynomial.rename f = Cslib.ForMathlib.MvPolynomial.linearSubst A :=
    MvPolynomial.algHom_ext fun i => by
      simp only [MvPolynomial.rename_X, Cslib.ForMathlib.MvPolynomial.linearSubst,
        MvPolynomial.aeval_X, A, Matrix.of_apply]
      rw [Finset.sum_eq_single (f i)]
      · simp only [↓reduceIte, map_one, one_mul]
      · exact fun j _ hne => by simp only [hne.symm, ↓reduceIte, map_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ (f i)) h
  rw [show MvPolynomial.rename f P = Cslib.ForMathlib.MvPolynomial.linearSubst A P from
    AlgHom.congr_fun heq P]
  exact hP.linearSubst hA

/-- Products preserve `IsLorentzian` (Brändén–Huh 2020, Corollary 2.32). -/
theorem IsLorentzian.mul [Fintype σ]
    {d e : ℕ} {P Q : MvPolynomial σ ℝ} (hP : IsLorentzian d P) (hQ : IsLorentzian e Q) :
    IsLorentzian (d + e) (P * Q) := by
  classical
  let Pl : MvPolynomial (σ ⊕ σ) ℝ := MvPolynomial.rename Sum.inl P
  let Qr : MvPolynomial (σ ⊕ σ) ℝ := MvPolynomial.rename Sum.inr Q
  let cL (β : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := β.comapDomain Sum.inl Sum.inl_injective.injOn
  let cR (β : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := β.comapDomain Sum.inr Sum.inr_injective.injOn
  -- Prove strong log-concavity of the disjoint-variable product `Pl * Qr`.
  have hprod_lor : IsLorentzian (d + e) (Pl * Qr) := by
    rw [isLorentzian_iff_isStronglyLogConcave]
    have hPl_lor : IsLorentzian d Pl := hP.rename Sum.inl
    have hQr_lor : IsLorentzian e Qr := hQ.rename Sum.inr
    refine ⟨hPl_lor.isHomogeneous.mul hQr_lor.isHomogeneous,
      isNonnegCoeff_mul hPl_lor.coeff_nonneg hQr_lor.coeff_nonneg, fun α => ?_⟩
    have hiter_prod : Lorentzian.iterPDeriv α (Pl * Qr) =
        MvPolynomial.rename Sum.inl (Lorentzian.iterPDeriv (cL α) P) *
          MvPolynomial.rename Sum.inr (Lorentzian.iterPDeriv (cR α) Q) := by
      refine finsupp_induction_single_one
        (p := fun β => Lorentzian.iterPDeriv β (Pl * Qr) =
          MvPolynomial.rename Sum.inl (Lorentzian.iterPDeriv (cL β) P) *
          MvPolynomial.rename Sum.inr (Lorentzian.iterPDeriv (cR β) Q)) ?_ ?_ α
      · simp only [Pl, Qr, cL, cR, Finsupp.comapDomain_zero, iterPDeriv_zero]
      · intro β s ih
        rw [iterPDeriv_add_single, ih]
        cases s with
        | inl i =>
          have hcL : cL (β + Finsupp.single (Sum.inl i) 1) = cL β + Finsupp.single i 1 := by
            ext j
            simp only [cL, Finsupp.comapDomain_apply, add_apply, Finsupp.single_apply,
              Sum.inl.injEq]
          have hcR : cR (β + Finsupp.single (Sum.inl i) 1) = cR β := by
            ext j
            simp only [cR, Finsupp.comapDomain_apply, add_apply, Finsupp.single_apply,
              reduceCtorEq, ↓reduceIte, add_zero]
          rw [hcL, hcR, iterPDeriv_add_single, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_rename_of_ne (fun _ => Sum.inr_ne_inl),
            MvPolynomial.pderiv_rename Sum.inl_injective, mul_zero, add_zero]
        | inr i =>
          have hcL : cL (β + Finsupp.single (Sum.inr i) 1) = cL β := by
            ext j
            simp only [cL, Finsupp.comapDomain_apply, add_apply, Finsupp.single_apply,
              reduceCtorEq, ↓reduceIte, add_zero]
          have hcR : cR (β + Finsupp.single (Sum.inr i) 1) = cR β + Finsupp.single i 1 := by
            ext j
            simp only [cR, Finsupp.comapDomain_apply, add_apply, Finsupp.single_apply,
              Sum.inr.injEq]
          rw [hcL, hcR, iterPDeriv_add_single, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_rename_of_ne (fun _ => Sum.inl_ne_inr),
            MvPolynomial.pderiv_rename Sum.inr_injective, zero_mul, zero_add]
    rw [hiter_prod]
    by_cases h0L : Lorentzian.iterPDeriv (cL α) P = 0
    · exact Or.inl (by rw [h0L, map_zero, zero_mul])
    · by_cases h0R : Lorentzian.iterPDeriv (cR α) Q = 0
      · exact Or.inl (by rw [h0R, map_zero, mul_zero])
      · right
        have hconcL := ((isLorentzian_iff_isStronglyLogConcave.mp hP).concaveOn_log_iterPDeriv
          (cL α)).resolve_left h0L
        have hconcR := ((isLorentzian_iff_isStronglyLogConcave.mp hQ).concaveOn_log_iterPDeriv
          (cR α)).resolve_left h0R
        have hlog_eq : ∀ z ∈ posOrthant (σ ⊕ σ),
            Real.log (MvPolynomial.eval z
              (MvPolynomial.rename Sum.inl (Lorentzian.iterPDeriv (cL α) P) *
                MvPolynomial.rename Sum.inr (Lorentzian.iterPDeriv (cR α) Q))) =
            Real.log (MvPolynomial.eval (z ∘ Sum.inl) (Lorentzian.iterPDeriv (cL α) P)) +
            Real.log (MvPolynomial.eval (z ∘ Sum.inr) (Lorentzian.iterPDeriv (cR α) Q)) :=
          fun z hz => by
            rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
            exact Real.log_mul
              (eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hP.coeff_nonneg (cL α)) h0L
                fun i => hz (Sum.inl i)).ne'
              (eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hQ.coeff_nonneg (cR α)) h0R
                fun i => hz (Sum.inr i)).ne'
        refine ⟨convex_posOrthant (σ ⊕ σ), fun x hx y hy a b ha hb hab => ?_⟩
        dsimp only
        rw [hlog_eq x hx, hlog_eq y hy,
          hlog_eq (a • x + b • y) (convex_posOrthant _ hx hy ha hb hab)]
        convert add_le_add
          (hconcL.2 (x := x ∘ Sum.inl) (y := y ∘ Sum.inl)
            (fun i => hx (Sum.inl i)) (fun i => hy (Sum.inl i)) ha hb hab)
          (hconcR.2 (x := x ∘ Sum.inr) (y := y ∘ Sum.inr)
            (fun i => hx (Sum.inr i)) (fun i => hy (Sum.inr i)) ha hb hab) using 1
        · simp only [smul_eq_mul]
          ring
        · rfl
  -- Diagonalize `σ ⊕ σ → σ` via `IsLorentzian.rename`.
  simpa only [Pl, Qr, map_mul, MvPolynomial.rename_rename,
    show Sum.elim (id : σ → σ) id ∘ Sum.inl = id from rfl,
    show Sum.elim (id : σ → σ) id ∘ Sum.inr = id from rfl,
    MvPolynomial.rename_id, AlgHom.id_apply] using hprod_lor.rename (Sum.elim id id)

end RenameMul

end Cslib.Lorentzian
