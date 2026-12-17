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
  · -- Part 1: M-convexity of `(dirDeriv w P).support` (union of coordinate shifts of `P.support`).
    have hmem : ∀ γ : σ →₀ ℕ,
        γ ∈ (dirDeriv w P).support ↔ ∃ k : σ, γ + Finsupp.single k (1 : ℕ) ∈ P.support := by
      intro γ
      rw [MvPolynomial.mem_support_iff]
      unfold dirDeriv
      rw [MvPolynomial.coeff_sum]
      have hterm_nn : ∀ k ∈ Finset.univ,
          0 ≤ (MvPolynomial.C (w k) * MvPolynomial.pderiv k P).coeff γ := fun k _ => by
        rw [MvPolynomial.coeff_C_mul]
        exact mul_nonneg (hw k).le (isNonnegCoeff_pderiv hP.coeff_nonneg k γ)
      constructor
      · intro hne
        by_contra hall
        push Not at hall
        apply hne
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv,
          MvPolynomial.notMem_support_iff.mp (hall k), zero_mul, mul_zero]
      · rintro ⟨k, hk⟩ hsum0
        have htk := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 k (Finset.mem_univ k)
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv] at htk
        have hpos : ((γ k : ℝ) + 1) ≠ 0 := by positivity
        have hc0 : P.coeff (γ + Finsupp.single k (1 : ℕ)) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp htk).resolve_left (hw k).ne')).resolve_right hpos
        exact (MvPolynomial.mem_support_iff.mp hk) hc0
    intro α hα β hβ i hi
    obtain ⟨k₁, hα'⟩ := (hmem α).mp hα
    obtain ⟨k₂, hβ'⟩ := (hmem β).mp hβ
    set α' := α + Finsupp.single k₁ (1 : ℕ)
    set β' := β + Finsupp.single k₂ (1 : ℕ)
    have hadd_comm_sub : ∀ (μ : σ →₀ ℕ) (a b c : σ), 0 < μ a →
        (μ - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ)) + Finsupp.single c (1 : ℕ) =
        (μ + Finsupp.single c (1 : ℕ)) - Finsupp.single a (1 : ℕ) + Finsupp.single b (1 : ℕ) := by
      intro μ a b c hμa
      ext m
      simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
        Finsupp.single_apply]
      by_cases hma : m = a
      · subst hma
        simp only [↓reduceIte]
        omega
      · simp only [hma, ↓reduceIte, Nat.sub_zero]
        omega
    by_cases hik₂ : i = k₂
    · rcases hik₂ with rfl
      by_cases hlt : β i + 1 < α' i
      · have hi' : β' i < α' i := by
          simp only [β', FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
          omega
        obtain ⟨j, hj', hstep⟩ := hP.mConvexSupport α' hα' β' hβ' i hi'
        have hji : j ≠ i := fun h => by
          subst h
          omega
        have hj : α j < β j := by
          simp only [α', β', FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
            hji, ↓reduceIte, add_zero] at hj'
          omega
        refine ⟨j, hj, (hmem _).mpr ⟨k₁, ?_⟩⟩
        rw [hadd_comm_sub α i j k₁ (by omega)]
        exact hstep
      · have hαi_eq : α i = β i + 1 := by
          simp only [α', FunLike.coe_add, Pi.add_apply] at hlt
          omega
        have hk₁i : k₁ ≠ i := by
          intro h
          subst h
          simp only [α', FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hlt
          omega
        by_cases hk₁_lt : α k₁ < β k₁
        · refine ⟨k₁, hk₁_lt, (hmem _).mpr ⟨i, ?_⟩⟩
          have hrew : α - Finsupp.single i (1 : ℕ) + Finsupp.single k₁ (1 : ℕ) +
              Finsupp.single i (1 : ℕ) = α' := by
            ext m
            simp only [α', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
              Finsupp.single_apply]
            by_cases hmi : m = i
            · rcases hmi with rfl
              simp only [↓reduceIte]
              omega
            · simp only [hmi, ↓reduceIte, Nat.sub_zero, add_zero]
          rw [hrew]
          exact hα'
        · have hk₁' : β' k₁ < α' k₁ := by
            simp only [α', β', FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
              ↓reduceIte, hk₁i, add_zero]
            omega
          obtain ⟨j, hj', hstep⟩ := hP.mConvexSupport α' hα' β' hβ' k₁ hk₁'
          have hjk₁ : j ≠ k₁ := fun h => by
            subst h
            omega
          have hji : j ≠ i := by
            intro h
            subst h
            simp only [α', β', FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
              ↓reduceIte, Ne.symm hk₁i, add_zero] at hj'
            omega
          have hj : α j < β j := by
            simp only [α', β', add_apply, Finsupp.single_apply, hjk₁, hji,
              ↓reduceIte, add_zero] at hj'
            omega
          refine ⟨j, hj, (hmem _).mpr ⟨i, ?_⟩⟩
          convert hstep using 1
          ext m
          simp only [α', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs <;> subst_vars <;> omega
    · have hi' : β' i < α' i := by
        simp only [α', β', FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
          hik₂, ↓reduceIte, add_zero]
        omega
      obtain ⟨j, hj', hstep⟩ := hP.mConvexSupport α' hα' β' hβ' i hi'
      by_cases hjk₂ : j ≠ k₂
      · have hj : α j < β j := by
          simp only [α', β', FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
            hjk₂, ↓reduceIte, add_zero] at hj'
          omega
        refine ⟨j, hj, (hmem _).mpr ⟨k₁, ?_⟩⟩
        rw [hadd_comm_sub α i j k₁ (by omega)]
        exact hstep
      · push Not at hjk₂
        rcases hjk₂ with rfl
        by_cases hlt_k₂ : α j < β j
        · refine ⟨j, hlt_k₂, (hmem _).mpr ⟨k₁, ?_⟩⟩
          rw [hadd_comm_sub α i j k₁ (by omega)]
          exact hstep
        · have hαk₂_eq : α j = β j := by
            simp only [α', β', FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hj'
            omega
          have hk₁k₂ : k₁ ≠ j := by
            intro h
            subst h
            simp only [α', β', FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hj'
            omega
          set γ := α' - Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ)
          by_cases hk₁i : k₁ = i
          · rcases hk₁i with rfl
            have hγ_eq : γ = α + Finsupp.single j (1 : ℕ) := by
              ext m
              simp only [γ, α', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                Finsupp.single_apply]
              by_cases hmi : m = k₁
              · rcases hmi with rfl
                simp only [↓reduceIte]
                omega
              · simp only [hmi, ↓reduceIte, add_zero, Nat.sub_zero]
            have hiγ : β' k₁ < γ k₁ := by
              rw [hγ_eq]
              simp only [β', FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
                hik₂, ↓reduceIte, add_zero]
              omega
            obtain ⟨j₂, hj₂', hstep2⟩ := hP.mConvexSupport γ hstep β' hβ' k₁ hiγ
            have hj₂k₂ : j₂ ≠ j := by
              intro h
              subst h
              rw [hγ_eq] at hj₂'
              simp only [β', FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hj₂'
              omega
            have hj₂ : α j₂ < β j₂ := by
              rw [hγ_eq] at hj₂'
              simp only [β', FunLike.coe_add, Pi.add_apply, Finsupp.single_apply,
                hj₂k₂, ↓reduceIte, add_zero] at hj₂'
              exact hj₂'
            refine ⟨j₂, hj₂, (hmem _).mpr ⟨j, ?_⟩⟩
            rw [hadd_comm_sub α k₁ j₂ j (by omega), ← hγ_eq]
            exact hstep2
          · by_cases hk₁_lt : α k₁ < β k₁
            · refine ⟨k₁, hk₁_lt, (hmem _).mpr ⟨j, ?_⟩⟩
              have hrew : α - Finsupp.single i (1 : ℕ) + Finsupp.single k₁ (1 : ℕ) +
                  Finsupp.single j (1 : ℕ) = γ := by
                rw [hadd_comm_sub α i k₁ j (by omega)]
                ext m
                simp only [γ, α', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply]
                by_cases hmi : m = i
                · rcases hmi with rfl
                  simp only [↓reduceIte, Ne.symm hk₁i, hik₂]
                · simp only [hmi, ↓reduceIte, Nat.sub_zero]
                  omega
              rw [hrew]
              exact hstep
            · have hk₁γ : β' k₁ < γ k₁ := by
                simp only [γ, α', β', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply,
                  Pi.sub_apply, Finsupp.single_apply]
                simp only [↓reduceIte, hk₁k₂, hk₁i, Nat.sub_zero, add_zero]
                omega
              obtain ⟨j₂, hj₂', hstep2⟩ := hP.mConvexSupport γ hstep β' hβ' k₁ hk₁γ
              have hj₂k₂ : j₂ ≠ j := by
                intro h
                subst h
                have hij : ¬ i = j₂ := hik₂
                simp only [γ, α', β', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply,
                  Pi.sub_apply, Finsupp.single_apply] at hj₂'
                simp only [↓reduceIte, Ne.symm hk₁k₂, Ne.symm hij, Nat.sub_zero, add_zero] at hj₂'
                omega
              have hj₂k₁ : j₂ ≠ k₁ := fun h => by
                subst h
                omega
              have hj₂i : j₂ ≠ i := by
                intro h
                subst h
                have hji : ¬ j = j₂ := Ne.symm hik₂
                simp only [γ, α', β', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply,
                  Pi.sub_apply, Finsupp.single_apply] at hj₂'
                simp only [↓reduceIte, Ne.symm hk₁i, Ne.symm hji, add_zero] at hj₂'
                omega
              have hj₂ : α j₂ < β j₂ := by
                simp only [γ, α', β', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply,
                  Pi.sub_apply, Finsupp.single_apply] at hj₂'
                simp only [hj₂k₁, hj₂k₂, hj₂i, ↓reduceIte, Nat.sub_zero, add_zero] at hj₂'
                exact hj₂'
              refine ⟨j₂, hj₂, (hmem _).mpr ⟨j, ?_⟩⟩
              have hrew : α - Finsupp.single i (1 : ℕ) + Finsupp.single j₂ (1 : ℕ) +
                  Finsupp.single j (1 : ℕ) =
                  γ - Finsupp.single k₁ (1 : ℕ) + Finsupp.single j₂ (1 : ℕ) := by
                ext m
                simp only [γ, α', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
                  Finsupp.single_apply]
                split_ifs <;> subst_vars <;> omega
              rw [hrew]
              exact hstep2
  · -- Part 2: Degree-2 Hessian equals `hessian w (iterPDeriv α P)` by Euler's identity.
    intro α hα
    rw [iterPDeriv_dirDeriv]
    have hQ : IsLorentzian 3 (iterPDeriv α P) := by
      have h := hP.iterPDeriv α (by omega)
      have hsub : d + 1 - ∑ i : σ, α i = 3 := by omega
      rwa [hsub] at h
    have hH_eq : MvPolynomial.hessian 0 (dirDeriv w (iterPDeriv α P)) =
        MvPolynomial.hessian w (iterPDeriv α P) := by
      ext i j
      simp only [MvPolynomial.hessian, dirDeriv_pderiv]
      unfold dirDeriv
      rw [map_sum]
      have hdeg1 :
          (MvPolynomial.pderiv i (MvPolynomial.pderiv j (iterPDeriv α P))).IsHomogeneous 1 :=
        isHomogeneous_pderiv (isHomogeneous_pderiv hQ.isHomogeneous j) i
      have heul := euler_identity hdeg1 w
      simp only [Nat.cast_one, one_mul] at heul
      rw [← heul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, MvPolynomial.eval_C]
      congr 1
      exact (eval_eq_eval_zero_of_isHomogeneous_zero (isHomogeneous_pderiv hdeg1 k) w).symm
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
  induction P using MvPolynomial.induction_on with
  | C r =>
    simp [linearSubst]
  | add P Q ihP ihQ => rw [map_add, map_add, map_add, ihP, ihQ]
  | mul_X P i ihP =>
    rw [map_mul, map_mul, map_mul, ihP, MvPolynomial.eval_X]
    congr 1
    unfold linearSubst
    rw [MvPolynomial.aeval_X, map_sum]
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mulVec, dotProduct]

/-- Linear variable substitutions preserve homogeneity of degree `d`. -/
lemma isHomogeneous_linearSubst [Fintype τ] (A : Matrix σ τ ℝ)
    {d : ℕ} {P : MvPolynomial σ ℝ} (hP : P.IsHomogeneous d) :
    (linearSubst A P).IsHomogeneous d := by
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum P.support _ _ fun α hα => ?_
  rw [MvPolynomial.monomial_eq, map_mul, linearSubst, MvPolynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one, map_finsuppProd]
  have hC : (MvPolynomial.C (P.coeff α) : MvPolynomial τ ℝ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C τ (P.coeff α)
  have hprod : (∏ i ∈ α.support,
      (MvPolynomial.aeval (fun j => ∑ l : τ, MvPolynomial.C (A j l) * MvPolynomial.X l)
        ((MvPolynomial.X i : MvPolynomial σ ℝ) ^ α i))).IsHomogeneous (∑ i ∈ α.support, α i) := by
    refine MvPolynomial.IsHomogeneous.prod α.support
      (fun i => MvPolynomial.aeval (fun j => ∑ l : τ, MvPolynomial.C (A j l) * MvPolynomial.X l)
        ((MvPolynomial.X i : MvPolynomial σ ℝ) ^ α i))
      (fun i => α i) fun i _ => ?_
    rw [map_pow, MvPolynomial.aeval_X]
    have hlin :
        (∑ l : τ, MvPolynomial.C (A i l) * MvPolynomial.X l : MvPolynomial τ ℝ).IsHomogeneous
          1 := by
      refine MvPolynomial.IsHomogeneous.sum Finset.univ _ _ fun l _ => ?_
      simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C τ (A i l)).mul (MvPolynomial.isHomogeneous_X ℝ l)
    simpa only [one_mul] using hlin.pow (α i)
  have hdeg : ∑ i ∈ α.support, α i = d := by
    have h1 := hP (MvPolynomial.mem_support_iff.mp hα)
    rw [Finsupp.weight_apply, Finsupp.sum] at h1
    simpa only [Pi.one_apply, smul_eq_mul, mul_one] using h1
  rw [hdeg] at hprod
  simpa only [zero_add, Finsupp.prod] using hC.mul hprod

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

private lemma isNonnegCoeff_prod {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial σ ℝ}
    (hf : ∀ i ∈ s, ∀ α, 0 ≤ (f i).coeff α) : ∀ α, 0 ≤ (∏ i ∈ s, f i).coeff α := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α
    rw [Finset.prod_empty, MvPolynomial.coeff_one]
    split_ifs <;> norm_num
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact isNonnegCoeff_mul (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- Nonnegative linear substitutions preserve coefficient nonnegativity. -/
lemma isNonnegCoeff_linearSubst [Fintype τ]
    {A : Matrix σ τ ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {P : MvPolynomial σ ℝ} (hP : ∀ α, 0 ≤ P.coeff α) :
    ∀ α, 0 ≤ (linearSubst A P).coeff α := by
  classical
  rw [P.as_sum, map_sum]
  refine isNonnegCoeff_sum P.support fun α _ => ?_
  rw [MvPolynomial.monomial_eq, map_mul, linearSubst, MvPolynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, ← MvPolynomial.C_eq_smul_one, map_finsuppProd]
  refine isNonnegCoeff_mul (fun β => by
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact hP α
    · exact le_refl 0) ?_
  rw [Finsupp.prod]
  refine isNonnegCoeff_prod α.support fun i _ => ?_
  rw [map_pow, MvPolynomial.aeval_X]
  refine isNonnegCoeff_pow (isNonnegCoeff_sum Finset.univ fun l _ => ?_) (α i)
  intro β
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
    -- Commute `iterPDeriv β` past `linearSubst A` via directional derivatives along columns of `A`.
    have hstep : ∀ γ : τ →₀ ℕ,
        ∃ Q : MvPolynomial σ ℝ,
          ((∑ j : τ, γ j) ≤ d → IsLorentzian (d - ∑ j : τ, γ j) Q) ∧
          (d < (∑ j : τ, γ j) → Q = 0) ∧
          iterPDeriv γ (linearSubst A P) = linearSubst A Q := by
      refine finsupp_induction_single_one ?_ ?_
      · refine ⟨P, fun _ => by
          simpa only [FunLike.coe_zero, Pi.zero_apply, Finset.sum_const_zero, Nat.sub_zero]
            using hP,
          fun h => by
            simp only [FunLike.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at h
            omega,
          by rw [iterPDeriv_zero]⟩
      · intro γ j ih
        obtain ⟨Q, hQlor, hQzero, hQeq⟩ := ih
        let Q' := dirDeriv (fun i => A i j) Q
        have hsum_add : ∑ l : τ, (γ + Finsupp.single j (1 : ℕ)) l = (∑ l : τ, γ l) + 1 :=
          finsupp_sum_add_single γ j
        refine ⟨Q', ?_, ?_, ?_⟩
        · intro hle
          have hQ1 : IsLorentzian ((d - ∑ l : τ, (γ + Finsupp.single j (1 : ℕ)) l) + 1) Q := by
            have hsub : d - ∑ l : τ, γ l =
                (d - ∑ l : τ, (γ + Finsupp.single j (1 : ℕ)) l) + 1 := by omega
            rw [← hsub]
            exact hQlor (by omega)
          exact hQ1.dirDeriv (fun i => (hA i j).le)
        · intro hgt
          by_cases hgt' : d < ∑ l : τ, γ l
          · unfold Q' dirDeriv
            rw [hQzero hgt']
            simp only [map_zero, mul_zero, Finset.sum_const_zero]
          · have heq : ∑ l : τ, γ l = d := by omega
            have hQ0 : Q.IsHomogeneous 0 := by
              have h := (hQlor (by omega)).isHomogeneous
              rwa [heq, Nat.sub_self] at h
            unfold Q' dirDeriv
            exact Finset.sum_eq_zero fun i _ => by
              rw [pderiv_eq_zero_of_isHomogeneous_zero hQ0 i, mul_zero]
        · rw [iterPDeriv_add_single, hQeq, pderiv_linearSubst]
          unfold Q' dirDeriv
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul]
          change A i j • linearSubst A (MvPolynomial.pderiv i Q) =
            linearSubst A (MvPolynomial.C (A i j)) *
              linearSubst A (MvPolynomial.pderiv i Q)
          rw [linearSubst, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul]
    obtain ⟨Q, hQlor, hQzero, hQeq⟩ := hstep β
    rw [hQeq]
    by_cases hle : (∑ j : τ, β j) ≤ d
    · rcases (hQlor hle).concaveOn_log_and_hessian.1 with hQ0 | hconcQ
      · exact Or.inl (by rw [hQ0, map_zero])
      · right
        refine ⟨convex_posOrthant τ, fun x hx y hy a b ha hb hab => ?_⟩
        have hAx : A.mulVec x ∈ posOrthant σ := fun i => by
          simp only [mulVec, dotProduct]
          exact Finset.sum_pos (fun j _ => mul_pos (hA i j) (hx j)) Finset.univ_nonempty
        have hAy : A.mulVec y ∈ posOrthant σ := fun i => by
          simp only [mulVec, dotProduct]
          exact Finset.sum_pos (fun j _ => mul_pos (hA i j) (hy j)) Finset.univ_nonempty
        have hlin : A.mulVec (a • x + b • y) = a • A.mulVec x + b • A.mulVec y := by
          rw [mulVec_add, mulVec_smul, mulVec_smul]
        simp_rw [eval_linearSubst, hlin]
        exact hconcQ.2 hAx hAy ha hb hab
    · exact Or.inl (by rw [hQzero (by omega), map_zero])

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
  have heq : ∀ R : MvPolynomial σ ℝ,
      MvPolynomial.rename f R = Cslib.ForMathlib.MvPolynomial.linearSubst A R := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C r =>
      simp [Cslib.ForMathlib.MvPolynomial.linearSubst]
    | add R₁ R₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
    | mul_X R i ih =>
      rw [map_mul, map_mul, ih, MvPolynomial.rename_X]
      congr 1
      unfold Cslib.ForMathlib.MvPolynomial.linearSubst
      rw [MvPolynomial.aeval_X]
      have hterm : ∀ j : τ, MvPolynomial.C (A i j) * MvPolynomial.X j =
          if f i = j then MvPolynomial.X j else 0 := fun j => by
        simp only [A, Matrix.of_apply]
        split_ifs
        · rw [map_one, one_mul]
        · rw [map_zero, zero_mul]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [heq P]
  exact hP.linearSubst hA

/-- Products preserve `IsLorentzian` (Brändén–Huh 2020, Corollary 2.32). -/
theorem IsLorentzian.mul [Fintype σ]
    {d e : ℕ} {P Q : MvPolynomial σ ℝ} (hP : IsLorentzian d P) (hQ : IsLorentzian e Q) :
    IsLorentzian (d + e) (P * Q) := by
  classical
  let Pl : MvPolynomial (σ ⊕ σ) ℝ := MvPolynomial.rename Sum.inl P
  let Qr : MvPolynomial (σ ⊕ σ) ℝ := MvPolynomial.rename Sum.inr Q
  -- Prove strong log-concavity of the disjoint-variable product `Pl * Qr`.
  have hprod_lor : IsLorentzian (d + e) (Pl * Qr) := by
    rw [isLorentzian_iff_isStronglyLogConcave]
    have hPl_lor : IsLorentzian d Pl := hP.rename Sum.inl
    have hQr_lor : IsLorentzian e Qr := hQ.rename Sum.inr
    refine ⟨hPl_lor.isHomogeneous.mul hQr_lor.isHomogeneous,
      isNonnegCoeff_mul hPl_lor.coeff_nonneg hQr_lor.coeff_nonneg, fun α => ?_⟩
    let αL : σ →₀ ℕ := α.comapDomain Sum.inl Sum.inl_injective.injOn
    let αR : σ →₀ ℕ := α.comapDomain Sum.inr Sum.inr_injective.injOn
    have hiter_prod : Lorentzian.iterPDeriv α (Pl * Qr) =
        MvPolynomial.rename Sum.inl (Lorentzian.iterPDeriv αL P) *
          MvPolynomial.rename Sum.inr (Lorentzian.iterPDeriv αR Q) := by
      refine finsupp_induction_single_one
        (p := fun β => Lorentzian.iterPDeriv β (Pl * Qr) =
          MvPolynomial.rename Sum.inl
            (Lorentzian.iterPDeriv (β.comapDomain Sum.inl Sum.inl_injective.injOn) P) *
          MvPolynomial.rename Sum.inr
            (Lorentzian.iterPDeriv (β.comapDomain Sum.inr Sum.inr_injective.injOn) Q))
        ?_ ?_ α
      · have hL : (0 : σ ⊕ σ →₀ ℕ).comapDomain Sum.inl Sum.inl_injective.injOn = 0 := by
          ext i
          simp only [Finsupp.comapDomain_apply, FunLike.coe_zero, Pi.zero_apply]
        have hR : (0 : σ ⊕ σ →₀ ℕ).comapDomain Sum.inr Sum.inr_injective.injOn = 0 := by
          ext i
          simp only [Finsupp.comapDomain_apply, FunLike.coe_zero, Pi.zero_apply]
        rw [hL, hR, iterPDeriv_zero, iterPDeriv_zero, iterPDeriv_zero]
      · intro β s ih
        rw [iterPDeriv_add_single, ih]
        cases s with
        | inl i =>
          have hcL : (β + Finsupp.single (Sum.inl i) (1 : ℕ)).comapDomain Sum.inl
              Sum.inl_injective.injOn =
              β.comapDomain Sum.inl Sum.inl_injective.injOn + Finsupp.single i (1 : ℕ) := by
            ext j
            simp only [Finsupp.comapDomain_apply, FunLike.coe_add, Pi.add_apply,
              Finsupp.single_apply, Sum.inl.injEq]
          have hcR : (β + Finsupp.single (Sum.inl i) (1 : ℕ)).comapDomain Sum.inr
              Sum.inr_injective.injOn =
              β.comapDomain Sum.inr Sum.inr_injective.injOn := by
            ext j
            simp
          rw [hcL, hcR, iterPDeriv_add_single, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_rename_of_ne (fun _ => Sum.inr_ne_inl),
            MvPolynomial.pderiv_rename Sum.inl_injective, mul_zero, add_zero]
        | inr i =>
          have hcL : (β + Finsupp.single (Sum.inr i) (1 : ℕ)).comapDomain Sum.inl
              Sum.inl_injective.injOn =
              β.comapDomain Sum.inl Sum.inl_injective.injOn := by
            ext j
            simp
          have hcR : (β + Finsupp.single (Sum.inr i) (1 : ℕ)).comapDomain Sum.inr
              Sum.inr_injective.injOn =
              β.comapDomain Sum.inr Sum.inr_injective.injOn + Finsupp.single i (1 : ℕ) := by
            ext j
            simp only [Finsupp.comapDomain_apply, FunLike.coe_add, Pi.add_apply,
              Finsupp.single_apply, Sum.inr.injEq]
          rw [hcL, hcR, iterPDeriv_add_single, MvPolynomial.pderiv_mul,
            MvPolynomial.pderiv_rename_of_ne (fun _ => Sum.inl_ne_inr),
            MvPolynomial.pderiv_rename Sum.inr_injective, zero_mul, zero_add]
    rw [hiter_prod]
    by_cases h0L : Lorentzian.iterPDeriv αL P = 0
    · left
      rw [h0L, map_zero, zero_mul]
    · by_cases h0R : Lorentzian.iterPDeriv αR Q = 0
      · left
        rw [h0R, map_zero, mul_zero]
      · right
        have hconcL :=
          ((isLorentzian_iff_isStronglyLogConcave.mp hP).concaveOn_log_iterPDeriv αL).resolve_left
            h0L
        have hconcR :=
          ((isLorentzian_iff_isStronglyLogConcave.mp hQ).concaveOn_log_iterPDeriv αR).resolve_left
            h0R
        refine ⟨convex_posOrthant (σ ⊕ σ), fun x hx y hy a b ha hb hab => ?_⟩
        have hxL : (fun i => x (Sum.inl i)) ∈ posOrthant σ := fun i => hx (Sum.inl i)
        have hyL : (fun i => y (Sum.inl i)) ∈ posOrthant σ := fun i => hy (Sum.inl i)
        have hxR : (fun i => x (Sum.inr i)) ∈ posOrthant σ := fun i => hx (Sum.inr i)
        have hyR : (fun i => y (Sum.inr i)) ∈ posOrthant σ := fun i => hy (Sum.inr i)
        have hlog_eq : ∀ z ∈ posOrthant (σ ⊕ σ),
            Real.log (MvPolynomial.eval z
              (MvPolynomial.rename Sum.inl (Lorentzian.iterPDeriv αL P) *
                MvPolynomial.rename Sum.inr (Lorentzian.iterPDeriv αR Q))) =
            Real.log (MvPolynomial.eval (fun i => z (Sum.inl i)) (Lorentzian.iterPDeriv αL P)) +
            Real.log (MvPolynomial.eval (fun i => z (Sum.inr i)) (Lorentzian.iterPDeriv αR Q)) := by
          intro z hz
          rw [map_mul, MvPolynomial.eval_rename, MvPolynomial.eval_rename]
          have hpL : 0 < MvPolynomial.eval (z ∘ Sum.inl) (Lorentzian.iterPDeriv αL P) :=
            eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hP.coeff_nonneg αL) h0L
              (fun i => hz (Sum.inl i))
          have hpR : 0 < MvPolynomial.eval (z ∘ Sum.inr) (Lorentzian.iterPDeriv αR Q) :=
            eval_pos_of_nonneg_ne_zero (isNonnegCoeff_iterPDeriv hQ.coeff_nonneg αR) h0R
              (fun i => hz (Sum.inr i))
          exact Real.log_mul hpL.ne' hpR.ne'
        dsimp only
        rw [hlog_eq x hx, hlog_eq y hy,
          hlog_eq (a • x + b • y) (convex_posOrthant _ hx hy ha hb hab)]
        have h1 := hconcL.2 hxL hyL ha hb hab
        have h2 := hconcR.2 hxR hyR ha hb hab
        dsimp only at h1 h2
        have hL : (fun i => (a • x + b • y) (Sum.inl i)) =
            a • (fun i => x (Sum.inl i)) + b • (fun i => y (Sum.inl i)) := rfl
        have hR : (fun i => (a • x + b • y) (Sum.inr i)) =
            a • (fun i => x (Sum.inr i)) + b • (fun i => y (Sum.inr i)) := rfl
        rw [hL, hR]
        simp only [smul_eq_mul] at h1 h2 ⊢
        linarith
  -- Diagonalize `σ ⊕ σ → σ` via `IsLorentzian.rename`.
  have hdiag := hprod_lor.rename (Sum.elim id id)
  have heq : MvPolynomial.rename (Sum.elim id id) (Pl * Qr) = P * Q := by
    rw [map_mul]
    simp only [Pl, Qr, MvPolynomial.rename_rename]
    have hL : Sum.elim (id : σ → σ) id ∘ Sum.inl = id := rfl
    have hR : Sum.elim (id : σ → σ) id ∘ Sum.inr = id := rfl
    rw [hL, hR, MvPolynomial.rename_id, AlgHom.id_apply, AlgHom.id_apply]
  rwa [heq] at hdiag

end RenameMul

end Cslib.Lorentzian
