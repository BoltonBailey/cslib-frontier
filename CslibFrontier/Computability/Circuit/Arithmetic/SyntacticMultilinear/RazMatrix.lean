/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import CslibFrontier.Foundations.Data.Finset.SumAveraging
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raz's Multilinear Partial-Derivative Matrix and Simultaneous Partition Anti-Concentration

This module provides the linear-algebraic and combinatorial infrastructure for Raz's
superpolynomial lower bound on syntactically multilinear arithmetic formulas ([Raz][Raz2009];
see also [Saptharishi][Saptharishi2026Survey]). It does not yet prove the formula lower bound
itself, which is left for a follow-up built on this interface.

1. **Multilinear partial-derivative matrix (`subsetMonomial`, `razMatrix`):**
   For subsets `A, B : Finset σ` of variables and `f : MvPolynomial σ K`, `razMatrix A B f` is the
   `(A → Bool) × (B → Bool)` matrix whose `(r, c)` entry is the coefficient in `f` of the
   multilinear monomial `subsetMonomial A r + subsetMonomial B c`.
   * *Linearity and support rank cap:* `razMatrix` is additive (`razMatrix_add`, `razMatrix_sum`)
     with subadditive rank (`rank_razMatrix_sum_le`), satisfies
     `(razMatrix A B f).rank ≤ 2 ^ min A.card B.card` (`rank_razMatrix_le_two_pow_min`), and when
     `f.vars ⊆ U`, drops to `(razMatrix A B f).rank ≤ 2 ^ min (A ∩ U).card (B ∩ U).card`
     (`rank_razMatrix_le_of_vars_subset`).
   * *Kronecker multiplicativity on variable-disjoint products:* when `Disjoint S T`, `f.vars ⊆ S`,
     and `g.vars ⊆ T`, `razMatrix A B (f * g)` satisfies
     `(razMatrix A B (f * g)).rank ≤
       (razMatrix (A ∩ S) (B ∩ S) f).rank * (razMatrix (A ∩ T) (B ∩ T) g).rank`
     (`rank_razMatrix_mul_le`), extending by induction to pairwise-disjoint finite products
     (`rank_razMatrix_prod_le`). When `A ⊆ S ∪ T` and `B ⊆ S ∪ T`, `razMatrix A B (f * g)` is
     explicitly a submatrix of `razMatrix (A ∩ S) (B ∩ S) f ⊗ₖ razMatrix (A ∩ T) (B ∩ T) g`
     (`razMatrix_mul_eq_submatrix_kronecker`).
   * *Unused-variable and single-bucket imbalance rank drops:* on any complementary partition
     `(A, Aᶜ)` of `Fin (2 * m)`, either `2 * D` unused variables or a single factor `U j₀` with
     `2 * min (A ∩ U j₀).card (Aᶜ ∩ U j₀).card + 2 * D ≤ (U j₀).card` forces
     `(razMatrix A Aᶜ _).rank ≤ 2 ^ (m - D)` (`rank_razMatrix_le_of_unused_card`,
     `rank_razMatrix_prod_le_of_unbalanced`).

2. **Full rank `2 ^ m` on paired bilinear products (`pairedProdPoly`,
   `rank_razMatrix_pairedProdPoly`):**
   Over every field `K` (characteristic-free), for any nonzero `sgn : K` (`sgn = -1` for the
   determinant gadget, `sgn = 1` for the permanent gadget) and any bijection
   `e : Fin m ⊕ Fin m ≃ Fin (2 * m)`,
   `pairedProdPoly K sgn e = ∏ t : Fin m, (1 + C sgn * X (e (.inl t)) * X (e (.inr t)))` has exact
   full rank `2 ^ m` under the induced partition `(A, B)`.

3. **Simultaneous multi-bucket balanced-partition anti-concentration
   (`exists_balanced_partition_unbalanced_on_families`):**
   Using `Cslib.choose_half_sq_mul_le` and a squared-cardinality union bound, for `10 ≤ r`,
   `m ≤ 2 ^ (6 * r)`, and at most `2 ^ (r ^ 2 / 4)` families of `r` disjoint buckets of size at
   least `2 ^ (4 * r)`, there exists a balanced subset `A : Finset (Fin (2 * m))` (`A.card = m`)
   that `2 ^ r`-unbalances at least one bucket in every family simultaneously.

## Main definitions

* `Cslib.Circuits.Arithmetic.subsetMonomial`: multilinear `0/1` exponent vector on `A : Finset σ`.
* `Cslib.Circuits.Arithmetic.razMatrix`: Raz's `(A → Bool) × (B → Bool)` multilinear coefficient
  matrix.
* `Cslib.Circuits.Arithmetic.pairedProdPoly`: canonical `2 ^ m`-rank paired product
  `∏ t : Fin m, (1 + C sgn * X (e (.inl t)) * X (e (.inr t)))`.

## Main results

* `Cslib.Circuits.Arithmetic.rank_razMatrix_le_of_vars_subset`,
  `Cslib.Circuits.Arithmetic.rank_razMatrix_mul_le`,
  `Cslib.Circuits.Arithmetic.rank_razMatrix_prod_le`,
  `Cslib.Circuits.Arithmetic.rank_razMatrix_le_of_unused_card`,
  `Cslib.Circuits.Arithmetic.rank_razMatrix_prod_le_of_unbalanced`: support, Kronecker product,
  and imbalance rank bounds on `razMatrix`.
* `Cslib.Circuits.Arithmetic.rank_razMatrix_pairedProdPoly`: exact full rank `2 ^ m` over every
  field for any nonzero scalar `sgn`.
* `Cslib.Circuits.Arithmetic.exists_balanced_partition_unbalanced_on_families`: simultaneous
  balanced-partition anti-concentration across `≤ 2 ^ (r ^ 2 / 4)` bucket families.

## References

* [R. Raz, *Multi-Linear Formulas for Permanent and Determinant are of Super-Polynomial
  Size*][Raz2009]
* [R. Saptharishi, *A survey of lower bounds in arithmetic circuit
  complexity*][Saptharishi2026Survey]
-/

public section

open scoped Kronecker Matrix
open Finset MvPolynomial

namespace Cslib.Circuits.Arithmetic

/-! ### Section 1: Multilinear Partition Matrix (`razMatrix`) and Kronecker Rank Bounds -/

section RazMatrix

variable {σ K : Type*}

/-- Multilinear `0/1` exponent vector supported on `A : Finset σ` selected by `r : A → Bool`. -/
noncomputable def subsetMonomial (A : Finset σ) (r : A → Bool) : σ →₀ ℕ :=
  ∑ x : A, if r x then Finsupp.single x.val 1 else 0

theorem subsetMonomial_apply [DecidableEq σ] (A : Finset σ) (r : A → Bool) (v : σ) :
    subsetMonomial A r v = if hv : v ∈ A then (if r ⟨v, hv⟩ then 1 else 0) else 0 := by
  have hsum : ∀ s : Finset A,
      (∑ x ∈ s, if r x then Finsupp.single x.val 1 else (0 : σ →₀ ℕ)) v =
        ∑ x ∈ s, (if r x then Finsupp.single x.val 1 else (0 : σ →₀ ℕ)) v := by
    intro s
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha _ => simp [Finset.sum_insert ha]
  rw [subsetMonomial, hsum]
  by_cases hv : v ∈ A
  · rw [dite_eq_left hv, Finset.sum_eq_single (⟨v, hv⟩ : A)]
    · cases r ⟨v, hv⟩ <;> simp
    · intro x _ hne
      have hxne : x.val ≠ v := fun h => hne (Subtype.ext h)
      cases r x <;> simp [hxne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · rw [dite_eq_right hv]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hxne : x.val ≠ v := fun h => hv (h ▸ x.property)
    cases r x <;> simp [hxne]

/-- Raz's `(A → Bool) × (B → Bool)` multilinear partial-derivative / coefficient matrix: entry
`(r, c)` is the coefficient in `f` of `subsetMonomial A r + subsetMonomial B c`. -/
noncomputable def razMatrix [CommSemiring K] (A B : Finset σ)
    (f : MvPolynomial σ K) : Matrix (A → Bool) (B → Bool) K :=
  Matrix.of fun r c => f.coeff (subsetMonomial A r + subsetMonomial B c)

@[simp] theorem razMatrix_apply [CommSemiring K] (A B : Finset σ)
    (f : MvPolynomial σ K) (r : A → Bool) (c : B → Bool) :
    razMatrix A B f r c = f.coeff (subsetMonomial A r + subsetMonomial B c) := by
  unfold razMatrix
  rfl

@[simp] theorem razMatrix_zero [CommSemiring K] (A B : Finset σ) :
    razMatrix A B (0 : MvPolynomial σ K) = 0 := by
  ext
  simp

theorem razMatrix_add [CommSemiring K] (A B : Finset σ)
    (f g : MvPolynomial σ K) :
    razMatrix A B (f + g) = razMatrix A B f + razMatrix A B g := by
  ext
  simp

theorem razMatrix_sum [CommSemiring K] {ι : Type*} (A B : Finset σ)
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    razMatrix A B (∑ i ∈ s, f i) = ∑ i ∈ s, razMatrix A B (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, razMatrix_add, ih, Finset.sum_insert ha]

/-- Over a field, `(razMatrix A B f).rank ≤ 2 ^ min A.card B.card`. -/
theorem rank_razMatrix_le_two_pow_min [Field K] (A B : Finset σ)
    (f : MvPolynomial σ K) :
    (razMatrix A B f).rank ≤ 2 ^ min A.card B.card := by
  classical
  rcases min_cases A.card B.card with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
    exact (Matrix.rank_le_card_height _).trans_eq (by simp)
  · rw [h]
    exact (Matrix.rank_le_card_width _).trans_eq (by simp)

/-- Subadditivity of `razMatrix` rank over finite sums. -/
theorem rank_razMatrix_sum_le [Field K] {ι : Type*} (A B : Finset σ)
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (razMatrix A B (∑ i ∈ s, f i)).rank ≤ ∑ i ∈ s, (razMatrix A B (f i)).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, razMatrix_add, Finset.sum_insert ha]
    exact (Cslib.ForMathlib.Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private noncomputable def restrictInd [DecidableEq σ] (K : Type*) [Semiring K]
    (A U : Finset σ) : Matrix (A → Bool) ((A ∩ U : Finset σ) → Bool) K :=
  Matrix.of fun r r' =>
    if (∀ x : A, x.val ∉ U → r x = false) ∧
        (∀ x : (A ∩ U : Finset σ), r ⟨x.val, (Finset.mem_inter.mp x.property).1⟩ = r' x)
    then 1 else 0

private theorem restrictInd_apply_of_all_false [DecidableEq σ] [Semiring K] {A U : Finset σ}
    {r : A → Bool} (hr : ∀ x : A, x.val ∉ U → r x = false) (r' : (A ∩ U : Finset σ) → Bool) :
    restrictInd K A U r r' =
      if r' = (fun x => r ⟨x.val, (Finset.mem_inter.mp x.property).1⟩) then 1 else 0 := by
  dsimp only [restrictInd, Matrix.of_apply]
  by_cases heq : r' = fun x => r ⟨x.val, (Finset.mem_inter.mp x.property).1⟩
  · subst heq
    rw [ite_eq_left ⟨hr, fun _ => rfl⟩, ite_eq_left rfl]
  · rw [ite_eq_right, ite_eq_right heq]
    rintro ⟨-, hall⟩
    exact heq (funext fun x => (hall x).symm)

private theorem restrictInd_apply_eq_zero [DecidableEq σ] [Semiring K] {A U : Finset σ}
    {r : A → Bool} {x : A} (hxU : x.val ∉ U) (hxr : r x = true)
    (r' : (A ∩ U : Finset σ) → Bool) :
    restrictInd K A U r r' = 0 := by
  dsimp only [restrictInd, Matrix.of_apply]
  rw [ite_eq_right]
  rintro ⟨hall, -⟩
  exact absurd (hall x hxU) (by simp [hxr])

private theorem coeff_eq_zero_of_notMem_vars [CommSemiring K]
    {U : Finset σ} {f : MvPolynomial σ K} (hf : f.vars ⊆ U)
    {d : σ →₀ ℕ} {v : σ} (hvU : v ∉ U) (hdv : d v ≠ 0) :
    f.coeff d = 0 := by
  classical
  by_contra hne
  exact hdv (MvPolynomial.mem_support_notMem_vars_zero
    (MvPolynomial.mem_support_iff.mpr hne) fun hv => hvU (hf hv))

private theorem subsetMonomial_eq_inter_of_all_false [DecidableEq σ] {A U : Finset σ}
    {r : A → Bool} (hr : ∀ x : A, x.val ∉ U → r x = false) :
    subsetMonomial A r =
      subsetMonomial (A ∩ U) (fun x => r ⟨x.val, (Finset.mem_inter.mp x.property).1⟩) := by
  ext v
  simp only [subsetMonomial_apply, Finset.mem_inter]
  by_cases hvA : v ∈ A
  · by_cases hvU : v ∈ U
    · simp [hvA, hvU]
    · simp [hvA, hvU, hr ⟨v, hvA⟩ hvU]
  · simp [hvA]

private theorem razMatrix_eq_mul_inter_mul [CommSemiring K] [DecidableEq σ]
    {A B U : Finset σ} {f : MvPolynomial σ K} (hf : f.vars ⊆ U) :
    razMatrix A B f =
      restrictInd K A U * razMatrix (A ∩ U) (B ∩ U) f * (restrictInd K B U)ᵀ := by
  ext r c
  by_cases hr : ∀ x : A, x.val ∉ U → r x = false
  · by_cases hc : ∀ y : B, y.val ∉ U → c y = false
    · simp only [Matrix.mul_apply, Matrix.transpose_apply,
        restrictInd_apply_of_all_false hr, restrictInd_apply_of_all_false hc,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, razMatrix_apply]
      rw [subsetMonomial_eq_inter_of_all_false hr, subsetMonomial_eq_inter_of_all_false hc]
    · push Not at hc
      obtain ⟨y, hyU, hyT⟩ := hc
      have hytrue : c y = true := Bool.eq_true_of_not_eq_false hyT
      simp only [Matrix.mul_apply, Matrix.transpose_apply,
        restrictInd_apply_eq_zero hyU hytrue, mul_zero, Finset.sum_const_zero, razMatrix_apply]
      refine coeff_eq_zero_of_notMem_vars hf hyU (v := y.val) ?_
      rw [add_apply, subsetMonomial_apply, subsetMonomial_apply, dite_eq_left y.property]
      have hy_eq : (⟨y.val, y.property⟩ : B) = y := Subtype.ext rfl
      rw [hy_eq, hytrue]
      simp
  · push Not at hr
    obtain ⟨x, hxU, hxT⟩ := hr
    have hxtrue : r x = true := Bool.eq_true_of_not_eq_false hxT
    simp only [Matrix.mul_apply, restrictInd_apply_eq_zero hxU hxtrue,
      zero_mul, Finset.sum_const_zero, razMatrix_apply]
    refine coeff_eq_zero_of_notMem_vars hf hxU (v := x.val) ?_
    rw [add_apply, subsetMonomial_apply, dite_eq_left x.property]
    have hx_eq : (⟨x.val, x.property⟩ : A) = x := Subtype.ext rfl
    rw [hx_eq, hxtrue]
    simp

private theorem rank_razMatrix_le_rank_inter_of_vars_subset [Field K] [DecidableEq σ]
    {A B U : Finset σ} {f : MvPolynomial σ K} (hf : f.vars ⊆ U) :
    (razMatrix A B f).rank ≤ (razMatrix (A ∩ U) (B ∩ U) f).rank := by
  rw [razMatrix_eq_mul_inter_mul hf]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- If `f.vars ⊆ U`, then `(razMatrix A B f).rank ≤ 2 ^ min (A ∩ U).card (B ∩ U).card`
because rows or columns setting any variable outside `U` to `true` are identically zero. -/
theorem rank_razMatrix_le_of_vars_subset [Field K] [DecidableEq σ] {A B U : Finset σ}
    {f : MvPolynomial σ K} (hf : f.vars ⊆ U) :
    (razMatrix A B f).rank ≤ 2 ^ min (A ∩ U).card (B ∩ U).card :=
  (rank_razMatrix_le_rank_inter_of_vars_subset hf).trans (rank_razMatrix_le_two_pow_min _ _ _)

private theorem subsetMonomial_eq_inter_add_inter [DecidableEq σ] {A S T : Finset σ}
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) (r : A → Bool) :
    subsetMonomial A r =
      subsetMonomial (A ∩ S) (fun x => r ⟨x.val, (Finset.mem_inter.mp x.property).1⟩) +
      subsetMonomial (A ∩ T) (fun x => r ⟨x.val, (Finset.mem_inter.mp x.property).1⟩) := by
  ext v
  simp only [add_apply, subsetMonomial_apply, Finset.mem_inter]
  by_cases hvS : v ∈ S
  · have hvT : v ∉ T := Finset.disjoint_left.mp hST hvS
    by_cases hvA : v ∈ A <;> simp [hvS, hvT, hvA]
  · by_cases hvT : v ∈ T
    · by_cases hvA : v ∈ A <;> simp [hvS, hvT, hvA]
    · have hvA : v ∉ A := fun h => (Finset.mem_union.mp (hA h)).elim hvS hvT
      simp [hvS, hvT, hvA]

private theorem coeff_mul_of_disjoint_vars [CommSemiring K]
    {S T : Finset σ} {f g : MvPolynomial σ K} {mS mT : σ →₀ ℕ}
    (hST : Disjoint S T) (hf : f.vars ⊆ S) (hg : g.vars ⊆ T)
    (hmS : ∀ v ∉ S, mS v = 0) (hmT : ∀ v ∉ T, mT v = 0) :
    (f * g).coeff (mS + mT) = f.coeff mS * g.coeff mT := by
  classical
  conv_lhs => rw [← f.support_sum_monomial_coeff, ← g.support_sum_monomial_coeff]
  simp only [Finset.sum_mul, Finset.mul_sum, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  have huniq : ∀ m₁ ∈ f.support, ∀ m₂ ∈ g.support,
      m₁ + m₂ = mS + mT ↔ m₁ = mS ∧ m₂ = mT := by
    intro m₁ hm₁ m₂ hm₂
    refine ⟨fun hsum => ?_, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
    have h1eq : m₁ = mS := by
      ext v
      have hv := congrArg (fun d : σ →₀ ℕ => d v) hsum
      simp only [add_apply] at hv
      by_cases hvS : v ∈ S
      · have hvT : v ∉ T := Finset.disjoint_left.mp hST hvS
        have h20 := MvPolynomial.mem_support_notMem_vars_zero hm₂ fun h => hvT (hg h)
        have hT0 := hmT v hvT
        omega
      · have h10 := MvPolynomial.mem_support_notMem_vars_zero hm₁ fun h => hvS (hf h)
        have hS0 := hmS v hvS
        omega
    exact ⟨h1eq, add_left_cancel (h1eq ▸ hsum)⟩
  rw [Finset.sum_comm]
  have hsum :
      (∑ m₁ ∈ f.support, ∑ m₂ ∈ g.support,
        if mS + mT = m₁ + m₂ then f.coeff m₁ * g.coeff m₂ else 0) =
      ∑ m₁ ∈ f.support, ∑ m₂ ∈ g.support,
        if m₁ = mS ∧ m₂ = mT then f.coeff m₁ * g.coeff m₂ else 0 :=
    Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => by
      simp [eq_comm (a := mS + mT), huniq m₁ hm₁ m₂ hm₂]
  rw [hsum]
  by_cases hm1 : mS ∈ f.support
  · rw [Finset.sum_eq_single mS _ fun h => absurd hm1 h]
    · by_cases hm2 : mT ∈ g.support
      · rw [Finset.sum_eq_single mT _ fun h => absurd hm2 h]
        · simp
        · intro m₂ _ hne
          simp [hne]
      · rw [MvPolynomial.notMem_support_iff.mp hm2, mul_zero]
        refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
        have hne : m₂ ≠ mT := fun h => hm2 (h ▸ hm₂)
        simp [hne]
    · intro m₁ _ hne
      exact Finset.sum_eq_zero fun m₂ _ => by simp [hne]
  · rw [MvPolynomial.notMem_support_iff.mp hm1, zero_mul]
    refine Finset.sum_eq_zero fun m₁ hm₁ => Finset.sum_eq_zero fun m₂ _ => ?_
    have hne : m₁ ≠ mS := fun h => hm1 (h ▸ hm₁)
    simp [hne]

private theorem subsetMonomial_inter_eq_zero_of_notMem [DecidableEq σ] (A S : Finset σ)
    (r : (A ∩ S : Finset σ) → Bool) {v : σ} (hv : v ∉ S) :
    subsetMonomial (A ∩ S) r v = 0 := by
  rw [subsetMonomial_apply, dite_eq_right]
  intro h
  exact hv (Finset.mem_inter.mp h).2

/-- **Kronecker submatrix factorization on variable-disjoint products:** if `Disjoint S T`,
`A ⊆ S ∪ T`, `B ⊆ S ∪ T`, `f.vars ⊆ S`, and `g.vars ⊆ T`, then `razMatrix A B (f * g)` is a
submatrix of `razMatrix (A ∩ S) (B ∩ S) f ⊗ₖ razMatrix (A ∩ T) (B ∩ T) g`. -/
theorem razMatrix_mul_eq_submatrix_kronecker [CommSemiring K] [DecidableEq σ]
    {A B S T : Finset σ} {f g : MvPolynomial σ K}
    (hST : Disjoint S T) (hA : A ⊆ S ∪ T) (hB : B ⊆ S ∪ T)
    (hf : f.vars ⊆ S) (hg : g.vars ⊆ T) :
    razMatrix A B (f * g) =
      (razMatrix (A ∩ S) (B ∩ S) f ⊗ₖ razMatrix (A ∩ T) (B ∩ T) g).submatrix
        (fun r => (fun x => r ⟨x.val, (Finset.mem_inter.mp x.property).1⟩,
          fun x => r ⟨x.val, (Finset.mem_inter.mp x.property).1⟩))
        (fun c => (fun y => c ⟨y.val, (Finset.mem_inter.mp y.property).1⟩,
          fun y => c ⟨y.val, (Finset.mem_inter.mp y.property).1⟩)) := by
  ext r c
  simp only [razMatrix_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rw [subsetMonomial_eq_inter_add_inter hST hA r, subsetMonomial_eq_inter_add_inter hST hB c,
    add_add_add_comm]
  refine coeff_mul_of_disjoint_vars hST hf hg ?_ ?_
  · intro v hv
    simp [subsetMonomial_inter_eq_zero_of_notMem _ _ _ hv]
  · intro v hv
    simp [subsetMonomial_inter_eq_zero_of_notMem _ _ _ hv]

/-- **Kronecker rank multiplicativity on variable-disjoint products:** if `Disjoint S T`,
`f.vars ⊆ S`, and `g.vars ⊆ T`, then
`(razMatrix A B (f * g)).rank ≤
  (razMatrix (A ∩ S) (B ∩ S) f).rank * (razMatrix (A ∩ T) (B ∩ T) g).rank`. -/
theorem rank_razMatrix_mul_le [Field K] [DecidableEq σ]
    {A B S T : Finset σ} {f g : MvPolynomial σ K}
    (hST : Disjoint S T) (hf : f.vars ⊆ S) (hg : g.vars ⊆ T) :
    (razMatrix A B (f * g)).rank ≤
      (razMatrix (A ∩ S) (B ∩ S) f).rank * (razMatrix (A ∩ T) (B ∩ T) g).rank := by
  have hfg : (f * g).vars ⊆ S ∪ T :=
    (MvPolynomial.vars_mul f g).trans (Finset.union_subset_union hf hg)
  have h1 := rank_razMatrix_le_rank_inter_of_vars_subset (A := A) (B := B) hfg
  rw [razMatrix_mul_eq_submatrix_kronecker hST Finset.inter_subset_right
    Finset.inter_subset_right hf hg] at h1
  have h2 := h1.trans ((Matrix.rank_submatrix_le _ _ _).trans (Matrix.rank_kronecker_le _ _))
  have hAS : (A ∩ (S ∪ T)) ∩ S = A ∩ S := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left]
  have hBS : (B ∩ (S ∪ T)) ∩ S = B ∩ S := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left]
  have hAT : (A ∩ (S ∪ T)) ∩ T = A ∩ T := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
  have hBT : (B ∩ (S ∪ T)) ∩ T = B ∩ T := by
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right]
  rwa [hAS, hBS, hAT, hBT] at h2

/-- **Finite-product Kronecker rank bound:** for a finite family `f` whose variables lie in
pairwise-disjoint sets `U j`, the rank of `razMatrix A B (∏ j ∈ s, f j)` is at most the product
of the ranks of `razMatrix (A ∩ U j) (B ∩ U j) (f j)`. -/
theorem rank_razMatrix_prod_le [Field K] [DecidableEq σ] {ι : Type*}
    {A B : Finset σ} {s : Finset ι} {U : ι → Finset σ} {f : ι → MvPolynomial σ K}
    (hdisj : (s : Set ι).Pairwise fun i j => Disjoint (U i) (U j))
    (hf : ∀ j ∈ s, (f j).vars ⊆ U j) :
    (razMatrix A B (∏ j ∈ s, f j)).rank ≤
      ∏ j ∈ s, (razMatrix (A ∩ U j) (B ∩ U j) (f j)).rank := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty =>
    simpa using rank_razMatrix_le_of_vars_subset (A := A) (B := B) (U := ∅)
      (f := (1 : MvPolynomial σ K)) (by simp)
  | insert j₀ s hj₀ ih =>
    have hdisj_js : Disjoint (U j₀) (s.biUnion U) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
        fun h => hj₀ (h ▸ hj)
    have hdisj_s : (s : Set ι).Pairwise fun i j => Disjoint (U i) (U j) :=
      hdisj.mono (Finset.subset_insert j₀ s)
    have hfs : ∀ j ∈ s, (f j).vars ⊆ U j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hf_prod : (∏ j ∈ s, f j).vars ⊆ s.biUnion U :=
      (MvPolynomial.vars_prod f).trans <| Finset.biUnion_subset.mpr fun j hj =>
        (hfs j hj).trans (Finset.subset_biUnion_of_mem U hj)
    rw [Finset.prod_insert hj₀, Finset.prod_insert hj₀]
    refine (rank_razMatrix_mul_le hdisj_js (hf j₀ (Finset.mem_insert_self _ _)) hf_prod).trans
      (Nat.mul_le_mul_left _ ?_)
    refine (ih hdisj_s hfs).trans_eq ?_
    refine Finset.prod_congr rfl fun j hj => ?_
    have hUj : U j ⊆ s.biUnion U := Finset.subset_biUnion_of_mem U hj
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hUj,
      Finset.inter_assoc, Finset.inter_eq_right.mpr hUj]

private theorem card_inter_add_card_compl_inter {α : Type*} [Fintype α] [DecidableEq α]
    (A S : Finset α) : (A ∩ S).card + (Aᶜ ∩ S).card = S.card := by
  have h1 : A ∩ S = S ∩ A := Finset.inter_comm A S
  have h2 : Aᶜ ∩ S = S \ A := by
    rw [Finset.inter_comm, ← Finset.sdiff_eq_inter_compl]
  rw [h1, h2, add_comm]
  exact Finset.card_sdiff_add_card_inter S A

private theorem card_add_card_sdiff_univ {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) : S.card + (Finset.univ \ S).card = Fintype.card α := by
  rw [add_comm, ← Finset.card_univ]
  exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)

/-- **Unused-variable rank drop:** on any complementary partition `(A, Aᶜ)` of `Fin (2 * m)`, if
`f.vars ⊆ V` and `(Finset.univ \ V).card ≥ 2 * D`, then `(razMatrix A Aᶜ f).rank ≤ 2 ^ (m - D)`. -/
theorem rank_razMatrix_le_of_unused_card [Field K] {m D : ℕ}
    (A : Finset (Fin (2 * m))) {V : Finset (Fin (2 * m))}
    {f : MvPolynomial (Fin (2 * m)) K} (hf : f.vars ⊆ V)
    (hunused : 2 * D ≤ (Finset.univ \ V).card) :
    (razMatrix A Aᶜ f).rank ≤ 2 ^ (m - D) := by
  refine (rank_razMatrix_le_of_vars_subset hf).trans (Nat.pow_le_pow_right (by decide) ?_)
  have hpart := card_inter_add_card_compl_inter A V
  have huniv : V.card + (Finset.univ \ V).card = 2 * m := by
    simpa [Fintype.card_fin] using card_add_card_sdiff_univ V
  omega

/-- **Single-bucket imbalance rank drop:** on any complementary partition `(A, Aᶜ)` of
`Fin (2 * m)`, if `U : Fin r → Finset (Fin (2 * m))` are pairwise disjoint, `(f j).vars ⊆ U j`,
`h.vars ⊆ Finset.univ \ Finset.univ.biUnion U`, and some bucket `j₀` satisfies
`2 * min (A ∩ U j₀).card (Aᶜ ∩ U j₀).card + 2 * D ≤ (U j₀).card`, then
`(razMatrix A Aᶜ ((∏ j, f j) * h)).rank ≤ 2 ^ (m - D)`. -/
theorem rank_razMatrix_prod_le_of_unbalanced [Field K] {m r D : ℕ}
    (A : Finset (Fin (2 * m)))
    {U : Fin r → Finset (Fin (2 * m))}
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    {f : Fin r → MvPolynomial (Fin (2 * m)) K} {h : MvPolynomial (Fin (2 * m)) K}
    (hf : ∀ j, (f j).vars ⊆ U j)
    (hh : h.vars ⊆ Finset.univ \ Finset.univ.biUnion U)
    {j₀ : Fin r}
    (hunbal : 2 * min (A ∩ U j₀).card (Aᶜ ∩ U j₀).card + 2 * D ≤ (U j₀).card) :
    (razMatrix A Aᶜ ((∏ j : Fin r, f j) * h)).rank ≤ 2 ^ (m - D) := by
  set S := Finset.univ.biUnion U
  set T := Finset.univ \ S
  have hfS : (∏ j : Fin r, f j).vars ⊆ S :=
    (MvPolynomial.vars_prod f).trans <| Finset.biUnion_subset.mpr fun j _ =>
      (hf j).trans (Finset.subset_biUnion_of_mem U (Finset.mem_univ j))
  have hmul := rank_razMatrix_mul_le (A := A) (B := Aᶜ)
    (disjoint_sdiff_self_right : Disjoint S T) hfS hh
  have hprod : (razMatrix (A ∩ S) (Aᶜ ∩ S) (∏ j : Fin r, f j)).rank ≤
      2 ^ (∑ j : Fin r, min (A ∩ U j).card (Aᶜ ∩ U j).card) := by
    refine (rank_razMatrix_prod_le (fun i _ j _ hij => hdisj hij) fun j _ => hf j).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun j _ => ?_
    have hUj : U j ⊆ S := Finset.subset_biUnion_of_mem U (Finset.mem_univ j)
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hUj,
      Finset.inter_assoc, Finset.inter_eq_right.mpr hUj]
    exact rank_razMatrix_le_two_pow_min _ _ _
  have hrank : (razMatrix A Aᶜ ((∏ j : Fin r, f j) * h)).rank ≤
      2 ^ ((∑ j : Fin r, min (A ∩ U j).card (Aᶜ ∩ U j).card) +
        min (A ∩ T).card (Aᶜ ∩ T).card) := by
    rw [pow_add]
    exact hmul.trans (Nat.mul_le_mul hprod (rank_razMatrix_le_two_pow_min _ _ _))
  refine hrank.trans (Nat.pow_le_pow_right (by decide) ?_)
  have hcard_S : S.card = ∑ j : Fin r, (U j).card :=
    Finset.card_biUnion fun i _ j _ hij => hdisj hij
  have hcard_tot : (∑ j : Fin r, (U j).card) + T.card = 2 * m := by
    rw [← hcard_S]
    simpa [T, Fintype.card_fin] using card_add_card_sdiff_univ S
  have hmin_le : ∀ W : Finset (Fin (2 * m)), 2 * min (A ∩ W).card (Aᶜ ∩ W).card ≤ W.card := by
    intro W
    have hsum := card_inter_add_card_compl_inter A W
    omega
  have hsum_erase : 2 * ∑ j ∈ Finset.univ.erase j₀, min (A ∩ U j).card (Aᶜ ∩ U j).card ≤
      ∑ j ∈ Finset.univ.erase j₀, (U j).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hmin_le (U j)
  have hsplit_min := Finset.add_sum_erase Finset.univ
    (fun j => min (A ∩ U j).card (Aᶜ ∩ U j).card) (Finset.mem_univ j₀)
  have hsplit_U := Finset.add_sum_erase Finset.univ (fun j => (U j).card) (Finset.mem_univ j₀)
  have hT_le := hmin_le T
  omega

end RazMatrix

/-! ### Section 2: Exact Full Rank `2 ^ m` on Paired Bilinear Products -/

section PairedProduct

/-- Canonical paired bilinear product `∏ t : Fin m, (1 + C sgn * X (e (.inl t)) * X (e (.inr t)))`
whose multilinear partition matrix between `image (e ∘ inl)` and `image (e ∘ inr)` has full rank
`2 ^ m` over any field whenever `sgn ≠ 0`. -/
@[expose] noncomputable def pairedProdPoly (K : Type*) [CommSemiring K] {m : ℕ} (sgn : K)
    (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) : MvPolynomial (Fin (2 * m)) K :=
  ∏ t : Fin m, (1 + C sgn * X (e (.inl t)) * X (e (.inr t)))

private noncomputable def imageEquiv {α β : Type*} [Fintype α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) : α ≃ (Finset.univ.image g : Finset β) :=
  (Equiv.ofInjective g hg).trans <| Equiv.subtypeEquivRight fun y => by
    simp [Set.mem_range]

private theorem imageEquiv_symm_val {α β : Type*} [Fintype α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (a : α)
    (h : g a ∈ Finset.univ.image g) :
    (imageEquiv hg).symm ⟨g a, h⟩ = a := by
  have hsub : (⟨g a, h⟩ : (Finset.univ.image g : Finset β)) = imageEquiv hg a := Subtype.ext rfl
  rw [hsub, Equiv.symm_apply_apply]

private theorem subsetMonomial_imageEquiv_add_apply {α β : Type*} [Fintype α] [DecidableEq β]
    {g₁ g₂ : α → β} (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hdisj : Disjoint (Finset.univ.image g₁) (Finset.univ.image g₂))
    (u₁ u₂ : α → Bool) (a : α) :
    (subsetMonomial (Finset.univ.image g₁)
        (Equiv.arrowCongr (imageEquiv hg₁) (Equiv.refl Bool) u₁) +
      subsetMonomial (Finset.univ.image g₂)
        (Equiv.arrowCongr (imageEquiv hg₂) (Equiv.refl Bool) u₂)) (g₁ a) =
      if u₁ a then 1 else 0 := by
  have h1 : g₁ a ∈ Finset.univ.image g₁ := Finset.mem_image_of_mem _ (Finset.mem_univ a)
  have h2 : g₁ a ∉ Finset.univ.image g₂ := Finset.disjoint_left.mp hdisj h1
  have hrw : ∀ h : g₁ a ∈ Finset.univ.image g₁,
      Equiv.arrowCongr (imageEquiv hg₁) (Equiv.refl Bool) u₁ ⟨g₁ a, h⟩ = u₁ a :=
    fun h => congrArg u₁ (imageEquiv_symm_val hg₁ a h)
  simp only [add_apply, subsetMonomial_apply, h1, h2, ↓reduceDIte, hrw, add_zero]

private theorem single_add_subsetMonomial_insert_apply {α β : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq β] {g₁ g₂ : α → β} (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hdisj : Disjoint (Finset.univ.image g₁) (Finset.univ.image g₂))
    {t₀ : α} {S : Finset α} (ht₀ : t₀ ∉ S) (t : α) :
    ((Finsupp.single (g₁ t₀) 1 + Finsupp.single (g₂ t₀) 1 +
      (subsetMonomial (Finset.univ.image g₁)
          (Equiv.arrowCongr (imageEquiv hg₁) (Equiv.refl Bool) fun x => decide (x ∈ S)) +
        subsetMonomial (Finset.univ.image g₂)
          (Equiv.arrowCongr (imageEquiv hg₂) (Equiv.refl Bool) fun x => decide (x ∈ S))) :
      β →₀ ℕ) (g₁ t)) =
      (subsetMonomial (Finset.univ.image g₁)
          (Equiv.arrowCongr (imageEquiv hg₁) (Equiv.refl Bool) fun x =>
            decide (x ∈ insert t₀ S)) +
        subsetMonomial (Finset.univ.image g₂)
          (Equiv.arrowCongr (imageEquiv hg₂) (Equiv.refl Bool) fun x =>
            decide (x ∈ insert t₀ S))) (g₁ t) := by
  have hne₂ : g₂ t₀ ≠ g₁ t := fun h =>
    Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ (Finset.mem_univ t))
      (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ t₀))
  rw [add_apply, add_apply,
    subsetMonomial_imageEquiv_add_apply hg₁ hg₂ hdisj,
    subsetMonomial_imageEquiv_add_apply hg₁ hg₂ hdisj]
  simp only [Finsupp.single_apply, hne₂.symm, ↓reduceIte, add_zero]
  by_cases h : t₀ = t
  · subst h
    simp [ht₀]
  · have he : g₁ t₀ ≠ g₁ t := fun h' => h (hg₁ h')
    simp [he.symm, Ne.symm h]

private theorem fun_eq_of_subsetMonomial_add_eq {α β : Type*} [Fintype α] [DecidableEq β]
    {g₁ g₂ : α → β} (hg₁ : Function.Injective g₁) (hg₂ : Function.Injective g₂)
    (hdisj : Disjoint (Finset.univ.image g₁) (Finset.univ.image g₂))
    {u₁ u₂ v₁ v₂ : α → Bool}
    (heq : subsetMonomial (Finset.univ.image g₁)
        (Equiv.arrowCongr (imageEquiv hg₁) (Equiv.refl Bool) u₁) +
      subsetMonomial (Finset.univ.image g₂)
        (Equiv.arrowCongr (imageEquiv hg₂) (Equiv.refl Bool) u₂) =
      subsetMonomial (Finset.univ.image g₁)
        (Equiv.arrowCongr (imageEquiv hg₁) (Equiv.refl Bool) v₁) +
      subsetMonomial (Finset.univ.image g₂)
        (Equiv.arrowCongr (imageEquiv hg₂) (Equiv.refl Bool) v₂)) :
    u₁ = v₁ := by
  funext a
  have hv := congrArg (fun d : β →₀ ℕ => d (g₁ a)) heq
  rw [subsetMonomial_imageEquiv_add_apply hg₁ hg₂ hdisj,
    subsetMonomial_imageEquiv_add_apply hg₁ hg₂ hdisj] at hv
  cases hu : u₁ a <;> cases hv' : v₁ a <;> simp_all

private theorem pairedProdPoly_disjoint_images {m : ℕ} (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) :
    Disjoint (Finset.univ.image fun t : Fin m => e (.inl t))
      (Finset.univ.image fun t : Fin m => e (.inr t)) := by
  rw [Finset.disjoint_left]
  intro v hvA hvB
  obtain ⟨t₁, -, rfl⟩ := Finset.mem_image.mp hvA
  obtain ⟨t₂, -, heq⟩ := Finset.mem_image.mp hvB
  exact Sum.inl_ne_inr (e.injective heq.symm)

private theorem prod_paired_monomial {K : Type*} [CommSemiring K] {m : ℕ} (sgn : K)
    (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    (hinjL : Function.Injective fun t : Fin m => e (.inl t))
    (hinjR : Function.Injective fun t : Fin m => e (.inr t))
    (S : Finset (Fin m)) :
    let A := Finset.univ.image fun t : Fin m => e (.inl t)
    let B := Finset.univ.image fun t : Fin m => e (.inr t)
    let rowEq := Equiv.arrowCongr (imageEquiv hinjL) (Equiv.refl Bool)
    let colEq := Equiv.arrowCongr (imageEquiv hinjR) (Equiv.refl Bool)
    (∏ t ∈ S, (C sgn * X (e (.inl t)) * X (e (.inr t)) : MvPolynomial (Fin (2 * m)) K)) =
      monomial (subsetMonomial A (rowEq fun t => decide (t ∈ S)) +
        subsetMonomial B (colEq fun t => decide (t ∈ S))) (sgn ^ S.card) := by
  intro A B rowEq colEq
  have hdisj := pairedProdPoly_disjoint_images e
  induction S using Finset.induction_on with
  | empty =>
    have h0 : subsetMonomial A (rowEq fun _ => false) +
        subsetMonomial B (colEq fun _ => false) = 0 := by
      ext v
      simp only [add_apply, zero_apply, subsetMonomial_apply]
      by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
        simp [hvA, hvB, rowEq, colEq, Equiv.arrowCongr_apply]
    simp [h0]
  | insert t₀ S ht₀ ih =>
    rw [Finset.prod_insert ht₀, ih, Finset.card_insert_of_notMem ht₀, pow_succ',
      mul_assoc (C sgn), MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, one_mul,
      C_mul_monomial, mul_one, monomial_mul_monomial]
    refine congrArg (fun d => monomial d (sgn * sgn ^ S.card)) ?_
    ext v
    obtain ⟨s, rfl⟩ := e.surjective v
    cases s with
    | inl t => exact single_add_subsetMonomial_insert_apply hinjL hinjR hdisj ht₀ t
    | inr t =>
      have h := single_add_subsetMonomial_insert_apply hinjR hinjL hdisj.symm ht₀ t
      rw [add_comm (Finsupp.single (e (.inl t₀)) 1), add_comm (subsetMonomial A _),
        add_comm (subsetMonomial A _)]
      exact h

private theorem pairedProdPoly_eq_sum_monomial {K : Type*} [CommSemiring K] {m : ℕ} (sgn : K)
    (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    (hinjL : Function.Injective fun t : Fin m => e (.inl t))
    (hinjR : Function.Injective fun t : Fin m => e (.inr t)) :
    let A := Finset.univ.image fun t : Fin m => e (.inl t)
    let B := Finset.univ.image fun t : Fin m => e (.inr t)
    let rowEq := Equiv.arrowCongr (imageEquiv hinjL) (Equiv.refl Bool)
    let colEq := Equiv.arrowCongr (imageEquiv hinjR) (Equiv.refl Bool)
    pairedProdPoly K sgn e =
      ∑ u : Fin m → Bool, monomial
        (subsetMonomial A (rowEq u) + subsetMonomial B (colEq u))
        (sgn ^ (Finset.univ.filter fun t => u t).card) := by
  intro A B rowEq colEq
  have hcomm : pairedProdPoly K sgn e =
      ∏ t : Fin m, (C sgn * X (e (.inl t)) * X (e (.inr t)) + 1) :=
    Finset.prod_congr rfl fun _ _ => add_comm _ _
  rw [hcomm, Finset.prod_add]
  refine Finset.sum_bij (fun (S : Finset (Fin m)) _ => fun t : Fin m => decide (t ∈ S))
    (fun _ _ => Finset.mem_univ _)
    (fun S₁ _ S₂ _ h => by
      ext t
      simpa using congrFun h t)
    (fun u _ => ⟨Finset.univ.filter fun t => u t,
      Finset.mem_powerset.mpr (Finset.subset_univ _), funext fun t => by simp⟩)
    fun S _ => ?_
  simp only [Finset.prod_const_one, mul_one]
  have hcard : (Finset.univ.filter fun t => decide (t ∈ S) = true).card = S.card := by
    congr 1
    ext t
    simp
  rw [hcard]
  exact prod_paired_monomial sgn e hinjL hinjR S

private theorem razMatrix_pairedProdPoly_submatrix {K : Type*} [CommSemiring K] {m : ℕ} (sgn : K)
    (e : Fin m ⊕ Fin m ≃ Fin (2 * m))
    (hinjL : Function.Injective fun t : Fin m => e (.inl t))
    (hinjR : Function.Injective fun t : Fin m => e (.inr t)) :
    let A := Finset.univ.image fun t : Fin m => e (.inl t)
    let B := Finset.univ.image fun t : Fin m => e (.inr t)
    let rowEq := Equiv.arrowCongr (imageEquiv hinjL) (Equiv.refl Bool)
    let colEq := Equiv.arrowCongr (imageEquiv hinjR) (Equiv.refl Bool)
    (razMatrix A B (pairedProdPoly K sgn e)).submatrix rowEq colEq =
      Matrix.diagonal fun u : Fin m → Bool =>
        sgn ^ (Finset.univ.filter fun t => u t).card := by
  intro A B rowEq colEq
  have hdisj := pairedProdPoly_disjoint_images e
  have hexpand := pairedProdPoly_eq_sum_monomial sgn e hinjL hinjR
  dsimp only at hexpand
  dsimp only [A, B, rowEq, colEq]
  ext u₁ u₂
  simp only [Matrix.submatrix_apply, razMatrix_apply, hexpand, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, Matrix.diagonal_apply]
  have hinj_mon : ∀ w : Fin m → Bool,
      subsetMonomial A (rowEq w) + subsetMonomial B (colEq w) =
        subsetMonomial A (rowEq u₁) + subsetMonomial B (colEq u₂) ↔
        w = u₁ ∧ w = u₂ := fun w =>
    ⟨fun heq => ⟨fun_eq_of_subsetMonomial_add_eq hinjL hinjR hdisj heq,
      fun_eq_of_subsetMonomial_add_eq hinjR hinjL hdisj.symm (by
        rw [add_comm (subsetMonomial B _), add_comm (subsetMonomial B _)]
        exact heq)⟩,
      fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  by_cases h12 : u₁ = u₂
  · subst h12
    rw [Finset.sum_eq_single u₁]
    · simp
    · intro w _ hwne
      rw [ite_eq_right]
      exact fun h => hwne ((hinj_mon w).mp h.symm).1
    · intro hnot
      exact absurd (Finset.mem_univ u₁) hnot
  · rw [ite_eq_right h12, Finset.sum_eq_zero]
    intro w _
    rw [ite_eq_right]
    intro h
    obtain ⟨rfl, hw2⟩ := (hinj_mon w).mp h.symm
    exact h12 hw2

/-- Over every field `K`, if `sgn ≠ 0` (in particular `sgn = 1` or `sgn = -1`), then
`pairedProdPoly` has exact full rank `2 ^ m` under the `m + m` partition induced by `e`. -/
theorem rank_razMatrix_pairedProdPoly {K : Type*} [Field K] {m : ℕ} {sgn : K}
    (hsgn : sgn ≠ 0) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) :
    let A := Finset.univ.image fun t : Fin m => e (.inl t)
    let B := Finset.univ.image fun t : Fin m => e (.inr t)
    (razMatrix A B (pairedProdPoly K sgn e)).rank = 2 ^ m := by
  intro A B
  have hinjL : Function.Injective (fun t : Fin m => e (.inl t)) :=
    fun _ _ h => Sum.inl.inj (e.injective h)
  have hinjR : Function.Injective (fun t : Fin m => e (.inr t)) :=
    fun _ _ h => Sum.inr.inj (e.injective h)
  let rowEq := Equiv.arrowCongr (imageEquiv hinjL) (Equiv.refl Bool)
  let colEq := Equiv.arrowCongr (imageEquiv hinjR) (Equiv.refl Bool)
  let D : Matrix (Fin m → Bool) (Fin m → Bool) K :=
    (razMatrix A B (pairedProdPoly K sgn e)).submatrix rowEq colEq
  have hD_diag : D = Matrix.diagonal fun u : Fin m → Bool =>
      sgn ^ (Finset.univ.filter fun t => u t).card :=
    razMatrix_pairedProdPoly_submatrix sgn e hinjL hinjR
  let Dinv : Matrix (Fin m → Bool) (Fin m → Bool) K :=
    Matrix.diagonal fun u : Fin m → Bool => (sgn ^ (Finset.univ.filter fun t => u t).card)⁻¹
  have hD_inv : D * Dinv = 1 := by
    rw [hD_diag, Matrix.diagonal_mul_diagonal]
    ext u₁ u₂
    by_cases h : u₁ = u₂
    · subst h
      simp [Matrix.diagonal_apply_eq, mul_inv_cancel₀ (pow_ne_zero _ hsgn)]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hD_rank : D.rank = 2 ^ m := by
    refine le_antisymm ((Matrix.rank_le_card_height D).trans_eq (by simp)) ?_
    have h1 : (1 : Matrix (Fin m → Bool) (Fin m → Bool) K).rank ≤ D.rank := by
      rw [← hD_inv]
      exact Matrix.rank_mul_le_left D Dinv
    simpa using h1
  have hsub : razMatrix A B (pairedProdPoly K sgn e) = D.submatrix rowEq.symm colEq.symm := by
    ext r c
    simp [D]
  have hle1 : (razMatrix A B (pairedProdPoly K sgn e)).rank ≤ D.rank := by
    rw [hsub]
    exact Matrix.rank_submatrix_le _ _ _
  have hle2 : D.rank ≤ (razMatrix A B (pairedProdPoly K sgn e)).rank :=
    Matrix.rank_submatrix_le _ _ _
  omega

end PairedProduct

/-! ### Section 3: Central Binomial Anti-Concentration and Simultaneous Bucket Pigeonhole -/

section Pigeonhole

/-- At most `2 * D` cardinalities `y ≤ u` satisfy `u < 2 * min y (u - y) + 2 * D`. -/
private theorem card_filter_balanced_le (u D : ℕ) :
    ((Finset.range (u + 1)).filter fun y => u < 2 * min y (u - y) + 2 * D).card ≤ 2 * D := by
  set lo := (u + 2 - 2 * D) / 2
  have hsub : ((Finset.range (u + 1)).filter fun y => u < 2 * min y (u - y) + 2 * D) ⊆
      Finset.Ico lo (lo + 2 * D) := by
    intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    rw [Finset.mem_Ico]
    have h1 : u < 2 * y + 2 * D := lt_of_lt_of_le hy.2 (by omega)
    have h2 : u < 2 * (u - y) + 2 * D := lt_of_lt_of_le hy.2 (by omega)
    omega
  exact (Finset.card_le_card hsub).trans_eq (by simp)

/-- Upper bound on the number of balanced partitions failing to `D`-unbalance any bucket in `U`. -/
private theorem card_bad_partitions_le {m r D : ℕ}
    (U : Fin r → Finset (Fin (2 * m))) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter fun A =>
        ∀ j : Fin r, (U j).card < 2 * min (A ∩ U j).card (Aᶜ ∩ U j).card + 2 * D).card ≤
      (2 * D) ^ r * (∏ j : Fin r, (U j).card.choose ((U j).card / 2)) *
        2 ^ (Finset.univ \ Finset.univ.biUnion U).card := by
  set bad := (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter fun A =>
    ∀ j : Fin r, (U j).card < 2 * min (A ∩ U j).card (Aᶜ ∩ U j).card + 2 * D
  set U_rest : Finset (Fin (2 * m)) := Finset.univ \ Finset.univ.biUnion U
  let bucketChoices (j : Fin r) : Finset (Finset (Fin (2 * m))) :=
    ((Finset.range ((U j).card + 1)).filter
      fun y => (U j).card < 2 * min y ((U j).card - y) + 2 * D).biUnion
      fun y => Finset.powersetCard y (U j)
  let target : Finset ((∀ j : Fin r, Finset (Fin (2 * m))) × Finset (Fin (2 * m))) :=
    (Fintype.piFinset bucketChoices) ×ˢ U_rest.powerset
  let φ : Finset (Fin (2 * m)) → (∀ j : Fin r, Finset (Fin (2 * m))) × Finset (Fin (2 * m)) :=
    fun A => (fun j => A ∩ U j, A ∩ U_rest)
  have hmaps : ∀ A ∈ bad, φ A ∈ target := by
    intro A hA
    have hAbad := (Finset.mem_filter.mp hA).2
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨(A ∩ U j).card, ?_,
        Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)), ?_⟩
      have hcomp : (Aᶜ ∩ U j).card = (U j).card - (A ∩ U j).card := by
        have hsum := card_inter_add_card_compl_inter A (U j)
        omega
      rw [← hcomp]
      exact hAbad j
    · exact Finset.mem_powerset.mpr Finset.inter_subset_right
  have hinj : Set.InjOn φ (bad : Set (Finset (Fin (2 * m)))) := by
    intro A₁ _ A₂ _ heq
    have h1 := Prod.mk.inj heq
    ext x
    have hmem : ∀ (A S : Finset (Fin (2 * m))), x ∈ S → (x ∈ A ↔ x ∈ A ∩ S) := fun A S hx =>
      ⟨fun h => Finset.mem_inter.mpr ⟨h, hx⟩, fun h => (Finset.mem_inter.mp h).1⟩
    by_cases hx : x ∈ Finset.univ.biUnion U
    · obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
      rw [hmem A₁ (U j) hxj, hmem A₂ (U j) hxj, congrFun h1.1 j]
    · have hxr : x ∈ U_rest := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hmem A₁ U_rest hxr, hmem A₂ U_rest hxr, h1.2]
  have hbucket_le : ∀ j : Fin r,
      (bucketChoices j).card ≤ 2 * D * ((U j).card.choose ((U j).card / 2)) := by
    intro j
    let Ij := (Finset.range ((U j).card + 1)).filter
      fun y => (U j).card < 2 * min y ((U j).card - y) + 2 * D
    calc (bucketChoices j).card
        ≤ ∑ y ∈ Ij, (Finset.powersetCard y (U j)).card := Finset.card_biUnion_le
      _ = ∑ y ∈ Ij, (U j).card.choose y := by simp
      _ ≤ ∑ _y ∈ Ij, (U j).card.choose ((U j).card / 2) :=
          Finset.sum_le_sum fun y _ => Nat.choose_le_middle y (U j).card
      _ = Ij.card * ((U j).card.choose ((U j).card / 2)) := by simp
      _ ≤ 2 * D * ((U j).card.choose ((U j).card / 2)) :=
          Nat.mul_le_mul_right _ (card_filter_balanced_le (U j).card D)
  refine (Finset.card_le_card_of_injOn φ hmaps hinj).trans ?_
  rw [Finset.card_product, Fintype.card_piFinset, Finset.card_powerset]
  refine Nat.mul_le_mul_right _ ?_
  calc (∏ j : Fin r, (bucketChoices j).card)
      ≤ ∏ j : Fin r, (2 * D * ((U j).card.choose ((U j).card / 2))) :=
        Finset.prod_le_prod fun j _ => hbucket_le j
    _ = (2 * D) ^ r * ∏ j : Fin r, (U j).card.choose ((U j).card / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Squared-cardinality bound for the set of balanced partitions `A ∈ powersetCard m univ` failing
to `D`-unbalance any of `r` disjoint buckets `U j` of size `≥ L`:
`bad.card ^ 2 * L ^ r ≤ (2 * D) ^ (2 * r) * 2 ^ (4 * m)`. -/
private theorem card_bad_partitions_sq_mul_le {m r L D : ℕ}
    {U : Fin r → Finset (Fin (2 * m))}
    (hdisj : Pairwise fun i j => Disjoint (U i) (U j))
    (hcard : ∀ j, L ≤ (U j).card) :
    (((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter fun A =>
        ∀ j : Fin r, (U j).card < 2 * min (A ∩ U j).card (Aᶜ ∩ U j).card + 2 * D).card) ^ 2 *
      L ^ r ≤ (2 * D) ^ (2 * r) * 2 ^ (4 * m) := by
  set U_rest : Finset (Fin (2 * m)) := Finset.univ \ Finset.univ.biUnion U
  have hbad_le := card_bad_partitions_le (D := D) U
  have hcard_tot : (∑ j : Fin r, (U j).card) + U_rest.card = 2 * m := by
    rw [← Finset.card_biUnion fun i _ j _ hij => hdisj hij]
    simpa [U_rest, Fintype.card_fin] using card_add_card_sdiff_univ (Finset.univ.biUnion U)
  have hprod_combine :
      (∏ j : Fin r, (U j).card.choose ((U j).card / 2)) ^ 2 * (∏ j : Fin r, (U j).card) ≤
        2 ^ (2 * ∑ j : Fin r, (U j).card) := by
    calc (∏ j : Fin r, (U j).card.choose ((U j).card / 2)) ^ 2 * (∏ j : Fin r, (U j).card)
        = ∏ j : Fin r, (((U j).card.choose ((U j).card / 2)) ^ 2 * (U j).card) := by
          rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      _ ≤ ∏ j : Fin r, 2 ^ (2 * (U j).card) := by
          refine Finset.prod_le_prod fun j _ => ?_
          calc ((U j).card.choose ((U j).card / 2)) ^ 2 * (U j).card
              ≤ ((U j).card.choose ((U j).card / 2)) ^ 2 * ((U j).card + 1) :=
                Nat.mul_le_mul_left _ (Nat.le_succ _)
            _ ≤ 4 ^ (U j).card := Cslib.choose_half_sq_mul_le (U j).card
            _ = 2 ^ (2 * (U j).card) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      _ = 2 ^ (∑ j : Fin r, 2 * (U j).card) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = 2 ^ (2 * ∑ j : Fin r, (U j).card) := by rw [← Finset.mul_sum]
  calc _ ≤ ((2 * D) ^ r * (∏ j : Fin r, (U j).card.choose ((U j).card / 2)) * 2 ^ U_rest.card) ^ 2 *
          (∏ j : Fin r, (U j).card) := by
        refine Nat.mul_le_mul (Nat.pow_le_pow_left hbad_le 2) ?_
        calc L ^ r = ∏ _j : Fin r, L := by simp
          _ ≤ ∏ j : Fin r, (U j).card := Finset.prod_le_prod fun j _ => hcard j
    _ = (2 * D) ^ (2 * r) *
          ((∏ j : Fin r, (U j).card.choose ((U j).card / 2)) ^ 2 * (∏ j : Fin r, (U j).card)) *
          2 ^ (2 * U_rest.card) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        ring
    _ ≤ (2 * D) ^ (2 * r) * 2 ^ (2 * ∑ j : Fin r, (U j).card) * 2 ^ (2 * U_rest.card) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprod_combine)
    _ = (2 * D) ^ (2 * r) * 2 ^ (4 * m) := by
        rw [mul_assoc, ← pow_add]
        congr 2
        omega

/-- Each family of `r` disjoint buckets of size `≥ 2 ^ (4 * r)` is left `2 ^ r`-balanced by
strictly fewer than `2 ^ (-(r ^ 2 / 4))` of all balanced partitions of `Fin (2 * m)`. -/
private theorem card_bad_mul_two_pow_lt_choose {r m : ℕ} (hr : 10 ≤ r)
    (hm_pos : 0 < m) (hm : m ≤ 2 ^ (6 * r))
    {U : Fin r → Finset (Fin (2 * m))}
    (hdisj : Pairwise fun j₁ j₂ => Disjoint (U j₁) (U j₂))
    (hcard : ∀ j, 2 ^ (4 * r) ≤ (U j).card) :
    ((Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter fun A =>
        ∀ j : Fin r, (U j).card < 2 * min (A ∩ U j).card (Aᶜ ∩ U j).card + 2 * 2 ^ r).card *
      2 ^ (r ^ 2 / 4) < (2 * m).choose m := by
  set bad := (Finset.powersetCard m (Finset.univ : Finset (Fin (2 * m)))).filter fun A =>
    ∀ j : Fin r, (U j).card < 2 * min (A ∩ U j).card (Aᶜ ∩ U j).card + 2 * 2 ^ r
  have hchoose_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hsq_bad : bad.card ^ 2 * (2 ^ (4 * r)) ^ r ≤ (2 * 2 ^ r) ^ (2 * r) * 2 ^ (4 * m) :=
    card_bad_partitions_sq_mul_le (L := 2 ^ (4 * r)) (D := 2 ^ r) hdisj hcard
  have h2m_central : 2 ^ (2 * m) ≤ 2 ^ (6 * r + 1) * (2 * m).choose m := by
    calc 2 ^ (2 * m) = 4 ^ m := by
          rw [pow_mul]
          rfl
      _ ≤ 2 * m * m.centralBinom :=
          Nat.four_pow_le_two_mul_self_mul_centralBinom m hm_pos
      _ ≤ 2 * 2 ^ (6 * r) * m.centralBinom :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm)
      _ = 2 ^ (6 * r + 1) * (2 * m).choose m := by
          rw [Nat.centralBinom_eq_two_mul_choose, pow_succ']
  have h4m_le : 2 ^ (4 * m) ≤ 2 ^ (12 * r + 2) * ((2 * m).choose m) ^ 2 := by
    calc 2 ^ (4 * m) = (2 ^ (2 * m)) ^ 2 := by
          rw [← pow_mul]
          ring_nf
      _ ≤ (2 ^ (6 * r + 1) * (2 * m).choose m) ^ 2 := Nat.pow_le_pow_left h2m_central 2
      _ = 2 ^ (12 * r + 2) * ((2 * m).choose m) ^ 2 := by
          rw [mul_pow, ← pow_mul]
          ring_nf
  have hLr : (2 ^ (4 * r)) ^ r = 2 ^ (4 * r ^ 2) := by
    rw [← pow_mul]
    ring_nf
  have h2Dr : (2 * 2 ^ r) ^ (2 * r) = 2 ^ (2 * r ^ 2 + 2 * r) := by
    rw [show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ'], ← pow_mul]
    ring_nf
  let E := 2 * r ^ 2 + 2 * r + (12 * r + 2) + 2 * (r ^ 2 / 4)
  have hr10 : 10 * r ≤ r ^ 2 := by nlinarith
  have hr100 : 100 ≤ r ^ 2 := by nlinarith
  have hE_lt : E < 4 * r ^ 2 := by
    dsimp only [E]
    omega
  have hpow_lt : 2 ^ E < 2 ^ (4 * r ^ 2) := Nat.pow_lt_pow_right (by decide) hE_lt
  have hsq_lt : (bad.card * 2 ^ (r ^ 2 / 4)) ^ 2 * 2 ^ (4 * r ^ 2) <
      ((2 * m).choose m) ^ 2 * 2 ^ (4 * r ^ 2) := by
    calc (bad.card * 2 ^ (r ^ 2 / 4)) ^ 2 * 2 ^ (4 * r ^ 2)
        = (bad.card ^ 2 * (2 ^ (4 * r)) ^ r) * 2 ^ (2 * (r ^ 2 / 4)) := by
          rw [hLr, mul_pow, ← pow_mul]
          ring
      _ ≤ ((2 * 2 ^ r) ^ (2 * r) * 2 ^ (4 * m)) * 2 ^ (2 * (r ^ 2 / 4)) :=
          Nat.mul_le_mul_right _ hsq_bad
      _ ≤ (2 ^ (2 * r ^ 2 + 2 * r) * (2 ^ (12 * r + 2) * ((2 * m).choose m) ^ 2)) *
            2 ^ (2 * (r ^ 2 / 4)) := by
          rw [h2Dr]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4m_le)
      _ = ((2 * m).choose m) ^ 2 * 2 ^ E := by
          simp only [E, pow_add]
          ring
      _ < ((2 * m).choose m) ^ 2 * 2 ^ (4 * r ^ 2) :=
          Nat.mul_lt_mul_of_pos_left hpow_lt (by positivity)
  have hsq_lt' := Nat.lt_of_mul_lt_mul_right hsq_lt
  nlinarith

/-- **Simultaneous Multi-Bucket Balanced-Partition Theorem:**
Let `10 ≤ r` and `m ≤ 2 ^ (6 * r)`. Given `S ≤ 2 ^ (r ^ 2 / 4)` families
`U : Fin S → Fin r → Finset (Fin (2 * m))`, each consisting of `r` pairwise disjoint buckets of
size at least `2 ^ (4 * r)`, there exists a balanced subset `A : Finset (Fin (2 * m))` with
`A.card = m` such that every family `i : Fin S` has at least one bucket `j : Fin r` with
`2 * min (A ∩ U i j).card (Aᶜ ∩ U i j).card + 2 * 2 ^ r ≤ (U i j).card`. -/
theorem exists_balanced_partition_unbalanced_on_families {r m S : ℕ} (hr : 10 ≤ r)
    (hm : m ≤ 2 ^ (6 * r)) (hS : S ≤ 2 ^ (r ^ 2 / 4))
    (U : Fin S → Fin r → Finset (Fin (2 * m)))
    (hdisj : ∀ i, Pairwise fun j₁ j₂ => Disjoint (U i j₁) (U i j₂))
    (hcard : ∀ i j, 2 ^ (4 * r) ≤ (U i j).card) :
    ∃ A : Finset (Fin (2 * m)), A.card = m ∧
      ∀ i : Fin S, ∃ j : Fin r,
        2 * min (A ∩ U i j).card (Aᶜ ∩ U i j).card + 2 * 2 ^ r ≤ (U i j).card := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · refine ⟨∅, rfl, fun i => ?_⟩
    have h0 : (U i ⟨0, by omega⟩).card = 0 := by
      simpa using Finset.card_le_univ (U i ⟨0, by omega⟩)
    have hpos : 0 < 2 ^ (4 * r) := by positivity
    have hle := hcard i ⟨0, by omega⟩
    omega
  let allParts : Finset (Finset (Fin (2 * m))) := Finset.powersetCard m Finset.univ
  have hall_card : allParts.card = (2 * m).choose m := by
    simp [allParts]
  have hchoose_pos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  let bad (i : Fin S) : Finset (Finset (Fin (2 * m))) :=
    allParts.filter fun A =>
      ∀ j : Fin r, (U i j).card < 2 * min (A ∩ U i j).card (Aᶜ ∩ U i j).card + 2 * 2 ^ r
  have hunion_lt : (Finset.univ.biUnion bad).card < allParts.card := by
    rw [hall_card]
    refine (Finset.card_biUnion_le).trans_lt ?_
    rcases Nat.eq_zero_or_pos S with rfl | hSpos
    · simpa using hchoose_pos
    · have hne : (Finset.univ : Finset (Fin S)).Nonempty := ⟨⟨0, hSpos⟩, Finset.mem_univ _⟩
      have hsum_lt : (∑ i : Fin S, (bad i).card) * 2 ^ (r ^ 2 / 4) <
          2 ^ (r ^ 2 / 4) * (2 * m).choose m := by
        rw [Finset.sum_mul]
        exact (Finset.sum_lt_card_mul hne fun i _ =>
          card_bad_mul_two_pow_lt_choose hr hm_pos hm (hdisj i) (hcard i)).trans_le
          (by simpa using Nat.mul_le_mul_right _ hS)
      rw [mul_comm (2 ^ (r ^ 2 / 4))] at hsum_lt
      exact Nat.lt_of_mul_lt_mul_right hsum_lt
  have hdiff_pos : 0 < (allParts \ Finset.univ.biUnion bad).card := by
    have hle := Finset.le_card_sdiff (Finset.univ.biUnion bad) allParts
    omega
  obtain ⟨A, hA⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_biUnion] at hA
  refine ⟨A, (Finset.mem_powersetCard.mp hA.1).2, fun i => ?_⟩
  have hnot : A ∉ bad i := fun hi => hA.2 ⟨i, Finset.mem_univ i, hi⟩
  simp only [bad, Finset.mem_filter, hA.1, true_and, not_forall, not_lt] at hnot
  exact hnot

end Pigeonhole

end Cslib.Circuits.Arithmetic
