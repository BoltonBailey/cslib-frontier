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
  rw [subsetMonomial, sum_apply]
  by_cases hv : v ∈ A
  · rw [dite_eq_left hv, Finset.sum_eq_single ⟨v, hv⟩]
    · cases r ⟨v, hv⟩ <;> simp
    · exact fun x _ hne => by cases r x <;> simp [Subtype.coe_ne_coe.mpr hne]
    · simp
  · rw [dite_eq_right hv]
    exact Finset.sum_eq_zero fun x _ => by
      cases r x <;> simp [ne_of_mem_of_not_mem x.property hv]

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
    razMatrix A B (0 : MvPolynomial σ K) = 0 :=
  Matrix.ext fun _ _ => by simp

theorem razMatrix_add [CommSemiring K] (A B : Finset σ)
    (f g : MvPolynomial σ K) :
    razMatrix A B (f + g) = razMatrix A B f + razMatrix A B g :=
  Matrix.ext fun _ _ => by simp

theorem razMatrix_sum [CommSemiring K] {ι : Type*} (A B : Finset σ)
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    razMatrix A B (∑ i ∈ s, f i) = ∑ i ∈ s, razMatrix A B (f i) :=
  Matrix.ext fun _ _ => by simp [Matrix.sum_apply]

/-- Over a field, `(razMatrix A B f).rank ≤ 2 ^ min A.card B.card`. -/
theorem rank_razMatrix_le_two_pow_min [Field K] (A B : Finset σ)
    (f : MvPolynomial σ K) :
    (razMatrix A B f).rank ≤ 2 ^ min A.card B.card := by
  classical
  rcases min_cases A.card B.card with ⟨h, _⟩ | ⟨h, _⟩
  · simpa [h] using Matrix.rank_le_card_height (razMatrix A B f)
  · simpa [h] using Matrix.rank_le_card_width (razMatrix A B f)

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
    if r' = (fun x => r ⟨x.val, (Finset.mem_inter.mp x.property).1⟩) then
      if ∀ x : A, x.val ∉ U → r x = false then 1 else 0
    else 0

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
  · by_cases hvU : v ∈ U <;> simp [hvA, hvU, fun h => hr ⟨v, hvA⟩ h]
  · simp [hvA]

private theorem razMatrix_eq_mul_inter_mul [CommSemiring K] [DecidableEq σ]
    {A B U : Finset σ} {f : MvPolynomial σ K} (hf : f.vars ⊆ U) :
    razMatrix A B f =
      restrictInd K A U * razMatrix (A ∩ U) (B ∩ U) f * (restrictInd K B U)ᵀ := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, restrictInd, Matrix.of_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    razMatrix_apply]
  split_ifs with hc hr
  · rw [one_mul, mul_one, subsetMonomial_eq_inter_of_all_false hr,
      subsetMonomial_eq_inter_of_all_false hc]
  · obtain ⟨x, hxU, hxT⟩ : ∃ x : A, x.val ∉ U ∧ r x = true := by simpa using hr
    refine coeff_eq_zero_of_notMem_vars hf hxU (v := x.val) ?_
    rw [add_apply, subsetMonomial_apply (A := A), dite_eq_left x.property]
    simp [show r ⟨x.val, x.property⟩ = true from hxT]
  · obtain ⟨y, hyU, hyT⟩ : ∃ y : B, y.val ∉ U ∧ c y = true := by simpa using hc
    refine coeff_eq_zero_of_notMem_vars hf hyU (v := y.val) ?_
    rw [add_apply, subsetMonomial_apply (A := B), dite_eq_left y.property]
    simp [show c ⟨y.val, y.property⟩ = true from hyT]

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
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (mS, mT)]
  · rintro ⟨m₁, m₂⟩ hmem hne
    have hsum : m₁ + m₂ = mS + mT := Finset.mem_antidiagonal.mp hmem
    have hne1 : m₁ ≠ mS := fun h => hne (Prod.ext h (add_left_cancel (h ▸ hsum)))
    obtain ⟨v, hv⟩ : ∃ v, m₁ v ≠ mS v := by
      by_contra hall
      push Not at hall
      exact hne1 (Finsupp.ext hall)
    by_cases hvS : v ∈ S
    · have hvT : v ∉ T := Finset.disjoint_left.mp hST hvS
      have h2 : m₂ v ≠ 0 := by
        have hv : (m₁ + m₂) v = (mS + mT) v := congrArg (· v) hsum
        rw [add_apply, add_apply, hmT v hvT] at hv
        omega
      rw [coeff_eq_zero_of_notMem_vars hg hvT h2, mul_zero]
    · have h1 : m₁ v ≠ 0 := hmS v hvS ▸ hv
      rw [coeff_eq_zero_of_notMem_vars hf hvS h1, zero_mul]
  · simp

private theorem subsetMonomial_inter_eq_zero_of_notMem [DecidableEq σ] (A S : Finset σ)
    (r : (A ∩ S : Finset σ) → Bool) {v : σ} (hv : v ∉ S) :
    subsetMonomial (A ∩ S) r v = 0 := by
  rw [subsetMonomial_apply, dite_eq_right]
  exact fun h => hv (Finset.mem_inter.mp h).2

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
  refine coeff_mul_of_disjoint_vars hST hf hg ?_ ?_ <;>
    exact fun v hv => by simp [subsetMonomial_inter_eq_zero_of_notMem _ _ _ hv]

/-- **Kronecker rank multiplicativity on variable-disjoint products:** if `Disjoint S T`,
`f.vars ⊆ S`, and `g.vars ⊆ T`, then
`(razMatrix A B (f * g)).rank ≤
  (razMatrix (A ∩ S) (B ∩ S) f).rank * (razMatrix (A ∩ T) (B ∩ T) g).rank`. -/
theorem rank_razMatrix_mul_le [Field K] [DecidableEq σ]
    {A B S T : Finset σ} {f g : MvPolynomial σ K}
    (hST : Disjoint S T) (hf : f.vars ⊆ S) (hg : g.vars ⊆ T) :
    (razMatrix A B (f * g)).rank ≤
      (razMatrix (A ∩ S) (B ∩ S) f).rank * (razMatrix (A ∩ T) (B ∩ T) g).rank := by
  have h1 := rank_razMatrix_le_rank_inter_of_vars_subset (A := A) (B := B)
    ((MvPolynomial.vars_mul f g).trans (Finset.union_subset_union hf hg))
  rw [razMatrix_mul_eq_submatrix_kronecker hST Finset.inter_subset_right
    Finset.inter_subset_right hf hg] at h1
  have h2 := h1.trans
    ((Matrix.rank_submatrix_le_of_finite_width _ _ _).trans (Matrix.rank_kronecker_le _ _))
  rwa [Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left,
    Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_left,
    Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right,
    Finset.inter_assoc, Finset.inter_eq_right.mpr Finset.subset_union_right] at h2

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
    have hdisj_js : Disjoint (U j₀) (s.biUnion U) :=
      (Finset.disjoint_biUnion_right _ _ _).mpr fun j hj =>
        hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj) fun h => hj₀ (h ▸ hj)
    have hfs : ∀ j ∈ s, (f j).vars ⊆ U j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hf_prod : (∏ j ∈ s, f j).vars ⊆ s.biUnion U :=
      (MvPolynomial.vars_prod f).trans <| Finset.biUnion_subset.mpr fun j hj =>
        (hfs j hj).trans (Finset.subset_biUnion_of_mem U hj)
    rw [Finset.prod_insert hj₀, Finset.prod_insert hj₀]
    refine (rank_razMatrix_mul_le hdisj_js (hf j₀ (Finset.mem_insert_self _ _)) hf_prod).trans
      (Nat.mul_le_mul_left _ <| (ih (hdisj.mono (Finset.subset_insert j₀ s)) hfs).trans_eq ?_)
    refine Finset.prod_congr rfl fun j hj => ?_
    have hUj : U j ⊆ s.biUnion U := Finset.subset_biUnion_of_mem U hj
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hUj,
      Finset.inter_assoc, Finset.inter_eq_right.mpr hUj]

private theorem card_inter_add_card_compl_inter {α : Type*} [Fintype α] [DecidableEq α]
    (A S : Finset α) : (A ∩ S).card + (Aᶜ ∩ S).card = S.card := by
  simpa [Finset.inter_comm, ← Finset.sdiff_eq_inter_compl, add_comm] using
    Finset.card_sdiff_add_card_inter S A

private theorem card_add_card_sdiff_univ {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) : S.card + (Finset.univ \ S).card = Fintype.card α := by
  simpa [add_comm] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)

/-- **Unused-variable rank drop:** on any complementary partition `(A, Aᶜ)` of `Fin (2 * m)`, if
`f.vars ⊆ V` and `(Finset.univ \ V).card ≥ 2 * D`, then `(razMatrix A Aᶜ f).rank ≤ 2 ^ (m - D)`. -/
theorem rank_razMatrix_le_of_unused_card [Field K] {m D : ℕ}
    (A : Finset (Fin (2 * m))) {V : Finset (Fin (2 * m))}
    {f : MvPolynomial (Fin (2 * m)) K} (hf : f.vars ⊆ V)
    (hunused : 2 * D ≤ (Finset.univ \ V).card) :
    (razMatrix A Aᶜ f).rank ≤ 2 ^ (m - D) := by
  refine (rank_razMatrix_le_of_vars_subset hf).trans (Nat.pow_le_pow_right (by decide) ?_)
  have := card_inter_add_card_compl_inter A V
  have : V.card + (Finset.univ \ V).card = 2 * m := by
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
  have hprod : (razMatrix (A ∩ S) (Aᶜ ∩ S) (∏ j : Fin r, f j)).rank ≤
      2 ^ (∑ j : Fin r, min (A ∩ U j).card (Aᶜ ∩ U j).card) := by
    refine (rank_razMatrix_prod_le (fun i _ j _ hij => hdisj hij) fun j _ => hf j).trans ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun j _ => ?_
    have hUj : U j ⊆ S := Finset.subset_biUnion_of_mem U (Finset.mem_univ j)
    rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hUj,
      Finset.inter_assoc, Finset.inter_eq_right.mpr hUj]
    exact rank_razMatrix_le_two_pow_min _ _ _
  refine ((rank_razMatrix_mul_le (A := A) (B := Aᶜ) (T := T) disjoint_sdiff_self_right hfS hh).trans
    ((Nat.mul_le_mul hprod (rank_razMatrix_le_two_pow_min _ _ _)).trans_eq
      (pow_add _ _ _).symm)).trans (Nat.pow_le_pow_right (by decide) ?_)
  have hcard_tot : (∑ j : Fin r, (U j).card) + T.card = 2 * m := by
    rw [← Finset.card_biUnion fun i _ j _ hij => hdisj hij]
    simpa [T, Fintype.card_fin] using card_add_card_sdiff_univ S
  have hmin_le (W : Finset (Fin (2 * m))) : 2 * min (A ∩ W).card (Aᶜ ∩ W).card ≤ W.card := by
    have := card_inter_add_card_compl_inter A W
    omega
  have hsum_erase : 2 * ∑ j ∈ Finset.univ.erase j₀, min (A ∩ U j).card (Aᶜ ∩ U j).card ≤
      ∑ j ∈ Finset.univ.erase j₀, (U j).card := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hmin_le (U j)
  have := Finset.add_sum_erase Finset.univ
    (fun j => min (A ∩ U j).card (Aᶜ ∩ U j).card) (Finset.mem_univ j₀)
  have := Finset.add_sum_erase Finset.univ (fun j => (U j).card) (Finset.mem_univ j₀)
  have := hmin_le T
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

/-- Over every field `K`, if `sgn ≠ 0` (in particular `sgn = 1` or `sgn = -1`), then
`pairedProdPoly` has exact full rank `2 ^ m` under the `m + m` partition induced by `e`. -/
theorem rank_razMatrix_pairedProdPoly {K : Type*} [Field K] {m : ℕ} {sgn : K}
    (hsgn : sgn ≠ 0) (e : Fin m ⊕ Fin m ≃ Fin (2 * m)) :
    let A := Finset.univ.image fun t : Fin m => e (.inl t)
    let B := Finset.univ.image fun t : Fin m => e (.inr t)
    (razMatrix A B (pairedProdPoly K sgn e)).rank = 2 ^ m := by
  intro A B
  let rowMap (u : Fin m → Bool) (x : A) : Bool := (e.symm x.val).elim u fun _ => false
  let colMap (v : Fin m → Bool) (y : B) : Bool := (e.symm y.val).elim (fun _ => false) v
  let mon (u v : Fin m → Bool) (t : Fin m) : Fin (2 * m) →₀ ℕ :=
    (if u t then Finsupp.single (e (.inl t)) 1 else 0) +
      (if v t then Finsupp.single (e (.inr t)) 1 else 0)
  let supp (t : Fin m) : Finset (Fin (2 * m)) := {e (.inl t), e (.inr t)}
  let fac (t : Fin m) : MvPolynomial (Fin (2 * m)) K := 1 + C sgn * X (e (.inl t)) * X (e (.inr t))
  have hmon0 (u v : Fin m → Bool) {t w} (hw : w ∉ supp t) : mon u v t w = 0 := by
    simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    cases hu : u t <;> cases hv : v t <;> simp [mon, hu, hv, Ne.symm hw.1, Ne.symm hw.2]
  have hmon_eq (u v : Fin m → Bool) :
      subsetMonomial A (rowMap u) + subsetMonomial B (colMap v) = ∑ t : Fin m, mon u v t := by
    ext w
    obtain ⟨t | t, rfl⟩ := e.surjective w <;>
    · rw [add_apply, subsetMonomial_apply, subsetMonomial_apply, sum_apply, Finset.sum_eq_single t]
      · cases hu : u t <;> cases hv : v t <;> simp [A, B, rowMap, colMap, mon, hu, hv]
      · exact fun t' _ hne => hmon0 u v (by simp [supp, hne.symm])
      · simp
  have hf_vars (t : Fin m) : (fac t).vars ⊆ supp t := by
    refine (MvPolynomial.vars_add_subset _ _).trans <| Finset.union_subset (by simp) <|
      (MvPolynomial.vars_mul _ _).trans <| Finset.union_subset ?_ (by simp [supp])
    exact (MvPolynomial.vars_mul _ _).trans <| Finset.union_subset (by simp) (by simp [supp])
  have hcoeff (u v : Fin m → Bool) (S : Finset (Fin m)) :
      (∏ t ∈ S, fac t).coeff (∑ t ∈ S, mon u v t) =
        ∏ t ∈ S, if u t = v t then (if u t then sgn else 1) else 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert t₀ S ht₀ ih =>
      rw [Finset.prod_insert ht₀, Finset.sum_insert ht₀, Finset.prod_insert ht₀, ← ih]
      refine (coeff_mul_of_disjoint_vars (S := supp t₀) (T := S.biUnion supp)
        (by simp [supp, Finset.disjoint_left, ht₀]) (hf_vars t₀)
        ((MvPolynomial.vars_prod _).trans <| Finset.biUnion_subset.mpr fun t ht =>
          (hf_vars t).trans (Finset.subset_biUnion_of_mem supp ht))
        (fun _ hw => hmon0 u v hw) (fun _ hw => by
          rw [sum_apply]
          exact Finset.sum_eq_zero fun t ht => hmon0 u v fun h =>
            hw (Finset.mem_biUnion.mpr ⟨t, ht, h⟩))).trans ?_
      congr 1
      have hne0 : (0 : Fin (2 * m) →₀ ℕ) ≠
          Finsupp.single (e (.inl t₀)) 1 + Finsupp.single (e (.inr t₀)) 1 := Ne.symm (by simp)
      cases hu : u t₀ <;> cases hv : v t₀ <;>
        simp [fac, MvPolynomial.X, MvPolynomial.C_mul_monomial, mon, hu, hv,
          MvPolynomial.coeff_one, hne0]
  have hsub : (razMatrix A B (pairedProdPoly K sgn e)).submatrix rowMap colMap =
      Matrix.diagonal fun u : Fin m → Bool => ∏ t : Fin m, if u t then sgn else 1 := by
    ext u v
    simp only [Matrix.submatrix_apply, razMatrix_apply, hmon_eq, Matrix.diagonal_apply]
    rw [show pairedProdPoly K sgn e = ∏ t : Fin m, fac t from rfl, hcoeff]
    by_cases huv : u = v
    · simp [huv]
    · obtain ⟨t, ht⟩ := Function.ne_iff.mp huv
      rw [ite_eq_right huv, Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])]
  have hA : A.card = m :=
    (Finset.card_image_of_injective _ fun _ _ h => Sum.inl.inj (e.injective h)).trans (by simp)
  refine le_antisymm
    (by simpa [hA] using Matrix.rank_le_card_height (razMatrix A B (pairedProdPoly K sgn e))) ?_
  simpa using Matrix.card_le_rank_of_submatrix_eq_diagonal _ rowMap colMap
    (fun u => Finset.prod_ne_zero_iff.mpr fun t _ => by cases u t <;> simp [hsgn]) hsub

end PairedProduct

/-! ### Section 3: Central Binomial Anti-Concentration and Simultaneous Bucket Pigeonhole -/

section Pigeonhole

/-- At most `2 * D` cardinalities `y ≤ u` satisfy `u < 2 * min y (u - y) + 2 * D`. -/
private theorem card_filter_balanced_le (u D : ℕ) :
    ((Finset.range (u + 1)).filter fun y => u < 2 * min y (u - y) + 2 * D).card ≤ 2 * D := by
  refine (Finset.card_le_card (t := Finset.Ico ((u + 2 - 2 * D) / 2)
    ((u + 2 - 2 * D) / 2 + 2 * D)) fun y hy => ?_).trans_eq (by simp)
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hy ⊢
  omega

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
  let φ : Finset (Fin (2 * m)) → (∀ j : Fin r, Finset (Fin (2 * m))) × Finset (Fin (2 * m)) :=
    fun A => (fun j => A ∩ U j, A ∩ U_rest)
  have hmaps : ∀ A ∈ bad, φ A ∈ (Fintype.piFinset bucketChoices) ×ˢ U_rest.powerset := by
    intro A hA
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_biUnion.mpr ⟨(A ∩ U j).card, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right)),
          ?_⟩, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, rfl⟩⟩,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    have := card_inter_add_card_compl_inter A (U j)
    have := (Finset.mem_filter.mp hA).2 j
    omega
  have hinj : Set.InjOn φ (bad : Set (Finset (Fin (2 * m)))) := fun A₁ _ A₂ _ heq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    ext x
    by_cases hx : x ∈ Finset.univ.biUnion U
    · obtain ⟨j, -, hxj⟩ := Finset.mem_biUnion.mp hx
      simpa [hxj] using congrArg (x ∈ ·) (congrFun h1 j)
    · simpa [U_rest, hx] using congrArg (x ∈ ·) h2
  have hbucket_le (j : Fin r) :
      (bucketChoices j).card ≤ 2 * D * ((U j).card.choose ((U j).card / 2)) :=
    Finset.card_biUnion_le.trans <| (Finset.sum_le_sum fun y _ => by
      simpa using Nat.choose_le_middle y (U j).card).trans <| by
      simpa using Nat.mul_le_mul_right _ (card_filter_balanced_le (U j).card D)
  refine (Finset.card_le_card_of_injOn φ hmaps hinj).trans ?_
  rw [Finset.card_product, Fintype.card_piFinset, Finset.card_powerset]
  refine Nat.mul_le_mul_right _ <| (Finset.prod_le_prod fun j _ => hbucket_le j).trans_eq ?_
  simp [Finset.prod_mul_distrib]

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
  have hcard_tot : (∑ j : Fin r, (U j).card) + U_rest.card = 2 * m := by
    rw [← Finset.card_biUnion fun i _ j _ hij => hdisj hij]
    simpa [U_rest] using card_add_card_sdiff_univ (Finset.univ.biUnion U)
  have hprod_le : (∏ j : Fin r, ((U j).card.choose ((U j).card / 2)) ^ 2 * (U j).card) ≤
      2 ^ (2 * ∑ j : Fin r, (U j).card) := by
    rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun j _ =>
      (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans <|
        (Cslib.choose_half_sq_mul_le (U j).card).trans_eq
          (by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul])
  have hL : L ^ r ≤ ∏ j : Fin r, (U j).card := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin r => L) fun j _ => hcard j
  calc _ ≤ ((2 * D) ^ r * (∏ j : Fin r, (U j).card.choose ((U j).card / 2)) * 2 ^ U_rest.card) ^ 2 *
          (∏ j : Fin r, (U j).card) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (card_bad_partitions_le (D := D) U) 2) hL
    _ = (2 * D) ^ (2 * r) *
          (∏ j : Fin r, ((U j).card.choose ((U j).card / 2)) ^ 2 * (U j).card) *
          2 ^ (2 * U_rest.card) := by
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← Finset.prod_pow, Finset.prod_mul_distrib]
        ring
    _ ≤ (2 * D) ^ (2 * r) * 2 ^ (2 * ∑ j : Fin r, (U j).card) * 2 ^ (2 * U_rest.card) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hprod_le)
    _ = (2 * D) ^ (2 * r) * 2 ^ (4 * m) := by
        rw [mul_assoc, ← pow_add,
          show 2 * ∑ j : Fin r, (U j).card + 2 * U_rest.card = 4 * m by omega]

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
  have hsq_bad : bad.card ^ 2 * 2 ^ (4 * r ^ 2) ≤ 2 ^ (2 * r ^ 2 + 2 * r) * 2 ^ (4 * m) := by
    have h := card_bad_partitions_sq_mul_le (L := 2 ^ (4 * r)) (D := 2 ^ r) hdisj hcard
    have h2Dr : (2 * 2 ^ r) ^ (2 * r) = 2 ^ (2 * r ^ 2 + 2 * r) := by
      rw [show 2 * 2 ^ r = 2 ^ (r + 1) by rw [pow_succ'], ← pow_mul]
      ring_nf
    rwa [← pow_mul, show 4 * r * r = 4 * r ^ 2 by ring, h2Dr] at h
  have h2m : 2 ^ (2 * m) ≤ 2 ^ (6 * r + 1) * (2 * m).choose m := by
    calc 2 ^ (2 * m) = 4 ^ m := by
          rw [pow_mul]
          rfl
      _ ≤ 2 * m * m.centralBinom := Nat.four_pow_le_two_mul_self_mul_centralBinom m hm_pos
      _ ≤ 2 * 2 ^ (6 * r) * m.centralBinom := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm)
      _ = 2 ^ (6 * r + 1) * (2 * m).choose m := by
          rw [Nat.centralBinom_eq_two_mul_choose, pow_succ']
  have h4m : 2 ^ (4 * m) ≤ 2 ^ (12 * r + 2) * ((2 * m).choose m) ^ 2 := by
    have h := Nat.pow_le_pow_left h2m 2
    rwa [← pow_mul, show 2 * m * 2 = 4 * m by ring, mul_pow, ← pow_mul,
      show (6 * r + 1) * 2 = 12 * r + 2 by ring] at h
  have hE : 2 * r ^ 2 + 2 * r + (12 * r + 2) + 2 * (r ^ 2 / 4) < 4 * r ^ 2 := by
    have := Nat.mul_div_le (r ^ 2) 4
    nlinarith
  have hsq_lt : (bad.card * 2 ^ (r ^ 2 / 4)) ^ 2 * 2 ^ (4 * r ^ 2) <
      ((2 * m).choose m) ^ 2 * 2 ^ (4 * r ^ 2) := by
    calc (bad.card * 2 ^ (r ^ 2 / 4)) ^ 2 * 2 ^ (4 * r ^ 2)
        = (bad.card ^ 2 * 2 ^ (4 * r ^ 2)) * 2 ^ (2 * (r ^ 2 / 4)) := by
          rw [mul_pow, ← pow_mul, mul_comm (r ^ 2 / 4) 2]
          ring
      _ ≤ (2 ^ (2 * r ^ 2 + 2 * r) * (2 ^ (12 * r + 2) * ((2 * m).choose m) ^ 2)) *
            2 ^ (2 * (r ^ 2 / 4)) :=
          Nat.mul_le_mul_right _ (hsq_bad.trans (Nat.mul_le_mul_left _ h4m))
      _ = ((2 * m).choose m) ^ 2 *
            2 ^ (2 * r ^ 2 + 2 * r + (12 * r + 2) + 2 * (r ^ 2 / 4)) := by
          simp only [pow_add]
          ring
      _ < ((2 * m).choose m) ^ 2 * 2 ^ (4 * r ^ 2) :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide) hE) (by positivity)
  have := Nat.lt_of_mul_lt_mul_right hsq_lt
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
  · refine ⟨∅, rfl, fun i => absurd (hcard i ⟨0, by omega⟩) ?_⟩
    have : (U i ⟨0, by omega⟩).card = 0 := by simpa using Finset.card_le_univ (U i ⟨0, by omega⟩)
    have : 0 < 2 ^ (4 * r) := by positivity
    omega
  let allParts : Finset (Finset (Fin (2 * m))) := Finset.powersetCard m Finset.univ
  let bad (i : Fin S) : Finset (Finset (Fin (2 * m))) :=
    allParts.filter fun A =>
      ∀ j : Fin r, (U i j).card < 2 * min (A ∩ U i j).card (Aᶜ ∩ U i j).card + 2 * 2 ^ r
  have hunion_lt : (Finset.univ.biUnion bad).card < allParts.card := by
    refine Finset.card_biUnion_le.trans_lt ?_
    rw [show allParts.card = (2 * m).choose m by simp [allParts]]
    rcases Nat.eq_zero_or_pos S with rfl | hSpos
    · simpa using Nat.choose_pos (by omega : m ≤ 2 * m)
    · refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (r ^ 2 / 4)) ?_
      rw [Finset.sum_mul]
      exact (Finset.sum_lt_card_mul ⟨⟨0, hSpos⟩, Finset.mem_univ _⟩ fun i _ =>
        card_bad_mul_two_pow_lt_choose hr hm_pos hm (hdisj i) (hcard i)).trans_le <| by
        simpa [mul_comm] using Nat.mul_le_mul_right ((2 * m).choose m) hS
  obtain ⟨A, hA⟩ := Finset.card_pos.mp <|
    (Nat.sub_pos_of_lt hunion_lt).trans_le (Finset.le_card_sdiff _ _)
  rw [Finset.mem_sdiff, Finset.mem_biUnion] at hA
  refine ⟨A, (Finset.mem_powersetCard.mp hA.1).2, fun i => ?_⟩
  have hnot : A ∉ bad i := fun hi => hA.2 ⟨i, Finset.mem_univ i, hi⟩
  simpa only [bad, Finset.mem_filter, hA.1, true_and, not_forall, not_lt] using hnot

end Pigeonhole

end Cslib.Circuits.Arithmetic
