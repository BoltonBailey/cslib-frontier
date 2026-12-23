/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Fintype.Powerset
import CslibFrontier.Tactic.UpdateSimp

/-!
# Permanents between row and column sets

For finite sets `S` and `T` of indices, `Cslib.ForMathlib.Matrix.permOn M S T` sums, over the
bijections `f` from `S` onto `T`, the products `∏ i ∈ S, M i (f i)`. A bijection is represented by a
function on the whole index type that is the identity outside `S` (`Cslib.ForMathlib.Matrix.bijOn`).
When `S` and `T` have different sizes there is no bijection and the sum is `0`; the permanent is
`permOn M univ univ` (`Cslib.ForMathlib.Matrix.permanent_eq_permOn`).

These sums are the minors of the permanent. They split along a subset of the rows: for
`S' ⊆ S`, `permOn M S T` is the sum over `T' ⊆ T` of `permOn M S' T' * permOn M (S \ S') (T \ T')`
(`Cslib.ForMathlib.Matrix.permOn_split`), the generalized Laplace expansion. For a sum of two
matrices, `permOn (A + C) S T` is the sum over `S' ⊆ S` and `T' ⊆ T` of
`permOn A S' T' * permOn C (S \ S') (T \ T')` (`Cslib.ForMathlib.Matrix.permOn_add`). This is how
the cycle-cover analysis of gadget constructions, such as those of Valiant's theorem
[Valiant][Valiant1979], is carried out on matrices.

## Main definitions

* `Cslib.ForMathlib.Matrix.bijOn`: the functions mapping `S` bijectively onto `T` and fixing
  everything else.
* `Cslib.ForMathlib.Matrix.permOn`: the permanent sum between a row set and a column set.
* `Cslib.ForMathlib.Matrix.permOnList`: Laplace expansion along explicit lists of rows and columns,
  for computation.

## Main results

* `Cslib.ForMathlib.Matrix.permanent_eq_permOn`: the permanent is the sum between all rows and all
  columns.
* `Cslib.ForMathlib.Matrix.permOn_split`: generalized Laplace expansion along a set of rows.
* `Cslib.ForMathlib.Matrix.permOn_add`: the permanent sum of a sum of two matrices.
* `Cslib.ForMathlib.Matrix.permOn_smul`: scaling a matrix pulls out a power of the scalar.
* `Cslib.ForMathlib.Matrix.permOn_diagonal`: the permanent sum of a diagonal matrix.
* `Cslib.ForMathlib.Matrix.permOn_transpose`: transposing swaps the row and column sets.
* `Cslib.ForMathlib.Matrix.permOn_laplace`: expansion along one row.
* `Cslib.ForMathlib.Matrix.permOn_map_map`: reindexing the rows and the columns along embeddings.
* `Cslib.ForMathlib.Matrix.map_permOn`: a ring homomorphism commutes with `permOn`.
* `Cslib.ForMathlib.Matrix.sum_perm_filter_eq_mul_permOn`: the permutations with prescribed images
  of a set of rows contribute the prescribed entries times a permanent sum of the other rows.
* `Cslib.ForMathlib.Matrix.sum_perm_filter_prod_sdiff_eq_permOn`: the same sum omitting the
  prescribed rows.
* `Cslib.ForMathlib.Matrix.permOn_eq_permOnList`: `permOn` evaluated by `permOnList`.
* `Cslib.ForMathlib.Matrix.permOn_eq_card`: for a 0/1 matrix, `permOn` counts the bijections along
  `1`-entries.

## References

* [L. Valiant, *The complexity of computing the permanent*][Valiant1979]
-/

@[expose] public section

open Finset

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

open Classical in
/-- The functions mapping `S` bijectively onto `T` and fixing every index outside `S`. -/
noncomputable def bijOn (S T : Finset V) : Finset (V → V) :=
  univ.filter fun f => (∀ i ∈ S, f i ∈ T) ∧ (∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) ∧
    (∀ t ∈ T, ∃ i ∈ S, f i = t) ∧ ∀ i ∉ S, f i = i

theorem mem_bijOn {S T : Finset V} {f : V → V} :
    f ∈ bijOn S T ↔ (∀ i ∈ S, f i ∈ T) ∧ (∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j) ∧
      (∀ t ∈ T, ∃ i ∈ S, f i = t) ∧ ∀ i ∉ S, f i = i := by
  classical
  simp [bijOn]

/-- The permanent sum between the row set `S` and the column set `T`: the sum over bijections
`f` from `S` onto `T` of `∏ i ∈ S, M i (f i)`. -/
noncomputable def permOn (M : Matrix V V R) (S T : Finset V) : R :=
  ∑ f ∈ bijOn S T, ∏ i ∈ S, M i (f i)

/-- The permanent is the permanent sum between all rows and all columns. -/
theorem permanent_eq_permOn (M : Matrix V V R) : M.permanent = permOn M univ univ := by
  rw [← permanent_transpose, permanent, permOn]
  simp only [transpose_apply]
  have hmem (f : V → V) : f ∈ bijOn univ univ ↔ Function.Bijective f := by
    rw [mem_bijOn]
    simp [Function.Bijective, Function.Injective, Function.Surjective]
  classical
  rw [sum_subtype _ hmem (fun f => ∏ i, M i (f i))]
  exact Fintype.sum_equiv (Equiv.bijectiveEquiv (α := V) (β := V)).symm _ _ (fun _ => rfl)

/-- The permanent sum depends only on the entries in rows `S` and columns `T`. -/
theorem permOn_congr {M N : Matrix V V R} {S T : Finset V}
    (h : ∀ i ∈ S, ∀ j ∈ T, M i j = N i j) : permOn M S T = permOn N S T := by
  refine Finset.sum_congr rfl fun f hf => Finset.prod_congr rfl fun i hi => ?_
  exact h i hi (f i) ((mem_bijOn.1 hf).1 i hi)

/-- A row of `S` vanishing on the columns `T` makes the permanent sum vanish. -/
theorem permOn_eq_zero_of_row {M : Matrix V V R} {S T : Finset V} {i : V} (hi : i ∈ S)
    (h : ∀ j ∈ T, M i j = 0) : permOn M S T = 0 :=
  Finset.sum_eq_zero fun _ hf =>
    Finset.prod_eq_zero hi (h _ ((mem_bijOn.1 hf).1 i hi))

/-- A column of `T` vanishing on the rows `S` makes the permanent sum vanish. -/
theorem permOn_eq_zero_of_col {M : Matrix V V R} {S T : Finset V} {j : V} (hj : j ∈ T)
    (h : ∀ i ∈ S, M i j = 0) : permOn M S T = 0 :=
  Finset.sum_eq_zero fun f hf => by
    obtain ⟨i, hi, rfl⟩ := (mem_bijOn.1 hf).2.2.1 j hj
    exact Finset.prod_eq_zero hi (h i hi)

/-- There is one bijection between empty sets. -/
theorem permOn_empty_left (M : Matrix V V R) (T : Finset V) :
    permOn M ∅ T = if T = ∅ then 1 else 0 := by
  rw [permOn]
  split_ifs with hT
  · subst hT
    have : bijOn (∅ : Finset V) ∅ = {id} := by
      ext f
      simp only [mem_bijOn, notMem_empty, IsEmpty.forall_iff, implies_true, false_and,
        exists_false, not_false_eq_true, forall_const, true_and, mem_singleton]
      exact ⟨fun h => funext h, fun h i => h ▸ rfl⟩
    rw [this, sum_singleton, prod_empty]
  · obtain ⟨t, ht⟩ := ne_empty_iff_nonempty.1 hT
    refine sum_eq_zero fun f hf => ?_
    obtain ⟨i, hi, -⟩ := (mem_bijOn.1 hf).2.2.1 t ht
    exact absurd hi (notMem_empty i)

/-- **Laplace expansion of the permanent sum** along a row `i ∈ S`. -/
theorem permOn_laplace (M : Matrix V V R) {S : Finset V} {i : V} (hi : i ∈ S) (T : Finset V) :
    permOn M S T = ∑ j ∈ T, M i j * permOn M (S.erase i) (T.erase j) := by
  simp_rw [permOn, mul_sum]
  rw [← sum_sigma (s := T) (t := fun j => bijOn (S.erase i) (T.erase j))
    (f := fun x => M i x.1 * ∏ k ∈ S.erase i, M k (x.2 k))]
  symm
  refine sum_nbij' (fun x => Function.update x.2 i x.1) (fun f => ⟨f i, Function.update f i i⟩)
    ?_ ?_ ?_ (fun _ _ => by simp) ?_
  · rintro ⟨j, g⟩ hx
    simp only [mem_sigma, mem_bijOn] at hx ⊢
    obtain ⟨hj, hm, hinj, hsurj, hout⟩ := hx
    refine ⟨fun k hk => ?_, fun k₁ hk₁ k₂ hk₂ he => ?_, fun t ht => ?_, fun k hk => ?_⟩
    · by_cases hki : k = i
      · subst hki; simpa using hj
      · simpa [Function.update_of_ne hki] using erase_subset j T (hm k (mem_erase.2 ⟨hki, hk⟩))
    · by_cases h1 : k₁ = i <;> by_cases h2 : k₂ = i
      · exact h1.trans h2.symm
      · subst h1; simp only [Function.update_self, Function.update_of_ne h2] at he
        exact absurd he.symm (mem_erase.1 (hm k₂ (mem_erase.2 ⟨h2, hk₂⟩))).1
      · subst h2; simp only [Function.update_self, Function.update_of_ne h1] at he
        exact absurd he (mem_erase.1 (hm k₁ (mem_erase.2 ⟨h1, hk₁⟩))).1
      · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at he
        exact hinj k₁ (mem_erase.2 ⟨h1, hk₁⟩) k₂ (mem_erase.2 ⟨h2, hk₂⟩) he
    · by_cases htj : t = j
      · exact ⟨i, hi, by simp [htj]⟩
      · obtain ⟨k, hk, rfl⟩ := hsurj t (mem_erase.2 ⟨htj, ht⟩)
        exact ⟨k, erase_subset i S hk, Function.update_of_ne (mem_erase.1 hk).1 _ _⟩
    · update_simp [show k ≠ i from fun h => hk (h ▸ hi)] using
        hout k fun h => hk (erase_subset i S h)
  · intro f hf
    simp only [mem_sigma, mem_bijOn] at hf ⊢
    obtain ⟨hm, hinj, hsurj, hout⟩ := hf
    refine ⟨hm i hi, fun k hk => ?_, fun k₁ hk₁ k₂ hk₂ he => ?_, fun t ht => ?_, fun k hk => ?_⟩
    · rw [Function.update_of_ne (mem_erase.1 hk).1]
      exact mem_erase.2 ⟨fun h => (mem_erase.1 hk).1 (hinj k (erase_subset i S hk) i hi h),
        hm k (erase_subset i S hk)⟩
    · update_simp [(mem_erase.1 hk₁).1, (mem_erase.1 hk₂).1] at he
      exact hinj k₁ (erase_subset i S hk₁) k₂ (erase_subset i S hk₂) he
    · obtain ⟨k, hk, rfl⟩ := hsurj t (erase_subset _ T ht)
      have hki : k ≠ i := fun h => (mem_erase.1 ht).1 (h ▸ rfl)
      exact ⟨k, mem_erase.2 ⟨hki, hk⟩, Function.update_of_ne hki _ _⟩
    · by_cases hki : k = i
      · simp [hki]
      · update_simp using hout k fun h => hk (mem_erase.2 ⟨hki, h⟩)
  · rintro ⟨j, g⟩ hx
    simp only [mem_sigma, mem_bijOn] at hx
    refine Sigma.ext (by simp) (heq_of_eq ?_)
    simp [Function.update_idem, hx.2.2.2.2 i (notMem_erase i S)]
  · rintro ⟨j, g⟩ -
    rw [← mul_prod_erase S _ hi, Function.update_self]
    exact congrArg _ (prod_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.1 hk).1])

/-- **Generalized Laplace expansion** along a set `S' ⊆ S` of rows. -/
theorem permOn_split (M : Matrix V V R) {S S' : Finset V} (hS' : S' ⊆ S) (T : Finset V) :
    permOn M S T =
      ∑ T' ∈ T.powerset, permOn M S' T' * permOn M (S \ S') (T \ T') := by
  induction S' using Finset.induction_on generalizing S T with
  | empty =>
    rw [sum_eq_single_of_mem ∅ (empty_mem_powerset T) fun T' _ hT' => by
      simp [permOn_empty_left, hT']]
    simp [permOn_empty_left]
  | @insert a S' ha ih =>
    have haS : a ∈ S := hS' (mem_insert_self a S')
    have hS'sub : S' ⊆ S.erase a := subset_erase.2 ⟨(subset_insert a S').trans hS', ha⟩
    have hsdiff : S \ insert a S' = S.erase a \ S' := by
      ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
    rw [permOn_laplace M haS T, hsdiff]
    simp_rw [ih hS'sub, mul_sum, permOn_laplace M (mem_insert_self a S'), erase_insert ha, sum_mul]
    rw [← sum_sigma (s := T) (t := fun j => (T.erase j).powerset)
      (f := fun x => M a x.1 * (permOn M S' x.2 * permOn M (S.erase a \ S') (T.erase x.1 \ x.2))),
      ← sum_sigma (s := T.powerset) (t := fun T' => T')
      (f := fun y => M a y.2 * permOn M S' (y.1.erase y.2) * permOn M (S.erase a \ S') (T \ y.1))]
    refine sum_nbij' (fun x => ⟨insert x.1 x.2, x.1⟩) (fun y => ⟨y.2, y.1.erase y.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, U⟩ hx
      simp only [mem_sigma, mem_powerset] at hx ⊢
      exact ⟨insert_subset hx.1 (hx.2.trans (erase_subset j T)), mem_insert_self j U⟩
    · rintro ⟨T', j⟩ hy
      simp only [mem_sigma, mem_powerset] at hy ⊢
      exact ⟨hy.1 hy.2, erase_subset_erase j hy.1⟩
    · rintro ⟨j, U⟩ hx
      simp only [mem_sigma, mem_powerset] at hx
      exact Sigma.ext rfl (heq_of_eq (erase_insert fun h => notMem_erase j T (hx.2 h)))
    · rintro ⟨T', j⟩ hy
      simp only [mem_sigma] at hy
      exact Sigma.ext (insert_erase hy.2) (heq_of_eq rfl)
    · rintro ⟨j, U⟩ hx
      simp only [mem_sigma, mem_powerset] at hx
      have hTU : T.erase j \ U = T \ insert j U := by
        ext x; simp only [mem_sdiff, mem_insert, mem_erase, not_or]; tauto
      rw [erase_insert fun h => notMem_erase j T (hx.2 h), hTU, mul_assoc]

open Classical in
/-- **The permanent sum of a sum of two matrices**: choose the rows `S'` taken from `A`, the
columns `T'` they are matched to, and match the remaining rows and columns in `C`. -/
theorem permOn_add (A C : Matrix V V R) (S T : Finset V) :
    permOn (A + C) S T =
      ∑ S' ∈ S.powerset, ∑ T' ∈ T.powerset, permOn A S' T' * permOn C (S \ S') (T \ T') := by
  have hexp : permOn (A + C) S T = ∑ S' ∈ S.powerset,
      permOn (Matrix.of fun i j => if i ∈ S' then A i j else C i j) S T := by
    simp only [permOn, Matrix.add_apply, prod_add, of_apply]
    rw [sum_comm]
    refine sum_congr rfl fun S' hS' => sum_congr rfl fun f _ => ?_
    rw [← prod_sdiff (mem_powerset.1 hS'), mul_comm]
    congr 1
    · exact prod_congr rfl fun i hi => by simp [(mem_sdiff.1 hi).2]
    · exact prod_congr rfl fun i hi => by simp [hi]
  rw [hexp]
  refine sum_congr rfl fun S' hS' => ?_
  rw [permOn_split _ (mem_powerset.1 hS')]
  refine sum_congr rfl fun T' _ => ?_
  congr 1
  · exact permOn_congr fun i hi j _ => by simp [hi]
  · exact permOn_congr fun i hi j _ => by simp [(mem_sdiff.1 hi).2]

/-- The permanent sum from one row to one column is the entry. -/
theorem permOn_singleton (M : Matrix V V R) (i j : V) : permOn M {i} {j} = M i j := by
  rw [permOn_laplace M (mem_singleton_self i)]
  simp [permOn_empty_left]

/-- The permanent sum from one row to a set of columns that is not a singleton vanishes. -/
theorem permOn_singleton_left_eq_zero (M : Matrix V V R) (i : V) {T : Finset V}
    (hT : ∀ j, T ≠ {j}) : permOn M {i} T = 0 := by
  rw [permOn_laplace M (mem_singleton_self i)]
  refine sum_eq_zero fun j hj => ?_
  have hne : T.erase j ≠ ∅ := fun h => hT j (by rw [← insert_erase hj, h]; rfl)
  simp [permOn_empty_left, hne]

/-- The permanent sum between all rows and all columns, with each row `i` matched to `σ i`. -/
theorem permOn_univ_eq_sum (M : Matrix V V R) :
    permOn M univ univ = ∑ σ : Equiv.Perm V, ∏ i, M i (σ i) := by
  rw [← permanent_eq_permOn, ← permanent_transpose]
  rfl

/-- **Reindexing the permanent sum** along an embedding of the rows and one of the columns. -/
theorem permOn_map_map {U : Type*} [Fintype U] [DecidableEq U] (M : Matrix V V R) (g h : U ↪ V)
    (S T : Finset U) :
    permOn M (S.map g) (T.map h) = permOn (of fun x y => M (g x) (h y)) S T := by
  induction S using Finset.induction_on generalizing T with
  | empty => simp [permOn_empty_left]
  | @insert a S ha ih =>
    rw [map_insert, permOn_laplace M (mem_insert_self _ _), erase_insert (by simp [ha]),
      permOn_laplace _ (mem_insert_self a S), erase_insert ha, sum_map]
    refine sum_congr rfl fun b _ => ?_
    rw [← map_erase, ih, of_apply]

/-- Rows whose only possibly nonzero entry lies in a prescribed column: the permanent sum is the
product along the prescription when the columns are exactly the prescribed ones, and `0`
otherwise. -/
private theorem permOn_of_rows_single (N : Matrix V V R) (c : V → V) (Z : Finset V)
    (hc : Set.InjOn c Z) (hN : ∀ z ∈ Z, ∀ j, j ≠ c z → N z j = 0) (T : Finset V) :
    permOn N Z T = if T = Z.image c then ∏ z ∈ Z, N z (c z) else 0 := by
  induction Z using Finset.induction_on generalizing T with
  | empty =>
    rw [permOn_empty_left, image_empty, prod_empty]
  | insert z Z hz ih =>
    have hcz : c z ∉ Z.image c := fun hm => by
      obtain ⟨z', hz', he⟩ := mem_image.1 hm
      exact hz (hc (mem_insert_of_mem hz') (mem_insert_self z Z) he ▸ hz')
    have ih' := ih (hc.mono (by simp)) (fun z' hz' => hN z' (mem_insert_of_mem hz'))
    rw [permOn_laplace N (mem_insert_self z Z), erase_insert hz, image_insert,
      prod_insert hz]
    by_cases hT : c z ∈ T
    · rw [sum_eq_single_of_mem (c z) hT fun j _ hj => by
        rw [hN z (mem_insert_self z Z) j hj, zero_mul], ih']
      have : T.erase (c z) = Z.image c ↔ T = insert (c z) (Z.image c) :=
        ⟨fun he => by rw [← he, insert_erase hT], fun he => by rw [he, erase_insert hcz]⟩
      simp only [this, mul_ite, mul_zero]
    · rw [sum_eq_zero fun j hj => by
        rw [hN z (mem_insert_self z Z) j fun he => hT (he ▸ hj), zero_mul],
        ite_eq_right fun he => hT (by rw [he]; exact mem_insert_self _ _)]

/-- **Prescribing the images of a set of rows.** The permutations `σ` with `σ z = c z` for all `z`
in `Z` contribute the product of the prescribed entries times the permanent sum from the other
rows onto the columns that `c` does not reach. -/
theorem sum_perm_filter_eq_mul_permOn (M : Matrix V V R) (Z : Finset V) (c : V → V)
    (hc : Set.InjOn c Z) :
    ∑ σ : Equiv.Perm V with ∀ z ∈ Z, σ z = c z, ∏ i, M i (σ i) =
      (∏ z ∈ Z, M z (c z)) * permOn M (univ \ Z) (univ \ Z.image c) := by
  classical
  set N : Matrix V V R := of fun i j => if i ∈ Z then (if j = c i then M i j else 0) else M i j
  have hrow : ∀ σ : Equiv.Perm V, ∏ i, N i (σ i) =
      if ∀ z ∈ Z, σ z = c z then ∏ i, M i (σ i) else 0 := fun σ => by
    split_ifs with hσ
    · exact prod_congr rfl fun i _ => by
        by_cases hi : i ∈ Z <;> simp [N, hi, hσ]
    · obtain ⟨z, hz, hne⟩ := not_forall₂.1 hσ
      exact prod_eq_zero (mem_univ z) (by simp [N, hz, hne])
  rw [sum_filter, ← sum_congr rfl fun σ _ => hrow σ, ← permOn_univ_eq_sum,
    permOn_split N (subset_univ Z) univ]
  rw [sum_eq_single_of_mem (Z.image c) (mem_powerset.2 (subset_univ _)) fun T' _ hT' => by
    rw [permOn_of_rows_single N c Z hc (fun z hz j hj => by simp [N, hz, hj]), ite_eq_right hT',
      zero_mul]]
  rw [permOn_of_rows_single N c Z hc (fun z hz j hj => by simp [N, hz, hj]), ite_eq_left rfl]
  congr 1
  · exact prod_congr rfl fun z hz => by simp [N, hz]
  · exact permOn_congr fun i hi j _ => by simp [N, (mem_sdiff.1 hi).2]

/-- Scaling a matrix multiplies the permanent sum by the corresponding power of the scalar. -/
theorem permOn_smul (a : R) (M : Matrix V V R) (S T : Finset V) :
    permOn (a • M) S T = a ^ S.card * permOn M S T := by
  simp only [permOn, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const, ← mul_sum]

/-- Transposing a matrix swaps the row and column sets of its permanent sum. -/
theorem permOn_transpose (M : Matrix V V R) (S T : Finset V) :
    permOn Mᵀ S T = permOn M T S := by
  classical
  let inv (A B : Finset V) (f : V → V) : V → V :=
    if h : Set.BijOn f A B then
      fun t => if ht : t ∈ B then ((h.equiv f).symm ⟨t, ht⟩ : V) else t
    else f
  have hbij {A B : Finset V} {f : V → V} (hf : f ∈ bijOn A B) : Set.BijOn f A B := by
    obtain ⟨hm, hinj, hsurj, -⟩ := mem_bijOn.1 hf
    exact ⟨hm, hinj, hsurj⟩
  have hinv_apply {A B : Finset V} {f : V → V} (hf : f ∈ bijOn A B) {t : V} (ht : t ∈ B) :
      inv A B f t = ((hbij hf).equiv f).symm ⟨t, ht⟩ := by
    simp only [inv, hbij hf, ht, ↓reduceDIte]
  have hinv_left {A B : Finset V} {f : V → V} (hf : f ∈ bijOn A B) {i : V} (hi : i ∈ A) :
      inv A B f (f i) = i := by
    have hfi : f i ∈ B := (mem_bijOn.1 hf).1 i hi
    rw [hinv_apply hf hfi]
    exact congrArg Subtype.val (((hbij hf).equiv f).symm_apply_apply ⟨i, hi⟩)
  have hinv_right {A B : Finset V} {f : V → V} (hf : f ∈ bijOn A B) {t : V} (ht : t ∈ B) :
      f (inv A B f t) = t := by
    rw [hinv_apply hf ht]
    exact congrArg Subtype.val (((hbij hf).equiv f).apply_symm_apply ⟨t, ht⟩)
  have hmem (A B : Finset V) (f : V → V) (hf : f ∈ bijOn A B) :
      inv A B f ∈ bijOn B A := by
    refine mem_bijOn.2 ⟨fun t ht => ?_, fun t₁ ht₁ t₂ ht₂ he => ?_, fun i hi => ?_, fun t ht => ?_⟩
    · rw [hinv_apply hf ht]; exact (((hbij hf).equiv f).symm ⟨t, ht⟩).property
    · rw [← hinv_right hf ht₁, ← hinv_right hf ht₂, he]
    · exact ⟨f i, (mem_bijOn.1 hf).1 i hi, hinv_left hf hi⟩
    · simp only [inv, hbij hf, ht, ↓reduceDIte]
  have hinv (A B : Finset V) (f : V → V) (hf : f ∈ bijOn A B) :
      inv B A (inv A B f) = f := by
    funext x
    by_cases hx : x ∈ A
    · have hfx : f x ∈ B := (mem_bijOn.1 hf).1 x hx
      have h1 := hinv_left (hmem A B f hf) hfx
      rwa [hinv_left hf hx] at h1
    · have h2 : inv B A (inv A B f) x = x := by
        simp only [inv, hbij (hmem A B f hf), hx, ↓reduceDIte]
      exact h2.trans ((mem_bijOn.1 hf).2.2.2 x hx).symm
  refine sum_nbij' (inv S T) (inv T S) (hmem S T) (hmem T S) (hinv S T) (hinv T S) fun f hf => ?_
  refine prod_nbij' f (inv S T f) (fun i hi => (mem_bijOn.1 hf).1 i hi)
    (fun t ht => (mem_bijOn.1 (hmem S T f hf)).1 t ht)
    (fun i hi => hinv_left hf hi) (fun t ht => hinv_right hf ht) fun i hi => ?_
  rw [transpose_apply, hinv_left hf hi]

/-- The permanent sum of a diagonal matrix vanishes unless row and column sets coincide. -/
theorem permOn_diagonal (d : V → R) (S T : Finset V) :
    permOn (diagonal d) S T = if S = T then ∏ i ∈ S, d i else 0 := by
  have h := permOn_of_rows_single (diagonal d) id S Function.injective_id.injOn
    (fun z _ j hj => diagonal_apply_ne d hj.symm) T
  simp only [image_id, id_eq, diagonal_apply_eq, eq_comm (a := T)] at h
  exact h

/-- **Prescribing the images of a set of rows (omitting those rows from the product).** -/
theorem sum_perm_filter_prod_sdiff_eq_permOn (M : Matrix V V R) (Z : Finset V) (c : V → V)
    (hc : Set.InjOn c Z) :
    ∑ σ : Equiv.Perm V with ∀ z ∈ Z, σ z = c z, ∏ i ∈ univ \ Z, M i (σ i) =
      permOn M (univ \ Z) (univ \ Z.image c) := by
  let N : Matrix V V R := of fun i j => if i ∈ Z then 1 else M i j
  have h := sum_perm_filter_eq_mul_permOn N Z c hc
  have h1 : ∏ z ∈ Z, N z (c z) = 1 := prod_eq_one fun z hz => by simp [N, hz]
  have h2 : permOn N (univ \ Z) (univ \ Z.image c) = permOn M (univ \ Z) (univ \ Z.image c) :=
    permOn_congr fun i hi j _ => by simp [N, (mem_sdiff.1 hi).2]
  rw [h1, one_mul, h2] at h
  rw [← h]
  refine sum_congr rfl fun σ _ => ?_
  rw [← prod_sdiff (subset_univ Z)]
  have hZ : ∏ i ∈ Z, N i (σ i) = 1 := prod_eq_one fun i hi => by simp [N, hi]
  rw [hZ, mul_one]
  exact prod_congr rfl fun i hi => by simp [N, (mem_sdiff.1 hi).2]

/-- Laplace expansion along explicit lists of rows and columns: the rows are expanded in list
order, each matched to a remaining column. -/
def permOnList {V R : Type*} [DecidableEq V] [CommSemiring R] (M : V → V → R) :
    List V → List V → R
  | [], [] => 1
  | [], _ :: _ => 0
  | i :: is, cols => (cols.map fun j => M i j * permOnList M is (cols.erase j)).sum

/-- `permOnList` along lists of indices mapped by an embedding reads the matrix through it. -/
theorem permOnList_map {U V R : Type*} [DecidableEq U] [DecidableEq V] [CommSemiring R]
    (M : V → V → R) (g : U ↪ V) (l c : List U) :
    permOnList M (l.map g) (c.map g) = permOnList (fun a b => M (g a) (g b)) l c := by
  induction l generalizing c with
  | nil => cases c <;> rfl
  | cons i is ih =>
    simp only [List.map_cons, permOnList, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, ← ih, List.map_erase g.injective]

/-- A ring homomorphism commutes with `permOn`. -/
theorem map_permOn {S : Type*} [CommSemiring S] (f : R →+* S) (M : Matrix V V R)
    (A B : Finset V) :
    f (permOn M A B) = permOn (M.map f) A B := by
  simp only [permOn, map_sum, map_prod, Matrix.map_apply]

/-- A ring homomorphism commutes with `permOnList`. -/
theorem map_permOnList {V R S : Type*} [DecidableEq V] [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (M : V → V → R) (l c : List V) :
    f (permOnList M l c) = permOnList (fun a b => f (M a b)) l c := by
  induction l generalizing c with
  | nil => cases c <;> simp [permOnList]
  | cons i is ih =>
    simp only [permOnList, map_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, map_mul, ih]

/-- `permOn` is evaluated by `permOnList` on duplicate-free lists of its rows and columns. -/
theorem permOn_eq_permOnList (M : Matrix V V R) (rows cols : List V) (hr : rows.Nodup)
    (hc : cols.Nodup) : permOn M rows.toFinset cols.toFinset = permOnList M rows cols := by
  fun_induction permOnList M rows cols with
  | case1 | case2 => simp [permOn_empty_left]
  | case3 i is cols ih =>
    have hi : i ∈ (i :: is).toFinset := by simp
    rw [permOn_laplace M hi, ← List.sum_toFinset _ hc]
    refine sum_congr rfl fun j hj => ?_
    have hr' := (List.nodup_cons.1 hr)
    have he : ((i :: is).toFinset).erase i = is.toFinset := by
      rw [List.toFinset_cons, erase_insert (by simpa using hr'.1)]
    have hce : cols.toFinset.erase j = (cols.erase j).toFinset := by
      ext x
      simp [hc.mem_erase_iff]
    rw [he, hce, ih _ hr'.2 (hc.erase j)]

/-- For a matrix with entries `0` and `1`, `permOn` counts the bijections along `1`-entries. -/
theorem permOn_eq_card {M : Matrix V V ℤ} (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (S T : Finset V) :
    permOn M S T = ((bijOn S T).filter fun f => ∀ i ∈ S, M i (f i) = 1).card := by
  classical
  rw [permOn, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun f _ => ?_
  split_ifs with h
  · simp [prod_eq_one h]
  · obtain ⟨i, hi, hne⟩ := not_forall₂.1 h
    exact prod_eq_zero hi ((hM i (f i)).resolve_right hne)

end Cslib.ForMathlib.Matrix
