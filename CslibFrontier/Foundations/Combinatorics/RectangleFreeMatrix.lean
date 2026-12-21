/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Data.Matrix.Basic

/-!
# Rectangle-free Boolean matrices and the `2`-rectangle lift

A Boolean matrix `A : Matrix α β Bool` has *weight* `boolMatrixWeight A`, the number of its `true`
entries, and is *`k`-rectangle-free* (`IsRectangleFreeMatrix A k`, or *`k`-free*) when no
`k`-element row set `I` and `k`-element column set `J` form an all-`true` submatrix `I × J`.

Given `A : Matrix α β Bool`, its *`2`-rectangle lift* `twoRectMatrix A` is indexed by `2`-element
subsets `{r : Finset α // #r = 2}` and `{c : Finset β // #c = 2}`, with entry `(r, c)` equal to
`true` precisely when `r × c` is an all-`true` `2 × 2` submatrix of `A`. Following Sergeev
([Sergeev2014ORComplement], Lemmas 1 and 2, p. 2):

* **Dense `2`-rectangle counting**
  (`pow_four_boolMatrixWeight_le_mul_boolMatrixWeight_twoRectMatrix`, Lemma 1): if an `m × m`
  Boolean matrix `A` has weight `|A| ≥ 2 m^{3/2}` (stated in exact integer form as
  `4 * m ^ 3 ≤ |A| ^ 2`), then `|A| ^ 4 ≤ 32 * m ^ 4 * |twoRectMatrix A|`.
* **Minimum-row-degree `2`-rectangle bound**
  (`mul_sub_le_two_mul_choose_mul_boolMatrixWeight_twoRectMatrix`): if every row of `A` has at
  least `d` ones, then
  `(|α| * C(d, 2)) * (|α| * C(d, 2) - C(|β|, 2)) ≤ 2 * C(|β|, 2) * |twoRectMatrix A|`.
* **Rectangle-freeness of the `2`-rectangle lift** (`IsRectangleFreeMatrix.twoRectMatrix`, Lemma 2):
  if `A` is `k`-free, then `twoRectMatrix A` is `(C(k - 1, 2) + 1)`-free.

## Main definitions

* `Cslib.boolMatrixWeight`: the number of `true` entries in a finite Boolean matrix.
* `Cslib.IsRectangleFreeMatrix`: absence of `k × k` all-`true` submatrices (`k`-freeness).
* `Cslib.twoRectMatrix`: the `C(|α|, 2) × C(|β|, 2)` Boolean matrix indicating `2 × 2` all-`true`
  submatrices of `A`.

## Main results

* `Cslib.mul_sub_le_two_mul_choose_mul_boolMatrixWeight_twoRectMatrix`: lower bound on `2 × 2`
  all-`true` rectangles from a uniform lower bound on row weights.
* `Cslib.pow_four_boolMatrixWeight_le_mul_boolMatrixWeight_twoRectMatrix`: Sergeev's Lemma 1,
  `|A| ^ 4 ≤ 32 * m ^ 4 * |twoRectMatrix A|` when `4 * m ^ 3 ≤ |A| ^ 2`.
* `Cslib.IsRectangleFreeMatrix.twoRectMatrix`: Sergeev's Lemma 2, `twoRectMatrix A` is
  `(C(k - 1, 2) + 1)`-free whenever `A` is `k`-free.

## References

* [I. S. Sergeev, *On relative OR-complexity of Boolean matrices and their
  complements*][Sergeev2014ORComplement], Lemmas 1–2, p. 2
-/

public section

namespace Cslib

open Finset

variable {α β α' β' : Type*}

/-- The *weight* `|A|` of a finite Boolean matrix `A`: the number of entries equal to `true`. -/
@[expose] def boolMatrixWeight [Fintype α] [Fintype β] (A : Matrix α β Bool) : ℕ :=
  #(univ.filter fun p : α × β => A p.1 p.2 = true)

/-- The weight of a Boolean matrix is at most the total number of entries. -/
theorem boolMatrixWeight_le_card_mul [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    boolMatrixWeight A ≤ Fintype.card α * Fintype.card β := by
  simpa only [boolMatrixWeight, Fintype.card_prod, card_univ] using
    card_filter_le (univ : Finset (α × β)) fun p => A p.1 p.2 = true

/-- The weights of a Boolean matrix and its entrywise negation sum to `|α| * |β|`. -/
theorem boolMatrixWeight_add_compl [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    boolMatrixWeight A + boolMatrixWeight (A.map (! ·)) = Fintype.card α * Fintype.card β := by
  simpa only [boolMatrixWeight, Matrix.map_apply, Bool.not_eq_true', Bool.not_eq_true,
    card_univ, Fintype.card_prod] using
    card_filter_add_card_filter_not (s := (univ : Finset (α × β))) fun p => A p.1 p.2 = true

/-- The weight of a Boolean matrix equals the sum of its row weights. -/
theorem boolMatrixWeight_eq_sum_row [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    boolMatrixWeight A = ∑ i : α, #(univ.filter fun j : β => A i j = true) := by
  simp only [boolMatrixWeight, card_filter, Fintype.sum_prod_type]

/-- Reindexing rows and columns by equivalences preserves Boolean matrix weight. -/
theorem boolMatrixWeight_reindex [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
    (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α β Bool) :
    boolMatrixWeight (Matrix.reindex e₁ e₂ A) = boolMatrixWeight A :=
  card_equiv (e₁.symm.prodCongr e₂.symm) fun _ => by
    simp only [mem_filter, mem_univ, true_and]
    rfl

/-- A Boolean matrix `A` is *`k`-rectangle-free* (*`k`-free*) if no `k` rows and `k` columns form
an all-`true` `k × k` submatrix ([Sergeev2014ORComplement], p. 1). -/
@[expose] def IsRectangleFreeMatrix (A : Matrix α β Bool) (k : ℕ) : Prop :=
  ∀ (I : Finset α) (J : Finset β), #I = k → #J = k → ¬ (∀ i ∈ I, ∀ j ∈ J, A i j = true)

/-- Every `k`-free matrix has `0 < k`, since the empty `0 × 0` submatrix is vacuously all-`true`. -/
theorem IsRectangleFreeMatrix.pos {A : Matrix α β Bool} {k : ℕ} (hA : IsRectangleFreeMatrix A k) :
    0 < k :=
  Nat.pos_of_ne_zero fun h => hA ∅ ∅ h.symm h.symm fun _ hi => nomatch hi

/-- A `1`-free finite Boolean matrix has weight `0`. -/
theorem IsRectangleFreeMatrix.boolMatrixWeight_eq_zero [Fintype α] [Fintype β]
    {A : Matrix α β Bool} (hA : IsRectangleFreeMatrix A 1) : boolMatrixWeight A = 0 := by
  simp only [boolMatrixWeight, card_eq_zero, filter_eq_empty_iff]
  rintro ⟨i, j⟩ - hij
  exact hA {i} {j} (card_singleton i) (card_singleton j) (by simpa)

/-- Monotonicity in the rectangle threshold: a `k`-free matrix is `k'`-free for all `k ≤ k'`. -/
theorem IsRectangleFreeMatrix.mono {A : Matrix α β Bool} {k k' : ℕ}
    (hA : IsRectangleFreeMatrix A k) (hk : k ≤ k') : IsRectangleFreeMatrix A k' := by
  intro I J hI hJ hall
  obtain ⟨I', hI'sub, hI'card⟩ := exists_subset_card_eq (s := I) (hI ▸ hk)
  obtain ⟨J', hJ'sub, hJ'card⟩ := exists_subset_card_eq (s := J) (hJ ▸ hk)
  exact hA I' J' hI'card hJ'card fun i hi j hj => hall i (hI'sub hi) j (hJ'sub hj)

/-- Reindexing rows and columns preserves `k`-rectangle-freeness. -/
theorem isRectangleFreeMatrix_reindex (e₁ : α ≃ α') (e₂ : β ≃ β') (A : Matrix α β Bool) (k : ℕ) :
    IsRectangleFreeMatrix (Matrix.reindex e₁ e₂ A) k ↔ IsRectangleFreeMatrix A k := by
  refine ⟨fun h I J hI hJ hall => h (I.map e₁.toEmbedding) (J.map e₂.toEmbedding)
      (by simp [hI]) (by simp [hJ]) fun _ hi _ hj =>
        hall _ (mem_map_equiv.mp hi) _ (mem_map_equiv.mp hj),
    fun h I J hI hJ hall => h (I.map e₁.symm.toEmbedding) (J.map e₂.symm.toEmbedding)
      (by simp [hI]) (by simp [hJ]) fun _ hi _ hj => by
        simpa [Equiv.symm_apply_apply] using
          hall _ (mem_map_equiv.mp hi) _ (mem_map_equiv.mp hj)⟩

/-- The number of `2`-element subsets of a finite type `α` is `C(|α|, 2)`. -/
theorem card_twoSubsets [Fintype α] :
    Fintype.card {s : Finset α // #s = 2} = (Fintype.card α).choose 2 := by
  rw [Fintype.card_subtype, ← card_univ, ← card_powersetCard]
  exact congrArg card (Finset.ext fun _ => by simp)

/-- Sergeev's *`2`-rectangle lift* of `A : Matrix α β Bool`, indexed by `2`-element subsets of `α`
and `β`, with entry `(r, c)` equal to `true` iff `r × c` is an all-`true` `2 × 2` submatrix of `A`
([Sergeev2014ORComplement], p. 2). -/
@[expose] def twoRectMatrix (A : Matrix α β Bool) :
    Matrix {r : Finset α // #r = 2} {c : Finset β // #c = 2} Bool :=
  Matrix.of fun r c => @decide (∀ (i) (_ : i ∈ r.val) (j) (_ : j ∈ c.val), A i j = true)
    (Finset.decidableDforallFinset (_hp := fun _ _ => Finset.decidableDforallFinset))

/-- Entry characterization of `twoRectMatrix`. -/
@[simp] theorem twoRectMatrix_apply (A : Matrix α β Bool)
    (r : {r : Finset α // #r = 2}) (c : {c : Finset β // #c = 2}) :
    twoRectMatrix A r c = true ↔ ∀ i ∈ r.val, ∀ j ∈ c.val, A i j = true := by
  simp only [twoRectMatrix, Matrix.of_apply, decide_eq_true_eq]

private theorem two_mul_choose_two_add (d : ℕ) : 2 * d.choose 2 + d = d ^ 2 := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd]
  cases d <;> grind

private theorem sq_sum_le_card_mul_two_mul_sum_choose_two_add {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    (∑ i, f i) ^ 2 ≤ Fintype.card ι * (2 * (∑ i, (f i).choose 2) + ∑ i, f i) := by
  have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := f)
  rw [card_univ, Nat.cast_id] at h
  exact h.trans_eq (by simp only [← two_mul_choose_two_add, sum_add_distrib, ← mul_sum])

private theorem card_twoSubsets_subset [Fintype α] [DecidableEq α] (S : Finset α) :
    #(univ.filter fun r : {r : Finset α // #r = 2} => r.val ⊆ S) = (#S).choose 2 := by
  rw [← card_powersetCard 2 S]
  exact card_bij (fun r _ => r.val)
    (fun r hr => mem_powersetCard.mpr ⟨(mem_filter.mp hr).2, r.property⟩)
    (fun _ _ _ _ => Subtype.ext) fun s hs =>
      ⟨⟨s, (mem_powersetCard.mp hs).2⟩, by simpa using (mem_powersetCard.mp hs).1, rfl⟩

/-- Core Cauchy–Schwarz step counting `2 × 2` rectangles via `σ = ∑ i, C(a_i, 2)`. -/
private theorem rowPairSum_mul_sub_le_two_mul_choose_mul_boolMatrixWeight_twoRectMatrix
    [Fintype α] [Fintype β] (A : Matrix α β Bool) :
    (∑ i : α, (#(univ.filter fun j : β => A i j = true)).choose 2) *
        ((∑ i : α, (#(univ.filter fun j : β => A i j = true)).choose 2) -
          (Fintype.card β).choose 2) ≤
      2 * (Fintype.card β).choose 2 * boolMatrixWeight (twoRectMatrix A) := by
  classical
  let colCov : {c : Finset β // #c = 2} → Finset α :=
    fun c => univ.filter fun i : α => ∀ j ∈ c.val, A i j = true
  have hsum_b : ∑ c : {c : Finset β // #c = 2}, #(colCov c) =
      ∑ i : α, (#(univ.filter fun j : β => A i j = true)).choose 2 := by
    simp_rw [← card_twoSubsets_subset, colCov, card_filter]
    rw [sum_comm]
    simp only [subset_iff, mem_filter, mem_univ, true_and]
    congr!
  have hsum_B : ∑ c : {c : Finset β // #c = 2}, (#(colCov c)).choose 2 =
      boolMatrixWeight (twoRectMatrix A) := by
    simp_rw [← card_twoSubsets_subset]
    simp only [boolMatrixWeight, card_filter, Fintype.sum_prod_type_right, twoRectMatrix_apply,
      colCov, subset_iff, mem_filter, mem_univ, true_and]
  have hcs := sq_sum_le_card_mul_two_mul_sum_choose_two_add (fun c => #(colCov c))
  rw [card_twoSubsets, hsum_b, hsum_B] at hcs
  rw [Nat.mul_sub_left_distrib, tsub_le_iff_right]
  linarith only [hcs]

/-- If every row of `A : Matrix α β Bool` has at least `d` entries equal to `true`, then
`(|α| * C(d, 2)) * (|α| * C(d, 2) - C(|β|, 2)) ≤
  2 * C(|β|, 2) * boolMatrixWeight (twoRectMatrix A)`. -/
theorem mul_sub_le_two_mul_choose_mul_boolMatrixWeight_twoRectMatrix [Fintype α] [Fintype β]
    (A : Matrix α β Bool) {d : ℕ}
    (hd : ∀ i : α, d ≤ #(univ.filter fun j : β => A i j = true)) :
    (Fintype.card α * d.choose 2) * (Fintype.card α * d.choose 2 - (Fintype.card β).choose 2) ≤
      2 * (Fintype.card β).choose 2 * boolMatrixWeight (twoRectMatrix A) := by
  have hle : Fintype.card α * d.choose 2 ≤
      ∑ i : α, (#(univ.filter fun j : β => A i j = true)).choose 2 := by
    simpa only [sum_const, card_univ, smul_eq_mul] using
      sum_le_sum fun i (_ : i ∈ univ) => Nat.choose_le_choose 2 (hd i)
  exact (Nat.mul_le_mul hle (Nat.sub_le_sub_right hle _)).trans
    (rowPairSum_mul_sub_le_two_mul_choose_mul_boolMatrixWeight_twoRectMatrix A)

/-- **Sergeev's Lemma 1** ([Sergeev2014ORComplement], p. 2): every `m × m` Boolean matrix `A`
(`m = |α|`) with weight `|A| ≥ 2 m^{3/2}` (stated in exact integer form as `4 * m ^ 3 ≤ |A| ^ 2`)
satisfies `|A| ^ 4 ≤ 32 * m ^ 4 * boolMatrixWeight (twoRectMatrix A)`. -/
theorem pow_four_boolMatrixWeight_le_mul_boolMatrixWeight_twoRectMatrix [Fintype α]
    (A : Matrix α α Bool) (hA : 4 * Fintype.card α ^ 3 ≤ boolMatrixWeight A ^ 2) :
    boolMatrixWeight A ^ 4 ≤ 32 * Fintype.card α ^ 4 * boolMatrixWeight (twoRectMatrix A) := by
  set m := Fintype.card α
  set W := boolMatrixWeight A
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp [show W = 0 by simpa [W, m, hm0] using boolMatrixWeight_le_card_mul A]
  set σ := ∑ i : α, (#(univ.filter fun j : α => A i j = true)).choose 2
  have hcs_a : W ^ 2 ≤ m * (2 * σ + W) := by
    simpa only [W, boolMatrixWeight_eq_sum_row A] using
      sq_sum_le_card_mul_two_mul_sum_choose_two_add
        fun i => #(univ.filter fun j : α => A i j = true)
  have h2m_le_W : 2 * m ≤ W := by
    nlinarith [Nat.pow_le_pow_right hm_pos (show 2 ≤ 3 by decide)]
  have hW_sigma : W ^ 2 ≤ 4 * m * σ := by nlinarith
  have hm2_le_sigma : m ^ 2 ≤ σ := by nlinarith
  have h2n := two_mul_choose_two_add m
  have hrow : σ * (σ - m.choose 2) ≤ 2 * m.choose 2 * boolMatrixWeight (twoRectMatrix A) :=
    rowPairSum_mul_sub_le_two_mul_choose_mul_boolMatrixWeight_twoRectMatrix A
  have hsigma2 : σ ^ 2 ≤ 2 * m ^ 2 * boolMatrixWeight (twoRectMatrix A) := by
    have : σ ≤ 2 * (σ - m.choose 2) := by omega
    nlinarith
  nlinarith [Nat.pow_le_pow_left hW_sigma 2]

private theorem le_card_biUnion_of_card_twoSubsets [DecidableEq α]
    {R : Finset {r : Finset α // #r = 2}} {k : ℕ} (hR : #R = (k - 1).choose 2 + 1) :
    k ≤ #(R.biUnion Subtype.val) := by
  by_contra hlt
  have hinj : #R ≤ (#(R.biUnion Subtype.val)).choose 2 := by
    rw [← card_powersetCard]
    exact card_le_card_of_injOn Subtype.val
      (fun r hr => mem_powersetCard.mpr ⟨subset_biUnion_of_mem _ hr, r.property⟩)
      fun _ _ _ _ => Subtype.ext
  have := hinj.trans (Nat.choose_le_choose 2 (show #(R.biUnion Subtype.val) ≤ k - 1 by omega))
  omega

/-- **Sergeev's Lemma 2** ([Sergeev2014ORComplement], p. 2): if `A : Matrix α β Bool` is `k`-free,
then its `2`-rectangle lift `twoRectMatrix A` is `(C(k - 1, 2) + 1)`-free. -/
theorem IsRectangleFreeMatrix.twoRectMatrix {A : Matrix α β Bool} {k : ℕ}
    (hA : IsRectangleFreeMatrix A k) :
    IsRectangleFreeMatrix (Cslib.twoRectMatrix A) ((k - 1).choose 2 + 1) := by
  classical
  intro R C hR hC hall
  obtain ⟨I, hIsub, hIcard⟩ := exists_subset_card_eq (le_card_biUnion_of_card_twoSubsets hR)
  obtain ⟨J, hJsub, hJcard⟩ := exists_subset_card_eq (le_card_biUnion_of_card_twoSubsets hC)
  refine hA I J hIcard hJcard fun i hi j hj => ?_
  obtain ⟨r, hrR, hir⟩ := mem_biUnion.mp (hIsub hi)
  obtain ⟨c, hcC, hjc⟩ := mem_biUnion.mp (hJsub hj)
  exact (twoRectMatrix_apply A r c).mp (hall r hrR c hcC) i hir j hjc

end Cslib
