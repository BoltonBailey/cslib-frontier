/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PivotRelations
import Mathlib.Algebra.BigOperators.Fin

/-!
# Independent tuples and pivot relations over `𝔽₂`

Tuples of vectors over `𝔽₂` (rows `X 0, X 1, …` as functions `ℕ → Bool`), independent on the first
`n` columns when no row is a combination of the rows before it (`IndepOn`). The facts about them
that the pivot relations of a set of points need, in the Boolean ring and without rank theory: an
independent tuple has at most as many rows as columns (counting the `2 ^ r` combinations), an
independent tuple of points of `S` that no point of `S` extends spans `S` on the first `n` columns,
and a dependent column is a combination of earlier pivot columns, in a unique way.

## Main definitions

* `Cslib.BitString.PivotRelations.RowDep`: a row is a combination of the earlier rows.
* `Cslib.BitString.PivotRelations.IndepOn`: the first `r` rows are independent on the first `n`
  columns.

## Main results

* `Cslib.BitString.PivotRelations.IndepOn.card_le`: an independent tuple has at most as many rows
  as columns.
* `Cslib.BitString.PivotRelations.exists_comb_of_maximal`: a maximal independent tuple of points
  of `S` spans `S` on the first `n` columns.
* `Cslib.BitString.PivotRelations.transfer_rel`: the relations among the columns of a spanning
  tuple are those of `S`.
* `Cslib.BitString.PivotRelations.exists_pivot_supported`: a dependent column is a combination of
  earlier pivot columns.
* `Cslib.BitString.PivotRelations.unique_pivot_relation`: that combination is unique.

## References

* [L. Leitmeir, *Functional NP Query Compression Is Equivalent to P = NP*][Leitmeir2026]
-/

@[expose] public section

open Finset

namespace Cslib.BitString.PivotRelations

/-- Row `i` of the tuple `X` (rows `X 0, X 1, …`) is a combination of the earlier rows on the first
`n` columns. -/
def RowDep (n : ℕ) (X : ℕ → ℕ → Bool) (i : ℕ) : Prop :=
  ∃ μ : ℕ → Bool, ∀ l < n, X i l = ∑ k ∈ range i, μ k * X k l

/-- The first `r` rows of `X` are independent on the first `n` columns: none is a combination of
the rows before it. -/
def IndepOn (n r : ℕ) (X : ℕ → ℕ → Bool) : Prop := ∀ i < r, ¬ RowDep n X i

/-- Extending a function on `Fin r` by `false`. -/
private def extFin {r : ℕ} (μ : Fin r → Bool) (i : ℕ) : Bool :=
  if hi : i < r then μ ⟨i, hi⟩ else false

private theorem sum_fin_eq_sum_range {r : ℕ} (μ : Fin r → Bool) (g : ℕ → Bool) :
    ∑ i : Fin r, μ i * g i = ∑ i ∈ range r, extFin μ i * g i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => extFin μ i * g i) r]
  refine sum_congr rfl fun i _ => ?_
  simp [extFin]

/-- **An independent tuple has at most as many rows as columns.** -/
theorem IndepOn.card_le {n r : ℕ} {X : ℕ → ℕ → Bool} (h : IndepOn n r X) : r ≤ n := by
  classical
  let f : (Fin r → Bool) → (Fin n → Bool) := fun μ l => ∑ i : Fin r, μ i * X i l
  have hf : Function.Injective f := by
    intro μ μ' hμ
    by_contra hne
    let d : ℕ → Bool := fun i => extFin μ i + extFin μ' i
    have hd : ∀ i, d i = true → i < r := by
      intro i hi
      by_contra hir
      have h1 : extFin μ i = false := by simp [extFin, hir]
      have h2 : extFin μ' i = false := by simp [extFin, hir]
      simp only [d, h1, h2] at hi
      revert hi
      decide
    have hex : ∃ i, d i = true := by
      by_contra hno
      refine hne (funext fun i => ?_)
      have h1 : d i = false := by
        by_contra hh
        exact hno ⟨i, by simpa using hh⟩
      have : extFin μ i = extFin μ' i := (add_eq_false_iff _ _).1 h1
      simpa [extFin, i.isLt] using this
    obtain ⟨q, hq, hlast⟩ := exists_last hd hex
    have hqr := hd q hq
    have hsum : ∀ l < n, ∑ i ∈ range r, d i * X i l = false := by
      intro l hl
      have h1 := congrFun hμ ⟨l, hl⟩
      have e1 := sum_fin_eq_sum_range μ (fun i => X i l)
      have e2 := sum_fin_eq_sum_range μ' (fun i => X i l)
      have h3 : ∑ i ∈ range r, extFin μ i * X i l = ∑ i ∈ range r, extFin μ' i * X i l := by
        rw [← e1, ← e2]
        exact h1
      simp only [d, add_mul, sum_add_distrib]
      exact (add_eq_false_iff _ _).2 h3
    refine h q hqr ⟨d, fun l hl => ?_⟩
    have h1 : ∑ i ∈ range r, d i * X i l = ∑ i ∈ range (q + 1), d i * X i l := by
      refine (sum_subset (range_subset_range.2 (Nat.succ_le_of_lt hqr)) fun p _ hp => ?_).symm
      have : d p = false := hlast p (by simp only [mem_range] at hp; omega)
      simp [this, Bool.zero_eq_false, Bool.mul_eq_and]
    have h2 := hsum l hl
    rw [h1, sum_range_succ, hq] at h2
    have := (add_eq_false_iff _ _).1 h2
    simpa [Bool.mul_eq_and] using this.symm
  have := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

/-- A vector outside the span of an independent tuple extends it. -/
theorem IndepOn.snoc {n r : ℕ} {X : ℕ → ℕ → Bool} {v : ℕ → Bool} (h : IndepOn n r X)
    (hv : ¬ ∃ μ : ℕ → Bool, ∀ l < n, v l = ∑ k ∈ range r, μ k * X k l) :
    IndepOn n (r + 1) (Function.update X r v) := by
  intro i hi ⟨μ, hμ⟩
  have hup : ∀ k < r, Function.update X r v k = X k := fun k hk => Function.update_of_ne hk.ne _ _
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hir | rfl
  · refine h i hir ⟨μ, fun l hl => ?_⟩
    have := hμ l hl
    rw [hup i hir] at this
    rw [this]
    exact sum_congr rfl fun k hk' => by rw [hup k (lt_trans (mem_range.1 hk') hir)]
  · refine hv ⟨μ, fun l hl => ?_⟩
    have := hμ l hl
    rw [Function.update_self] at this
    rw [this]
    exact sum_congr rfl fun k hk' => by rw [hup k (mem_range.1 hk')]

/-- **A maximal independent tuple spans.** -/
theorem exists_comb_of_maximal {S : Set (ℕ → Bool)} {n r : ℕ} {X : ℕ → ℕ → Bool}
    (hX : IndepOn n r X) (hmax : ∀ s ∈ S, ¬ IndepOn n (r + 1) (Function.update X r s)) :
    ∀ s ∈ S, ∃ μ : ℕ → Bool, ∀ l < n, s l = ∑ k ∈ range r, μ k * X k l := by
  intro s hs
  by_contra hcon
  exact hmax s hs (hX.snoc hcon)

/-- **Relations transfer from a spanning tuple.** -/
theorem transfer_rel {S : Set (ℕ → Bool)} {X : ℕ → ℕ → Bool} {n r j : ℕ} (hj : j < n)
    (hspan : ∀ s ∈ S, ∃ μ : ℕ → Bool, ∀ l < n, s l = ∑ k ∈ range r, μ k * X k l)
    {y : ℕ → Bool} (hy : ∀ i < r, X i j = dotTo j y (X i)) : ∀ s ∈ S, s j = dotTo j y s := by
  intro s hs
  obtain ⟨μ, hμ⟩ := hspan s hs
  have h2 : dotTo j y s = ∑ k ∈ range r, μ k * dotTo j y (X k) := by
    unfold dotTo
    have : ∀ q ∈ range j, y q * s q = ∑ k ∈ range r, μ k * (y q * X k q) := by
      intro q hq
      rw [hμ q (lt_trans (mem_range.1 hq) hj), mul_sum]
      exact sum_congr rfl fun k _ => by rw [mul_left_comm]
    rw [sum_congr rfl this, sum_comm]
    exact sum_congr rfl fun k _ => by rw [mul_sum]
  rw [hμ j hj, h2]
  exact sum_congr rfl fun k hk => by rw [← hy k (mem_range.1 hk)]


/-- **A dependent column is a combination of earlier pivot columns.** -/
theorem exists_pivot_supported {S : Set (ℕ → Bool)} {j : ℕ} (hdep : ColDep S j) :
    ∃ y : ℕ → Bool, (∀ q, y q = true → q < j ∧ ¬ ColDep S q) ∧
      ∀ s ∈ S, s j = dotTo j y s := by
  obtain ⟨K, hK⟩ := exists_pivotData S j
  obtain ⟨y0, hy0⟩ := hdep
  refine ⟨reduced j (pivInd S) K y0, fun q hq => ?_, fun s hs => ?_⟩
  · obtain ⟨hP, hqj⟩ := reduced_supp hq
    exact ⟨hqj, pivInd_eq_true.1 hP⟩
  · exact (hy0 s hs).trans (dotTo_eq_red hK.supp (relHolds_of_mem hK hs) y0)

/-- **The relation of a dependent column on pivot columns is unique.** -/
theorem unique_pivot_relation {S : Set (ℕ → Bool)} {c : ℕ} {y y' : ℕ → Bool}
    (hy : ∀ q, y q = true → q < c ∧ ¬ ColDep S q) (hy' : ∀ q, y' q = true → q < c ∧ ¬ ColDep S q)
    (h : ∀ s ∈ S, s c = dotTo c y s) (h' : ∀ s ∈ S, s c = dotTo c y' s) : ∀ q, y q = y' q := by
  have hd : ∀ q, (y q + y' q) = true → q < c ∧ ¬ ColDep S q := by
    intro q hq
    by_cases h1 : y q = true
    · exact hy q h1
    · have h2 : y' q = true := by
        by_contra h2
        simp only [Bool.not_eq_true] at h1 h2
        simp only [h1, h2] at hq
        revert hq
        decide
      exact hy' q h2
  have hz := eq_false_of_pivot_supported hd (fun s hs => by
    have : dotTo c (fun q => y q + y' q) s = dotTo c y s + dotTo c y' s := by
      unfold dotTo
      rw [← sum_add_distrib]
      exact sum_congr rfl fun q _ => by rw [add_mul]
    rw [this, ← h s hs, ← h' s hs]
    exact add_eq_false_iff _ _ |>.2 rfl)
  exact fun q => (add_eq_false_iff _ _).1 (hz q)

end Cslib.BitString.PivotRelations
