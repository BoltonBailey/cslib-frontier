/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PivotRelations.Tuples

/-!
# Pivot relations from queries on tuples of points

The pivots and the relations of a set `S` of points over `𝔽₂` (`IsPivotData`) can be read off
statements of the form "there are `r` points of `S` such that …", the existential statements an `NP`
oracle answers (Leitmeir, *Functional NP query compression is equivalent to P = NP*, Lemma 3).
With `rho c` the largest number of points of `S` independent on the columns `≤ c`:

* `QRank S n r`: `r` points of `S` are independent on the first `n` columns;
* `QPiv S c r`: `r` independent points of `S` whose column `c` is not a combination of the earlier
  columns;
* `QRel S c q r`: `r` independent points of `S` whose column `c` is a combination of earlier pivot
  columns of the points with coefficient `1` at `q`.

A tuple with `rho c` independent points cannot be extended, so it spans the points of `S`
(`Cslib.BitString.PivotRelations.IsMax.span`): the column dependencies of the tuple are those of
`S`, and its pivots and relations (computable from the tuple alone) are those of `S`.

## Main definitions

* `Cslib.BitString.PivotRelations.QRank`, `Cslib.BitString.PivotRelations.QPiv`,
  `Cslib.BitString.PivotRelations.QRel`: the three kinds of existence queries.
* `Cslib.BitString.PivotRelations.rho`: the largest number of independent points of `S` on the
  columns `≤ c` (below `T`).
* `Cslib.BitString.PivotRelations.IsMax`: a tuple of `rho` independent points of `S`.
* `Cslib.BitString.PivotRelations.pivQ`, `Cslib.BitString.PivotRelations.relQ`: the pivots and the
  relations read from the answers at the maximal size.

## Main results

* `Cslib.BitString.PivotRelations.IsMax.span`: a maximal tuple spans the points of `S`.

* `Cslib.BitString.PivotRelations.isPivotData_pivQ_relQ`: the answers to `QPiv` and `QRel` at the
  maximal size `rho` are pivot data of `S`.

## References

* [L. Leitmeir, *Functional NP Query Compression Is Equivalent to P = NP*][Leitmeir2026]
-/

@[expose] public section

open Finset

namespace Cslib.BitString.PivotRelations

/-- The first `r` rows of `X` are points of `S`. -/
def TupleIn (S : Set (ℕ → Bool)) (r : ℕ) (X : ℕ → ℕ → Bool) : Prop := ∀ i < r, X i ∈ S

/-- Column `j` is a combination of the earlier columns on the first `r` rows of `X`. -/
def ColDepX (X : ℕ → ℕ → Bool) (r j : ℕ) : Prop :=
  ∃ y : ℕ → Bool, ∀ i < r, X i j = dotTo j y (X i)

/-- `r` points of `S` that are independent on the first `n` columns exist. -/
def QRank (S : Set (ℕ → Bool)) (n r : ℕ) : Prop := ∃ X, TupleIn S r X ∧ IndepOn n r X

/-- `r` points of `S`, independent on the first `c + 1` columns, whose column `c` is not a
combination of the earlier columns, exist. -/
def QPiv (S : Set (ℕ → Bool)) (c r : ℕ) : Prop :=
  ∃ X, TupleIn S r X ∧ IndepOn (c + 1) r X ∧ ¬ ColDepX X r c

/-- `r` points of `S`, independent on the first `c + 1` columns, whose column `c` is the
combination of earlier columns that are pivots of the points, with coefficient `1` at `q`. -/
def QRel (S : Set (ℕ → Bool)) (c q r : ℕ) : Prop :=
  ∃ X, TupleIn S r X ∧ IndepOn (c + 1) r X ∧ ∃ y : ℕ → Bool,
    (∀ j, y j = true → j < c ∧ ¬ ColDepX X r j) ∧ y q = true ∧
      ∀ i < r, X i c = dotTo c y (X i)

/-- The rank of the points of `S` on the first `c + 1` columns, found as the largest size of an
independent tuple (at most `T`). -/
noncomputable def rho (S : Set (ℕ → Bool)) (T c : ℕ) : ℕ :=
  open Classical in Nat.findGreatest (QRank S (c + 1)) T

/-- The empty tuple is independent. -/
theorem qRank_zero (S : Set (ℕ → Bool)) (n : ℕ) : QRank S n 0 :=
  ⟨fun _ _ => false, fun _ hi => absurd hi (Nat.not_lt_zero _),
    fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

variable {S : Set (ℕ → Bool)} {T c : ℕ}

/-- Tuples of `rho` independent points exist. -/
theorem qRank_rho : QRank S (c + 1) (rho S T c) := by
  classical
  unfold rho
  exact Nat.findGreatest_spec (P := QRank S (c + 1)) (Nat.zero_le T) (qRank_zero S (c + 1))

/-- No independent tuple (of size at most `T`) is larger than `rho`. -/
theorem le_rho {k : ℕ} (hk : QRank S (c + 1) k) (hkT : k ≤ T) : k ≤ rho S T c := by
  classical
  unfold rho
  exact Nat.le_findGreatest (P := QRank S (c + 1)) hkT hk

/-- A tuple of points of `S` with `rho` rows independent on the first `c + 1` columns. -/
def IsMax (S : Set (ℕ → Bool)) (T c : ℕ) (X : ℕ → ℕ → Bool) : Prop :=
  TupleIn S (rho S T c) X ∧ IndepOn (c + 1) (rho S T c) X

/-- A maximal tuple exists. -/
theorem exists_isMax : ∃ X, IsMax S T c X := by
  obtain ⟨X, h1, h2⟩ := qRank_rho (S := S) (T := T) (c := c)
  exact ⟨X, h1, h2⟩

/-- A maximal tuple cannot be extended by any point. -/
theorem IsMax.not_snoc (hc : c < T) {X : ℕ → ℕ → Bool} (hX : IsMax S T c X) {s : ℕ → Bool}
    (hs : s ∈ S) : ¬ IndepOn (c + 1) (rho S T c + 1) (Function.update X (rho S T c) s) := by
  intro hind
  have hq : QRank S (c + 1) (rho S T c + 1) := by
    refine ⟨Function.update X (rho S T c) s, fun i hi => ?_, hind⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hir | rfl
    · rw [Function.update_of_ne hir.ne]
      exact hX.1 i hir
    · rw [Function.update_self]
      exact hs
  have hle : rho S T c + 1 ≤ c + 1 := hind.card_le
  have := le_rho (T := T) hq (by omega)
  omega

/-- **A maximal tuple spans the points on the first columns.** -/
theorem IsMax.span (hc : c < T) {X : ℕ → ℕ → Bool} (hX : IsMax S T c X) :
    ∀ s ∈ S, ∃ μ : ℕ → Bool, ∀ l < c + 1, s l = ∑ k ∈ range (rho S T c), μ k * X k l :=
  exists_comb_of_maximal hX.2 fun _ hs => hX.not_snoc hc hs

/-- **Column dependence of the points is that of a maximal tuple.** -/
theorem IsMax.colDep_iff (hc : c < T) {X : ℕ → ℕ → Bool} (hX : IsMax S T c X) {j : ℕ}
    (hj : j ≤ c) : ColDep S j ↔ ColDepX X (rho S T c) j := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, fun i hi => hy _ (hX.1 i hi)⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, transfer_rel (Nat.lt_succ_of_le hj) (hX.span hc) hy⟩


open Classical in
/-- The pivot indicator read off the tuple queries. -/
noncomputable def pivQ (S : Set (ℕ → Bool)) (T c : ℕ) : Bool := decide (QPiv S c (rho S T c))

open Classical in
/-- The relation coefficients read off the tuple queries. -/
noncomputable def relQ (S : Set (ℕ → Bool)) (T c q : ℕ) : Bool :=
  decide (q < c ∧ QRel S c q (rho S T c))

/-- The pivot query is true exactly at the pivots of the points. -/
theorem pivQ_eq_true_iff (hc : c < T) : pivQ S T c = true ↔ ¬ ColDep S c := by
  classical
  simp only [pivQ, decide_eq_true_eq]
  constructor
  · rintro ⟨X, hin, hind, hnd⟩ hdep
    exact hnd ((IsMax.colDep_iff hc ⟨hin, hind⟩ le_rfl).1 hdep)
  · intro hnd
    obtain ⟨X, hX⟩ := exists_isMax (S := S) (T := T) (c := c)
    exact ⟨X, hX.1, hX.2, fun hd => hnd ((hX.colDep_iff hc le_rfl).2 hd)⟩

/-- The relation queries read off the unique relation of a dependent column. -/
theorem relQ_eq_true_iff (hc : c < T) {y : ℕ → Bool}
    (hy : ∀ q, y q = true → q < c ∧ ¬ ColDep S q) (hrel : ∀ s ∈ S, s c = dotTo c y s) (q : ℕ) :
    relQ S T c q = true ↔ y q = true := by
  classical
  simp only [relQ, decide_eq_true_eq]
  constructor
  · rintro ⟨hqc, X, hin, hind, y', hy', hy'q, hrel'⟩
    have hX : IsMax S T c X := ⟨hin, hind⟩
    have hy's : ∀ q, y' q = true → q < c ∧ ¬ ColDep S q := fun j hj =>
      ⟨(hy' j hj).1, fun hd => (hy' j hj).2
        ((hX.colDep_iff hc (by have := (hy' j hj).1; omega)).1 hd)⟩
    have hrels : ∀ s ∈ S, s c = dotTo c y' s := transfer_rel (Nat.lt_succ_self c) (hX.span hc) hrel'
    rw [unique_pivot_relation hy hy's hrel hrels q]
    exact hy'q
  · intro hq
    refine ⟨(hy q hq).1, ?_⟩
    obtain ⟨X, hX⟩ := exists_isMax (S := S) (T := T) (c := c)
    exact ⟨X, hX.1, hX.2, y, fun j hj => ⟨(hy j hj).1, fun hd =>
      (hy j hj).2 ((hX.colDep_iff hc (by have := (hy j hj).1; omega)).2 hd)⟩, hq,
      fun i hi => hrel (X i) (hX.1 i hi)⟩

/-- **The tuple queries determine the pivot data.** Read the pivots and the relation coefficients of
a set of points off the queries `QPiv` and `QRel` at the maximal tuple size `rho`. -/
theorem isPivotData_pivQ_relQ (S : Set (ℕ → Bool)) (T : ℕ) :
    IsPivotData S T (pivQ S T) (relQ S T) := by
  refine ⟨fun q hq hP => (pivQ_eq_true_iff hq).1 hP, fun c hc hPc s hs => ?_, fun c hc q hq => ?_⟩
  · have hdep : ColDep S c := by
      by_contra hnd
      exact absurd ((pivQ_eq_true_iff hc).2 hnd) (by simp [hPc])
    obtain ⟨y, hy, hrel⟩ := exists_pivot_supported hdep
    have : relQ S T c = y := funext fun q => Bool.eq_iff_iff.2 (relQ_eq_true_iff hc hy hrel q)
    rw [this]
    exact hrel s hs
  · classical
    simp only [relQ, decide_eq_true_eq] at hq
    obtain ⟨hqc, X, hin, hind, y, hy, hyq, _⟩ := hq
    have hX : IsMax S T c X := ⟨hin, hind⟩
    have hq1 : ¬ ColDep S q := fun hd =>
      (hy q hyq).2 ((hX.colDep_iff hc (by have := (hy q hyq).1; omega)).1 hd)
    exact ⟨(pivQ_eq_true_iff (by omega)).2 hq1, hqc⟩

end Cslib.BitString.PivotRelations
