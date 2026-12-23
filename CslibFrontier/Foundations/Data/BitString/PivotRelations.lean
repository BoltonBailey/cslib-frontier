/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.BigOperators.Fin

/-!
# Pivot relations of a set of lifted points over `𝔽₂`

Let `S` be a set of vectors in `𝔽₂ ^ T` (represented as functions `ℕ → Bool`, read below `T`),
for instance the satisfying assignments of a Boolean formula with a leading constant coordinate
`1`. A column `j` is a *pivot* of `S` if it is not a combination of the earlier columns on `S`; the
other columns are combinations of earlier pivots, with unique coefficients. These *pivot
relations* are the reduced row echelon form of the span of `S`, read column by column (Leitmeir,
*Functional NP query compression is equivalent to P = NP*, Lemma 3). Every point of `S`
satisfies all of them (`relHolds_of_mem`); the vectors that satisfy all of them form the span of
`S` (for points lifted by a constant coordinate `1`, the affine hull), a fact that is not needed
and not formalized here.

`Cslib.BitString.PivotRelations.IsPivotData S T P K` says that `P` marks the pivots below `T` and
that `K c q` are the coefficients of the relation of the non-pivot column `c`. Everything is
elementary: sums over `Finset.range T` in the Boolean ring, no rank theory.

## Main definitions

* `Cslib.BitString.PivotRelations.dotTo`: the dot product of the first `n` coordinates.
* `Cslib.BitString.PivotRelations.ColDep`: a column is a combination of the earlier ones on `S`.
* `Cslib.BitString.PivotRelations.IsPivotData`: pivots and relations of `S`.
* `Cslib.BitString.PivotRelations.redVec`: the reduction of a functional to the pivots.
* `Cslib.BitString.PivotRelations.pivInd`: the first-fit pivot indicator of `S`.
* `Cslib.BitString.PivotRelations.pivotSet`: the first-fit pivots of `S`.

## Main results

* `Cslib.BitString.PivotRelations.dotTo_eq_red`: on a vector satisfying the relations, a
  functional equals its reduction, supported on the pivots.
* `Cslib.BitString.PivotRelations.const_of_redVec_eq_false`,
  `Cslib.BitString.PivotRelations.redVec_eq_false_of_const`: a functional is constant on `S` exactly
  when its reduction vanishes on the pivots other than the constant coordinate.
* `Cslib.BitString.PivotRelations.exists_pivotData`: every set of vectors has pivot data.
* `Cslib.BitString.PivotRelations.card_pivotSet_lt`: a functional that vanishes on `S' ⊆ S` but is
  nonzero at some point of `S` (for instance one that is not constant on `S`) strictly decreases
  the number of pivots.

## References

* [L. Leitmeir, *Functional NP Query Compression Is Equivalent to P = NP*][Leitmeir2026]
-/

@[expose] public section

open Finset

namespace Cslib.BitString.PivotRelations

/-- The dot product of the first `n` coordinates. -/
def dotTo (n : ℕ) (u v : ℕ → Bool) : Bool := ∑ i ∈ range n, u i * v i

/-- Peeling off the last coordinate of a dot product. -/
theorem dotTo_succ (n : ℕ) (u v : ℕ → Bool) : dotTo (n + 1) u v = dotTo n u v + u n * v n := by
  simp [dotTo, sum_range_succ]

/-- In the Boolean ring, a sum is `false` exactly when the summands agree. -/
theorem add_eq_false_iff (a b : Bool) : a + b = false ↔ a = b := by decide +revert

/-- Column `j` is a combination of the earlier columns on `S`. -/
def ColDep (S : Set (ℕ → Bool)) (j : ℕ) : Prop := ∃ y : ℕ → Bool, ∀ s ∈ S, s j = dotTo j y s

/-- `P` marks the pivots of `S` below `T`, and `K c` holds the coefficients of the relation of each
non-pivot column `c`: pivots are not combinations of earlier columns on `S`, a non-pivot column
is the combination of earlier pivots with coefficients `K c`, and only earlier pivots have
nonzero coefficients. -/
structure IsPivotData (S : Set (ℕ → Bool)) (T : ℕ) (P : ℕ → Bool) (K : ℕ → ℕ → Bool) : Prop where
  /-- A pivot column is not a combination of the earlier columns. -/
  indep : ∀ q < T, P q = true → ¬ ColDep S q
  /-- A non-pivot column is the combination `K c` of the earlier columns. -/
  rel : ∀ c < T, P c = false → ∀ s ∈ S, s c = dotTo c (K c) s
  /-- The coefficients of a relation are supported on earlier pivots. -/
  supp : ∀ c < T, ∀ q, K c q = true → P q = true ∧ q < c

/-- A vector satisfies all the pivot relations below `T`. -/
def RelHolds (T : ℕ) (P : ℕ → Bool) (K : ℕ → ℕ → Bool) (w : ℕ → Bool) : Prop :=
  ∀ c < T, P c = false → w c = dotTo c (K c) w

/-- The reduction of the functional `u` to the pivots: `u p` plus the coefficients of `p` in the
relations of the non-pivot columns weighted by `u`. -/
def redVec (T : ℕ) (P : ℕ → Bool) (K : ℕ → ℕ → Bool) (u : ℕ → Bool) (p : ℕ) : Bool :=
  u p + ∑ c ∈ range T, if P c = false then u c * K c p else 0

/-- The reduction of `u`, cut off to the pivots below `T`. -/
def reduced (T : ℕ) (P : ℕ → Bool) (K : ℕ → ℕ → Bool) (u : ℕ → Bool) (p : ℕ) : Bool :=
  if P p = true ∧ p < T then redVec T P K u p else false

variable {T : ℕ} {P : ℕ → Bool} {K : ℕ → ℕ → Bool}

/-- A non-pivot coordinate of a vector satisfying the relations is the combination of the pivot
coordinates, summed over all of `range T`. -/
private theorem dotTo_rel_eq (hsupp : ∀ c < T, ∀ q, K c q = true → P q = true ∧ q < c)
    {w : ℕ → Bool} (hw : RelHolds T P K w) {c : ℕ} (hc : c < T) (hPc : P c = false) :
    w c = ∑ q ∈ range T, if P q = true then K c q * w q else 0 := by
  rw [hw c hc hPc, dotTo]
  have h1 : ∀ q, (if P q = true then K c q * w q else 0) = K c q * w q := by
    intro q
    by_cases hK : K c q = true
    · simp [hK, (hsupp c hc q hK).1]
    · have hK' : K c q = false := by simpa using hK
      simp [hK', Bool.zero_eq_false, Bool.mul_eq_and]
  simp only [h1]
  refine sum_subset (range_subset_range.2 hc.le) fun q _ hq => ?_
  have : ¬ K c q = true := fun hK => hq (mem_range.2 (hsupp c hc q hK).2)
  have this' : K c q = false := by simpa using this
  simp [this', Bool.zero_eq_false, Bool.mul_eq_and]

/-- **Reduction to the pivots.** On a vector satisfying the pivot relations, a functional equals
its reduction, which is supported on the pivots. -/
theorem dotTo_eq_red (hsupp : ∀ c < T, ∀ q, K c q = true → P q = true ∧ q < c)
    {w : ℕ → Bool} (hw : RelHolds T P K w) (u : ℕ → Bool) :
    dotTo T u w = ∑ p ∈ range T, reduced T P K u p * w p := by
  have hsplit : ∀ p, u p * w p = (if P p = true then u p * w p else 0) +
      (if P p = false then u p * w p else 0) := by
    intro p; cases P p <;> simp
  have h2 : ∑ c ∈ range T, (if P c = false then u c * w c else 0) =
      ∑ c ∈ range T, ∑ q ∈ range T,
        if P c = false then u c * (if P q = true then K c q * w q else 0) else 0 := by
    refine sum_congr rfl fun c hc => ?_
    by_cases hPc : P c = false
    · simp only [hPc, ↓reduceIte]
      rw [← mul_sum, ← dotTo_rel_eq hsupp hw (mem_range.1 hc) hPc]
    · simp [hPc]
  have h3 : ∀ q ∈ range T, reduced T P K u q * w q =
      (if P q = true then u q * w q else 0) +
        ∑ c ∈ range T,
          if P c = false then u c * (if P q = true then K c q * w q else 0) else 0 := by
    intro q hq
    by_cases hPq : P q = true
    · simp only [reduced, redVec, hPq, mem_range.1 hq, and_self, ↓reduceIte, add_mul, sum_mul]
      congr 1
      refine sum_congr rfl fun c _ => ?_
      by_cases hPc : P c = false <;> simp [hPc, mul_assoc]
    · simp [reduced, hPq, Bool.zero_eq_false, Bool.mul_eq_and]
  rw [dotTo, sum_congr rfl h3, sum_add_distrib, sum_comm, ← h2, ← sum_add_distrib]
  exact sum_congr rfl fun p _ => hsplit p


variable {S S' : Set (ℕ → Bool)}

/-- Every point of `S` satisfies the pivot relations. -/
theorem relHolds_of_mem (h : IsPivotData S T P K) {s : ℕ → Bool} (hs : s ∈ S) :
    RelHolds T P K s := fun c hc hPc => h.rel c hc hPc s hs

/-- The reduction is supported on the pivots below `T`. -/
theorem reduced_supp {u : ℕ → Bool} {p : ℕ} (h : reduced T P K u p = true) :
    P p = true ∧ p < T := by
  unfold reduced at h
  split_ifs at h with h1
  exact h1

/-- The last nonzero coordinate of a vector supported below `T`. -/
theorem exists_last {v : ℕ → Bool} (hv : ∀ p, v p = true → p < T) (hex : ∃ p, v p = true) :
    ∃ q, v q = true ∧ ∀ p, q < p → v p = false := by
  classical
  obtain ⟨p₀, hp₀⟩ := hex
  have hne : ((range T).filter fun p => v p = true).Nonempty :=
    ⟨p₀, mem_filter.2 ⟨mem_range.2 (hv p₀ hp₀), hp₀⟩⟩
  refine ⟨((range T).filter fun p => v p = true).max' hne, (mem_filter.1 (max'_mem _ hne)).2,
    fun p hp => ?_⟩
  by_contra hcon
  have hcon : v p = true := by simpa using hcon
  exact absurd (le_max' _ p (mem_filter.2 ⟨mem_range.2 (hv p hcon), hcon⟩)) (not_le.2 hp)

/-- A relation among the columns with a last nonzero coefficient makes that column dependent. -/
theorem colDep_of_last {v : ℕ → Bool} {q : ℕ} (hqT : q < T) (hq : v q = true)
    (hlast : ∀ p, q < p → v p = false) (hS : ∀ s ∈ S', dotTo T v s = false) : ColDep S' q := by
  refine ⟨v, fun s hs => ?_⟩
  have h1 : dotTo T v s = dotTo (q + 1) v s := by
    refine (sum_subset (range_subset_range.2 (Nat.succ_le_of_lt hqT)) fun p _ hp => ?_).symm
    have : v p = false := hlast p (by simp only [mem_range] at hp; omega)
    simp [this, Bool.zero_eq_false, Bool.mul_eq_and]
  have h2 := hS s hs
  rw [h1, dotTo_succ, hq] at h2
  have := (add_eq_false_iff _ _).1 h2
  simpa [Bool.mul_eq_and] using this.symm

/-- A relation supported on pivot columns that vanishes on `S` is zero. -/
theorem eq_false_of_pivot_supported {c : ℕ} {d : ℕ → Bool}
    (hd : ∀ q, d q = true → q < c ∧ ¬ ColDep S q) (h : ∀ s ∈ S, dotTo c d s = false) :
    ∀ q, d q = false := by
  by_contra hcon
  have hex : ∃ p, d p = true := by
    by_contra hne
    refine hcon fun p => ?_
    by_contra hp
    exact hne ⟨p, by simpa using hp⟩
  obtain ⟨q, hq, hlast⟩ := exists_last (fun p hp => (hd p hp).1) hex
  exact (hd q hq).2 (colDep_of_last (hd q hq).1 hq hlast h)

/-- The constant coordinate is a pivot of any nonempty set of lifted points. -/
theorem pivot_zero (h : IsPivotData S T P K) (hT : 0 < T) (h0 : ∀ s ∈ S, s 0 = true)
    (hne : S.Nonempty) : P 0 = true := by
  by_contra hP
  obtain ⟨s, hs⟩ := hne
  have := h.rel 0 hT (by simpa using hP) s hs
  simp [dotTo, h0 s hs] at this

/-- A functional whose reduction vanishes on the free pivots is constant. -/
theorem const_of_redVec_eq_false (h : IsPivotData S T P K) (h0 : ∀ s ∈ S, s 0 = true)
    (u : ℕ → Bool) (hu : ∀ p, 0 < p → P p = true → p < T → redVec T P K u p = false) :
    ∃ b, ∀ s ∈ S, dotTo T u s = b := by
  by_cases hT : 0 < T
  · refine ⟨reduced T P K u 0, fun s hs => ?_⟩
    rw [dotTo_eq_red (fun c hc q hq => h.supp c hc q hq) (relHolds_of_mem h hs) u,
      sum_eq_single_of_mem 0 (mem_range.2 hT), h0 s hs]
    · simp [Bool.mul_eq_and]
    · intro p hp hp0
      by_cases hPp : P p = true ∧ p < T
      · have := hu p (Nat.pos_of_ne_zero hp0) hPp.1 hPp.2
        simp [reduced, hPp, this, Bool.zero_eq_false, Bool.mul_eq_and]
      · simp [reduced, hPp, Bool.zero_eq_false, Bool.mul_eq_and]
  · obtain rfl : T = 0 := Nat.eq_zero_of_not_pos hT
    exact ⟨false, fun s _ => by simp [dotTo, Bool.zero_eq_false]⟩

/-- A constant functional has a vanishing reduction on the free pivots. -/
theorem redVec_eq_false_of_const (h : IsPivotData S T P K) (h0 : ∀ s ∈ S, s 0 = true)
    (u : ℕ → Bool) (b : Bool) (hb : ∀ s ∈ S, dotTo T u s = b) :
    ∀ p, 0 < p → P p = true → p < T → redVec T P K u p = false := by
  intro p hp0 hPp hpT
  have hT : 0 < T := lt_trans hp0 hpT
  have hne : S.Nonempty := by
    by_contra hS
    exact h.indep p hpT hPp ⟨fun _ => false, fun s hs => absurd ⟨s, hs⟩ hS⟩
  have hP0 : P 0 = true := pivot_zero h hT h0 hne
  set v : ℕ → Bool := fun j => u j + if j = 0 then b else 0 with hv
  have hvS : ∀ s ∈ S, dotTo T (reduced T P K v) s = false := by
    intro s hs
    have h1 : dotTo T (reduced T P K v) s = dotTo T v s :=
      (dotTo_eq_red (fun c hc q hq => h.supp c hc q hq) (relHolds_of_mem h hs) v).symm
    have h2 : dotTo T v s = dotTo T u s + b := by
      simp only [dotTo, hv, add_mul, sum_add_distrib, ite_mul, zero_mul]
      rw [sum_ite_eq' (range T) 0 (fun j => b * s j)]
      simp [mem_range.2 hT, h0 s hs, Bool.mul_eq_and]
    rw [h1, h2, hb s hs]
    cases b <;> decide
  have hzero := eq_false_of_pivot_supported
    (fun q hq => ⟨(reduced_supp hq).2, h.indep q (reduced_supp hq).2 (reduced_supp hq).1⟩) hvS
  have h3 := hzero p
  have h4 : redVec T P K v p = redVec T P K u p := by
    unfold redVec
    have hvp : v p = u p := by simp [hv, Nat.pos_iff_ne_zero.1 hp0]
    rw [hvp]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    by_cases hPc : P c = false
    · have hc0 : c ≠ 0 := fun hc => by simp [hc, hP0] at hPc
      simp [hPc, hv, hc0]
    · simp [hPc]
  rw [← h4]
  simpa [reduced, hPp, hpT] using h3

open Classical in
/-- The first-fit pivots of `S` among the first `T` columns: the columns that are not a
combination of the earlier ones. -/
noncomputable def pivotSet (S : Set (ℕ → Bool)) (T : ℕ) : Finset ℕ :=
  (range T).filter fun j => ¬ ColDep S j

theorem mem_pivotSet {j : ℕ} : j ∈ pivotSet S T ↔ j < T ∧ ¬ ColDep S j := by
  classical
  simp [pivotSet]

/-- Fewer points have fewer pivots. -/
theorem pivotSet_mono (hS : S' ⊆ S) : pivotSet S' T ⊆ pivotSet S T := by
  intro j hj
  rw [mem_pivotSet] at hj ⊢
  exact ⟨hj.1, fun ⟨y, hy⟩ => hj.2 ⟨y, fun s hs => hy s (hS hs)⟩⟩

open Classical in
/-- The first-fit pivot indicator of `S`: a column is a pivot when it is not a combination of the
earlier columns. -/
noncomputable def pivInd (S : Set (ℕ → Bool)) (j : ℕ) : Bool := decide (¬ ColDep S j)

theorem pivInd_eq_true {S : Set (ℕ → Bool)} {j : ℕ} : pivInd S j = true ↔ ¬ ColDep S j := by
  classical
  simp [pivInd]

theorem pivInd_eq_false {S : Set (ℕ → Bool)} {j : ℕ} : pivInd S j = false ↔ ColDep S j := by
  classical
  simp [pivInd]

/-- **Pivot data exists for every set of vectors.** -/
theorem exists_pivotData (S : Set (ℕ → Bool)) (T : ℕ) :
    ∃ K, IsPivotData S T (pivInd S) K := by
  induction T with
  | zero =>
    exact ⟨fun _ _ => false, ⟨fun q hq => absurd hq (Nat.not_lt_zero _),
      fun c hc => absurd hc (Nat.not_lt_zero _), fun c hc => absurd hc (Nat.not_lt_zero _)⟩⟩
  | succ T ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases hdep : ColDep S T
    · obtain ⟨y0, hy0⟩ := hdep
      refine ⟨fun c => if c = T then reduced T (pivInd S) K y0 else K c,
        ⟨fun q _ hP => pivInd_eq_true.1 hP, fun c hc hPc s hs => ?_, fun c hc q hq => ?_⟩⟩
      · by_cases hcT : c = T
        · subst hcT
          simp only [ite_true]
          exact (hy0 s hs).trans (dotTo_eq_red hK.supp (relHolds_of_mem hK hs) y0)
        · simp only [hcT, ite_false]
          exact hK.rel c (by omega) hPc s hs
      · by_cases hcT : c = T
        · subst hcT
          simp only [ite_true] at hq
          exact reduced_supp hq
        · simp only [hcT, ite_false] at hq
          exact hK.supp c (by omega) q hq
    · refine ⟨fun c => if c = T then fun _ => false else K c,
        ⟨fun q _ hP => pivInd_eq_true.1 hP, fun c hc hPc s hs => ?_, fun c hc q hq => ?_⟩⟩
      · by_cases hcT : c = T
        · subst hcT
          exact absurd (pivInd_eq_false.1 hPc) hdep
        · simp only [hcT, ite_false]
          exact hK.rel c (by omega) hPc s hs
      · by_cases hcT : c = T
        · subst hcT
          simp at hq
        · simp only [hcT, ite_false] at hq
          exact hK.supp c (by omega) q hq

/-- **A functional that is nonzero on `S` and vanishes on `S' ⊆ S` strictly decreases the number of
pivots.** If the functional `u` vanishes on `S' ⊆ S` but takes the value `true` at some point of
`S` (for instance because it is not constant on `S`), then `S'` has strictly fewer pivots than
`S`. -/
theorem card_pivotSet_lt (hS' : S' ⊆ S) (u : ℕ → Bool) (hu : ∀ s ∈ S', dotTo T u s = false)
    (hne : ∃ s ∈ S, dotTo T u s = true) : (pivotSet S' T).card < (pivotSet S T).card := by
  obtain ⟨K, h⟩ := exists_pivotData S T
  obtain ⟨s₀, hs₀, hu₀⟩ := hne
  have hw : ∃ p, reduced T (pivInd S) K u p = true := by
    by_contra hcon
    simp only [not_exists, Bool.not_eq_true] at hcon
    rw [dotTo_eq_red h.supp (relHolds_of_mem h hs₀) u] at hu₀
    simp [hcon, Bool.mul_eq_and] at hu₀
  obtain ⟨q, hq, hlast⟩ := exists_last (fun p hp => (reduced_supp hp).2) hw
  have hwS' : ∀ s ∈ S', dotTo T (reduced T (pivInd S) K u) s = false := by
    intro s hs
    rw [show dotTo T (reduced T (pivInd S) K u) s = dotTo T u s from
      (dotTo_eq_red h.supp (relHolds_of_mem h (hS' hs)) u).symm]
    exact hu s hs
  have hdep := colDep_of_last (reduced_supp hq).2 hq hlast hwS'
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (pivotSet_mono hS') |>.2 ⟨q, ?_, ?_⟩)
  · exact mem_pivotSet.2 ⟨(reduced_supp hq).2, pivInd_eq_true.1 (reduced_supp hq).1⟩
  · rw [mem_pivotSet]
    exact fun hh => hh.2 hdep

end Cslib.BitString.PivotRelations
