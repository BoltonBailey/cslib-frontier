/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Algorithms.Lean.Query.Bounds
public import CslibFrontier.Algorithms.Lean.Query.Sort.LEQuery.KeyOracle
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Data.List.Sublists

/-!
# Monge matrices, total monotonicity, and the SMAWK algorithm

An `m × n` matrix `M : ℕ → ℕ → β` is *Monge* (`IsMonge`) if
`M i₁ j₁ + M i₂ j₂ ≤ M i₁ j₂ + M i₂ j₁` for all `i₁ < i₂ < m` and `j₁ < j₂ < n`, and *totally
monotone* (`IsTotallyMonotone`) if `M i₁ j₂ < M i₁ j₁ → M i₂ j₂ < M i₂ j₁` for all `i₁ < i₂ < m`
and `j₁ < j₂ < n`. Every Monge matrix over an ordered cancellative additive commutative monoid is
totally monotone (`IsMonge.isTotallyMonotone`).

The SMAWK algorithm of Aggarwal, Klawe, Moran, Shor and Wilber finds the leftmost minimizing column
of every row of an `m × n` totally monotone matrix in `O(m + n)` entry comparisons
[AggarwalKlaweMoranShorWilber1987]:

1. `reduceQ` prunes the candidate columns `cols` to a sublist of length at most `rows.length` while
   preserving the leftmost minimum of every row in `rows`.
2. `smawkQ` applies `reduceQ`, recurses on the odd-indexed rows `oddRows`, and interpolates the
   even-indexed rows between the adjacent odd-row minima.

The algorithm is written directly in CSLib's comparison-query model `FreeM (LEQuery (ℕ × ℕ))`,
where each matrix comparison `(r, c₁) ≤ (r, c₂)` is a query (`LEQuery.ask`) and pure index and list
bookkeeping is uncharged. Thus `smawkQ_countQueries_le` and `rowMinimaQ_upperBound` certify linear
comparison-query complexity (`≤ 4 m + 2 n` comparisons against every oracle), not a Word-RAM
running time. Evaluating `smawkQ` / `rowMinimaQ` against `LEQuery.keyOracle (Function.uncurry M)`
yields `smawk` / `rowMinima`, proved exact on every totally monotone matrix (`smawk_spec`,
`isLeftmostRowMin_rowMinima`).

## Main definitions

* `Cslib.Algorithms.Lean.Matrix.SMAWK.IsMonge`: the Monge (submodular quadrangle) inequality on an
  `m × n` matrix.
* `Cslib.Algorithms.Lean.Matrix.SMAWK.IsTotallyMonotone`: total monotonicity for row minima.
* `Cslib.Algorithms.Lean.Matrix.SMAWK.IsLeftmostMinOn`,
  `Cslib.Algorithms.Lean.Matrix.SMAWK.IsLeftmostRowMin`: leftmost minimizing column predicates.
* `Cslib.Algorithms.Lean.Matrix.SMAWK.oddRows`: odd-indexed rows `rows[1], rows[3], …`.
* `Cslib.Algorithms.Lean.Matrix.SMAWK.reduceQ`, `Cslib.Algorithms.Lean.Matrix.SMAWK.smawkQ`,
  `Cslib.Algorithms.Lean.Matrix.SMAWK.rowMinimaQ`: SMAWK in `FreeM (LEQuery (ℕ × ℕ))`.
* `Cslib.Algorithms.Lean.Matrix.SMAWK.reduce`, `Cslib.Algorithms.Lean.Matrix.SMAWK.smawk`,
  `Cslib.Algorithms.Lean.Matrix.SMAWK.rowMinima`: pure evaluations against a matrix `M`.

## Main results

* `Cslib.Algorithms.Lean.Matrix.SMAWK.IsMonge.isTotallyMonotone`: Monge implies totally monotone.
* `Cslib.Algorithms.Lean.Matrix.SMAWK.IsTotallyMonotone.leftmostMinOn_mono`: leftmost row minima
  are nondecreasing in the row index.
* `Cslib.Algorithms.Lean.Matrix.SMAWK.reduce_spec`: `reduce` returns a sublist of length at most
  `rows.length` preserving every row's leftmost minimum.
* `Cslib.Algorithms.Lean.Matrix.SMAWK.smawk_spec`,
  `Cslib.Algorithms.Lean.Matrix.SMAWK.isLeftmostRowMin_rowMinima`: exactness of SMAWK on every
  totally monotone matrix.
* `Cslib.Algorithms.Lean.Matrix.SMAWK.reduceQ_countQueries_add_length_le`,
  `Cslib.Algorithms.Lean.Matrix.SMAWK.smawkQ_countQueries_le`,
  `Cslib.Algorithms.Lean.Matrix.SMAWK.rowMinimaQ_countQueries_le`,
  `Cslib.Algorithms.Lean.Matrix.SMAWK.rowMinimaQ_upperBound`: at most `4 m + 2 n` comparison
  queries against every oracle.

## References

* [A. Aggarwal, M. M. Klawe, S. Moran, P. Shor and R. Wilber, *Geometric applications of a
  matrix-searching algorithm*][AggarwalKlaweMoranShorWilber1987]
-/

public section

namespace Cslib.Algorithms.Lean.Matrix.SMAWK

open Cslib.Query

variable {β : Type*}

/-! ### Monge matrices, total monotonicity, and leftmost row minima -/

/-- An `m × n` matrix `M` is *Monge* if `M i₁ j₁ + M i₂ j₂ ≤ M i₁ j₂ + M i₂ j₁` for all
`i₁ < i₂ < m` and `j₁ < j₂ < n`. -/
@[expose] def IsMonge [Add β] [LE β] (M : ℕ → ℕ → β) (m n : ℕ) : Prop :=
  ∀ i₁ < m, ∀ i₂ < m, i₁ < i₂ → ∀ j₁ < n, ∀ j₂ < n, j₁ < j₂ →
    M i₁ j₁ + M i₂ j₂ ≤ M i₁ j₂ + M i₂ j₁

/-- An `m × n` matrix `M` is *totally monotone* (for row minima) if every `2 × 2` submatrix
satisfies `M i₁ j₂ < M i₁ j₁ → M i₂ j₂ < M i₂ j₁` for `i₁ < i₂ < m` and `j₁ < j₂ < n`. -/
@[expose] def IsTotallyMonotone [LT β] (M : ℕ → ℕ → β) (m n : ℕ) : Prop :=
  ∀ i₁ < m, ∀ i₂ < m, i₁ < i₂ → ∀ j₁ < n, ∀ j₂ < n, j₁ < j₂ →
    M i₁ j₂ < M i₁ j₁ → M i₂ j₂ < M i₂ j₁

/-- Column `c` is the leftmost minimizer of row `r` among the candidate columns `cols`. -/
@[expose] def IsLeftmostMinOn [LE β] [LT β] (M : ℕ → ℕ → β) (r : ℕ) (cols : List ℕ) (c : ℕ) :
    Prop :=
  c ∈ cols ∧ (∀ c' ∈ cols, M r c ≤ M r c') ∧ ∀ c' ∈ cols, c' < c → M r c < M r c'

/-- Column `c` is the leftmost minimizer of row `r` among all columns `0, …, n - 1`. -/
@[expose] def IsLeftmostRowMin [LE β] [LT β] (M : ℕ → ℕ → β) (n r c : ℕ) : Prop :=
  c < n ∧ (∀ c' < n, M r c ≤ M r c') ∧ ∀ c' < c, M r c < M r c'

instance [Add β] [LE β] [DecidableLE β] {M : ℕ → ℕ → β} {m n : ℕ} :
    Decidable (IsMonge M m n) :=
  decidable_of_iff
    (∀ i₂ < m, ∀ i₁ < i₂, ∀ j₂ < n, ∀ j₁ < j₂, M i₁ j₁ + M i₂ j₂ ≤ M i₁ j₂ + M i₂ j₁)
    ⟨fun h i₁ _ i₂ hi₂ hi j₁ _ j₂ hj₂ hj => h i₂ hi₂ i₁ hi j₂ hj₂ j₁ hj,
     fun h i₂ hi₂ i₁ hi j₂ hj₂ j₁ hj =>
       h i₁ (hi.trans hi₂) i₂ hi₂ hi j₁ (hj.trans hj₂) j₂ hj₂ hj⟩

instance [LT β] [DecidableLT β] {M : ℕ → ℕ → β} {m n : ℕ} :
    Decidable (IsTotallyMonotone M m n) :=
  decidable_of_iff
    (∀ i₂ < m, ∀ i₁ < i₂, ∀ j₂ < n, ∀ j₁ < j₂, M i₁ j₂ < M i₁ j₁ → M i₂ j₂ < M i₂ j₁)
    ⟨fun h i₁ _ i₂ hi₂ hi j₁ _ j₂ hj₂ hj => h i₂ hi₂ i₁ hi j₂ hj₂ j₁ hj,
     fun h i₂ hi₂ i₁ hi j₂ hj₂ j₁ hj =>
       h i₁ (hi.trans hi₂) i₂ hi₂ hi j₁ (hj.trans hj₂) j₂ hj₂ hj⟩

instance [LE β] [LT β] [DecidableLE β] [DecidableLT β] {M : ℕ → ℕ → β} {n r c : ℕ} :
    Decidable (IsLeftmostRowMin M n r c) :=
  inferInstanceAs (Decidable (c < n ∧ (∀ c' < n, M r c ≤ M r c') ∧ ∀ c' < c, M r c < M r c'))

/-- Every Monge matrix over an ordered cancellative additive commutative monoid is totally
monotone. -/
theorem IsMonge.isTotallyMonotone [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]
    {M : ℕ → ℕ → β} {m n : ℕ} (hM : IsMonge M m n) : IsTotallyMonotone M m n := by
  intro i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj hlt
  refine lt_of_not_ge fun hle => ?_
  exact (hM i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj).not_gt (add_lt_add_of_lt_of_le hlt hle)

/-- Contrapositive form of total monotonicity: if `j₁ < j₂` and `M i₂ j₁ ≤ M i₂ j₂`, then
`M i₁ j₁ ≤ M i₁ j₂` for every earlier row `i₁ < i₂`. -/
theorem IsTotallyMonotone.le_of_le [LinearOrder β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (hi : i₁ < i₂) (hj₁ : j₁ < n) (hj₂ : j₂ < n) (hj : j₁ < j₂) (hle : M i₂ j₁ ≤ M i₂ j₂) :
    M i₁ j₁ ≤ M i₁ j₂ :=
  le_of_not_gt fun hlt => (hTM i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj hlt).not_ge hle

theorem isLeftmostMinOn_range_iff [LE β] [LT β] {M : ℕ → ℕ → β} {n r c : ℕ} :
    IsLeftmostMinOn M r (List.range n) c ↔ IsLeftmostRowMin M n r c := by
  constructor
  · rintro ⟨hc, hle, hlt⟩
    rw [List.mem_range] at hc
    exact ⟨hc, fun c' hc' => hle c' (List.mem_range.2 hc'),
      fun c' hc' => hlt c' (List.mem_range.2 (hc'.trans hc)) hc'⟩
  · rintro ⟨hc, hle, hlt⟩
    exact ⟨List.mem_range.2 hc, fun c' hc' => hle c' (List.mem_range.1 hc'),
      fun c' _ hc' => hlt c' hc'⟩

theorem IsLeftmostMinOn.unique [LinearOrder β] {M : ℕ → ℕ → β} {r : ℕ} {cols : List ℕ}
    {c₁ c₂ : ℕ} (h₁ : IsLeftmostMinOn M r cols c₁) (h₂ : IsLeftmostMinOn M r cols c₂) :
    c₁ = c₂ := by
  rcases lt_trichotomy c₁ c₂ with hlt | rfl | hgt
  · exact absurd (h₁.2.1 c₂ h₂.1) (h₂.2.2 c₁ h₁.1 hlt).not_ge
  · rfl
  · exact absurd (h₂.2.1 c₁ h₁.1) (h₁.2.2 c₂ h₂.1 hgt).not_ge

theorem IsLeftmostMinOn.mono_subset [LE β] [LT β] {M : ℕ → ℕ → β} {r : ℕ}
    {cols cols' : List ℕ} {c : ℕ} (h : IsLeftmostMinOn M r cols c)
    (hsub : ∀ x ∈ cols', x ∈ cols) (hmem : c ∈ cols') :
    IsLeftmostMinOn M r cols' c :=
  ⟨hmem, fun c' hc' => h.2.1 c' (hsub c' hc'), fun c' hc' hlt => h.2.2 c' (hsub c' hc') hlt⟩

/-- Every nonempty column list admits a leftmost minimizer for row `r`. -/
theorem exists_isLeftmostMinOn [LinearOrder β] (M : ℕ → ℕ → β) (r : ℕ) {cols : List ℕ}
    (hne : cols ≠ []) : ∃ c, IsLeftmostMinOn M r cols c := by
  induction cols with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · exact ⟨a, List.mem_singleton_self a, fun c' hc' => by
        rw [List.mem_singleton.1 hc'], fun c' hc' hlt => by
        rw [List.mem_singleton.1 hc'] at hlt; omega⟩
    · obtain ⟨c, hc_mem, hc_le, hc_lt⟩ := ih (List.cons_ne_nil b rest')
      rcases lt_or_ge (M r a) (M r c) with hlt | hle
      · refine ⟨a, List.mem_cons_self, fun c' hc' => ?_, fun c' hc' hc'a => ?_⟩
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · exact le_rfl
          · exact hlt.le.trans (hc_le c' hc')
        · rcases List.mem_cons.1 hc' with rfl | hc'
          · omega
          · exact hlt.trans_le (hc_le c' hc')
      · rcases hle.eq_or_lt with heq | hgt
        · rcases lt_or_ge a c with hac | hca
          · refine ⟨a, List.mem_cons_self, fun c' hc' => ?_, fun c' hc' hc'a => ?_⟩
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · exact le_rfl
              · exact heq.symm.le.trans (hc_le c' hc')
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · omega
              · exact heq ▸ hc_lt c' hc' (hc'a.trans hac)
          · refine ⟨c, List.mem_cons_of_mem a hc_mem, fun c' hc' => ?_, fun c' hc' hc'c => ?_⟩
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · exact heq.le
              · exact hc_le c' hc'
            · rcases List.mem_cons.1 hc' with rfl | hc'
              · omega
              · exact hc_lt c' hc' hc'c
        · refine ⟨c, List.mem_cons_of_mem a hc_mem, fun c' hc' => ?_, fun c' hc' hc'c => ?_⟩
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · exact hgt.le
            · exact hc_le c' hc'
          · rcases List.mem_cons.1 hc' with rfl | hc'
            · exact hgt
            · exact hc_lt c' hc' hc'c

/-- In a totally monotone matrix, leftmost row minima are monotone nondecreasing in the row
index. -/
theorem IsTotallyMonotone.leftmostMinOn_mono [LinearOrder β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) {cols : List ℕ} (hcols : ∀ c ∈ cols, c < n)
    {r₁ r₂ c₁ c₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m) (hr : r₁ < r₂)
    (h₁ : IsLeftmostMinOn M r₁ cols c₁) (h₂ : IsLeftmostMinOn M r₂ cols c₂) : c₁ ≤ c₂ :=
  le_of_not_gt fun hlt =>
    (hTM r₁ hr₁ r₂ hr₂ hr c₂ (hcols c₂ h₂.1) c₁ (hcols c₁ h₁.1) hlt (h₁.2.2 c₂ h₂.1 hlt)).not_ge
      (h₂.2.1 c₁ h₁.1)

/-! ### SMAWK in `FreeM (LEQuery (ℕ × ℕ))` -/

/-- Odd-indexed rows `rows[1], rows[3], …`. -/
@[expose] def oddRows : List ℕ → List ℕ
  | _ :: r₁ :: rest => r₁ :: oddRows rest
  | _ => []

private theorem length_oddRows (rows : List ℕ) : (oddRows rows).length = rows.length / 2 := by
  match rows with
  | [] => rfl
  | [_] => simp only [oddRows, List.length_nil, List.length_singleton]
  | _ :: _ :: rest =>
    simp only [oddRows, List.length_cons, length_oddRows rest]
    omega

private theorem oddRows_sublist (rows : List ℕ) : (oddRows rows).Sublist rows := by
  match rows with
  | [] => exact .slnil
  | [_] => exact .cons _ .slnil
  | _ :: _ :: rest => exact .cons _ (.cons_cons _ (oddRows_sublist rest))

/-- Stack-based column reduction step of SMAWK. The surviving column stack `stk` is stored in
reverse order (`stk.reverse` is increasing). -/
@[expose] def reduceAuxQ (rows : List ℕ) :
    List ℕ → List ℕ → FreeM (LEQuery (ℕ × ℕ)) (List ℕ)
  | stk, [] => pure stk.reverse
  | [], c :: cs => reduceAuxQ rows [c] cs
  | top :: stk', c :: cs => do
    let r := rows.getD stk'.length 0
    if ← LEQuery.ask (r, top) (r, c) then
      if stk'.length + 1 < rows.length then
        reduceAuxQ rows (c :: top :: stk') cs
      else
        reduceAuxQ rows (top :: stk') cs
    else
      reduceAuxQ rows stk' (c :: cs)
termination_by stk rem => 2 * rem.length + stk.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

/-- Column-reduction phase of SMAWK in `FreeM (LEQuery (ℕ × ℕ))`: prunes `cols` to a sublist of
length at most `rows.length` while preserving the leftmost minimum of every row in `rows`. -/
@[expose] def reduceQ (rows cols : List ℕ) : FreeM (LEQuery (ℕ × ℕ)) (List ℕ) :=
  if rows.isEmpty then pure [] else reduceAuxQ rows [] cols

/-- Split `l` at the first occurrence of `x`, returning `(pref, x :: after)` or `none` if
`x ∉ l`. -/
@[expose] def splitAtElem (x : ℕ) : List ℕ → Option (List ℕ × List ℕ)
  | [] => none
  | y :: ys =>
    if y = x then some ([], y :: ys)
    else match splitAtElem x ys with
      | none => none
      | some (pref, suff) => some (y :: pref, suff)

private theorem splitAtElem_some {x : ℕ} {l pref suff : List ℕ}
    (h : splitAtElem x l = some (pref, suff)) :
    l = pref ++ suff ∧ ∃ rest, suff = x :: rest := by
  induction l generalizing pref suff with
  | nil => simp only [splitAtElem, reduceCtorEq] at h
  | cons y ys ih =>
    simp only [splitAtElem] at h
    split_ifs at h with hy
    · subst hy
      cases h
      exact ⟨rfl, ys, rfl⟩
    · cases hys : splitAtElem x ys with
      | none => rw [hys] at h; cases h
      | some p =>
        rw [hys] at h
        cases h
        obtain ⟨hl, rest, hsuff⟩ := ih hys
        exact ⟨by simp only [hl, List.cons_append], rest, hsuff⟩

private theorem splitAtElem_eq_none_iff {x : ℕ} {l : List ℕ} :
    splitAtElem x l = none ↔ x ∉ l := by
  induction l with
  | nil => simp only [splitAtElem, List.not_mem_nil, not_false_eq_true]
  | cons y ys ih =>
    simp only [splitAtElem, List.mem_cons, not_or]
    split_ifs with hy
    · subst hy
      exact ⟨(fun h => by cases h), fun h => absurd rfl h.1⟩
    · cases hys : splitAtElem x ys with
      | none =>
        have hnot := ih.1 hys
        exact ⟨fun _ => ⟨fun h => hy h.symm, hnot⟩, fun _ => rfl⟩
      | some p =>
        have hmem : x ∈ ys := by
          by_contra hnot
          rw [ih.2 hnot] at hys
          cases hys
        simp only [reduceCtorEq, false_iff, not_and, not_not]
        exact fun _ => hmem

/-- Scan `cs` for the leftmost column minimizing row `r`, starting from incumbent `best`. -/
@[expose] def scanMinQ (r : ℕ) : ℕ → List ℕ → FreeM (LEQuery (ℕ × ℕ)) ℕ
  | best, [] => pure best
  | best, c :: cs => do
    if ← LEQuery.ask (r, best) (r, c) then
      scanMinQ r best cs
    else
      scanMinQ r c cs

/-- Leftmost minimizing column of row `r` over a nonempty column list (or `0` if empty). -/
@[expose] def minColQ (r : ℕ) : List ℕ → FreeM (LEQuery (ℕ × ℕ)) ℕ
  | [] => pure 0
  | c :: cs => scanMinQ r c cs

/-- Interpolation phase of SMAWK: given the odd-row minima `oddMins` and remaining candidate
columns `remCols`, scan the bracketed intervals for the even-indexed rows and interleave them with
`oddMins`. -/
@[expose] def interpQ : List ℕ → List ℕ → List ℕ → FreeM (LEQuery (ℕ × ℕ)) (List ℕ)
  | [], _, _ => pure []
  | [r₀], _, remCols => do
    let m₀ ← minColQ r₀ remCols
    pure [m₀]
  | r₀ :: _ :: rest, m₁ :: oddRest, remCols =>
    match splitAtElem m₁ remCols with
    | some (pref, suff) => do
      let m₀ ← minColQ r₀ (pref ++ [m₁])
      let tail ← interpQ rest oddRest suff
      pure (m₀ :: m₁ :: tail)
    | none => do
      let tail ← interpQ rest oddRest remCols
      pure (remCols.headD 0 :: m₁ :: tail)
  | _ :: _ :: _, [], _ => pure []

/-- SMAWK algorithm in `FreeM (LEQuery (ℕ × ℕ))`: computes the leftmost minimizing column of every
row in `rows` among `cols`, using at most `4 * rows.length + 2 * cols.length` entry comparisons
against every oracle. -/
@[expose] def smawkQ (rows cols : List ℕ) : FreeM (LEQuery (ℕ × ℕ)) (List ℕ) :=
  match rows with
  | [] => pure []
  | [r] =>
    if cols.isEmpty then pure []
    else reduceQ [r] cols
  | r₀ :: r₁ :: rest =>
    if cols.isEmpty then pure []
    else do
      let cols' ← reduceQ (r₀ :: r₁ :: rest) cols
      let oddMins ← smawkQ (oddRows (r₀ :: r₁ :: rest)) cols'
      interpQ (r₀ :: r₁ :: rest) oddMins cols'
termination_by rows.length
decreasing_by
  simp only [oddRows, List.length_cons, length_oddRows]
  omega

/-- Comparison-query program computing the leftmost minimizing column of every row of an `m × n`
matrix. -/
@[expose] def rowMinimaQ (m n : ℕ) : FreeM (LEQuery (ℕ × ℕ)) (List ℕ) :=
  smawkQ (List.range m) (List.range n)

/-- Pure evaluation of `reduceQ` against matrix `M`. -/
@[expose] def reduce [LE β] [DecidableLE β] (M : ℕ → ℕ → β) (rows cols : List ℕ) : List ℕ :=
  (reduceQ rows cols).eval (LEQuery.keyOracle (Function.uncurry M))

/-- Pure evaluation of `smawkQ` against matrix `M` on row list `rows` and column list `cols`. -/
@[expose] def smawk [LE β] [DecidableLE β] (M : ℕ → ℕ → β) (rows cols : List ℕ) : List ℕ :=
  (smawkQ rows cols).eval (LEQuery.keyOracle (Function.uncurry M))

/-- Leftmost row minima of an `m × n` matrix `M`, computed by SMAWK. -/
@[expose] def rowMinima [LE β] [DecidableLE β] (M : ℕ → ℕ → β) (m n : ℕ) : List ℕ :=
  smawk M (List.range m) (List.range n)

/-! ### Comparison-query complexity bounds (for every oracle) -/

private theorem reduceAuxQ_props (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι) (rows : List ℕ)
    (hrows : rows ≠ []) :
    ∀ stk rem, stk.length ≤ rows.length →
      ((reduceAuxQ rows stk rem).eval oracle).length ≤ rows.length ∧
      ((reduceAuxQ rows stk rem).eval oracle).Sublist (stk.reverse ++ rem) ∧
      (reduceAuxQ rows stk rem).countQueries oracle +
        ((reduceAuxQ rows stk rem).eval oracle).length ≤ 2 * rem.length + stk.length := by
  intro stk rem hstk
  fun_induction reduceAuxQ rows stk rem with
  | case1 stk =>
    simp only [FreeM.eval_pure, List.length_reverse, List.append_nil, FreeM.countQueries_pure,
      List.length_nil]
    exact ⟨hstk, List.Sublist.refl _, by omega⟩
  | case2 c cs ih =>
    obtain ⟨hlen, hsub, hcost⟩ := ih (List.length_pos_iff.2 hrows)
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hsub
    simp only [List.length_cons, List.length_nil] at hcost ⊢
    exact ⟨hlen, hsub, by omega⟩
  | case3 top stk' c cs r ih1 ih2 ih3 =>
    simp only [LEQuery.ask, FreeM.eval_liftBind, FreeM.countQueries_liftBind]
    by_cases hcmp : oracle (.le (r, top) (r, c)) = true
    · simp only [hcmp, ↓reduceIte]
      by_cases hlt : stk'.length + 1 < rows.length
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hlen, hsub, hcost⟩ := ih1 (by simp only [List.length_cons]; omega)
        have hEq : (c :: top :: stk').reverse ++ cs = (top :: stk').reverse ++ c :: cs := by
          simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        simp only [List.length_cons] at hcost ⊢
        exact ⟨hlen, hEq ▸ hsub, by omega⟩
      · simp only [hlt, ↓reduceIte]
        obtain ⟨hlen, hsub, hcost⟩ := ih2 hstk
        have hsub' : ((top :: stk').reverse ++ cs).Sublist ((top :: stk').reverse ++ c :: cs) :=
          List.Sublist.append_left (.cons c (.refl cs)) _
        simp only [List.length_cons] at hcost ⊢
        exact ⟨hlen, hsub.trans hsub', by omega⟩
    · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hlen, hsub, hcost⟩ := ih3 (by simp only [List.length_cons] at hstk; omega)
      have hsub' : (stk'.reverse ++ c :: cs).Sublist ((top :: stk').reverse ++ c :: cs) := by
        rw [List.reverse_cons, List.append_assoc]
        exact List.Sublist.append_left (.cons top (.refl (c :: cs))) _
      simp only [List.length_cons] at hcost ⊢
      exact ⟨hlen, hsub.trans hsub', by omega⟩

/-- For every oracle, `reduceQ` returns a sublist of `cols` of length at most `rows.length`,
and the sum of its query count and output length is at most `2 * cols.length`. -/
theorem reduceQ_countQueries_add_length_le (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι)
    (rows cols : List ℕ) :
    ((reduceQ rows cols).eval oracle).length ≤ rows.length ∧
    ((reduceQ rows cols).eval oracle).Sublist cols ∧
    (reduceQ rows cols).countQueries oracle +
      ((reduceQ rows cols).eval oracle).length ≤ 2 * cols.length := by
  unfold reduceQ
  cases rows with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, FreeM.eval_pure, List.length_nil, le_refl,
      List.nil_sublist, FreeM.countQueries_pure, Nat.zero_add, Nat.zero_le, and_self]
  | cons r rs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have h := reduceAuxQ_props oracle (r :: rs) (List.cons_ne_nil r rs) [] cols (Nat.zero_le _)
    simpa only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] using h

private theorem scanMinQ_countQueries (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι)
    (r best : ℕ) (cs : List ℕ) :
    (scanMinQ r best cs).countQueries oracle = cs.length := by
  induction cs generalizing best with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanMinQ, LEQuery.ask, FreeM.countQueries_liftBind, List.length_cons]
    by_cases h : oracle (.le (r, best) (r, c)) = true <;>
      simp only [h, Bool.false_eq_true, ↓reduceIte, ih] <;> omega

private theorem minColQ_countQueries_le (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι)
    (r : ℕ) (cs : List ℕ) :
    (minColQ r cs).countQueries oracle ≤ cs.length := by
  cases cs with
  | nil => simp only [minColQ, FreeM.countQueries_pure, List.length_nil, le_refl]
  | cons c cs =>
    simp only [minColQ, scanMinQ_countQueries, List.length_cons]
    omega

private theorem minColQ_append_singleton_countQueries
    (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι) (r x : ℕ) (pref : List ℕ) :
    (minColQ r (pref ++ [x])).countQueries oracle = pref.length := by
  cases pref with
  | nil => rfl
  | cons a as =>
    simp only [List.cons_append, minColQ, scanMinQ_countQueries, List.length_append,
      List.length_cons, List.length_nil]

private theorem interpQ_countQueries_le (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι) :
    ∀ rows oddMins remCols,
      (interpQ rows oddMins remCols).countQueries oracle ≤ remCols.length := by
  intro rows oddMins remCols
  fun_induction interpQ rows oddMins remCols with
  | case1 => simp only [FreeM.countQueries_pure, Nat.zero_le]
  | case2 r₀ oddMins remCols =>
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero]
    exact minColQ_countQueries_le oracle r₀ remCols
  | case3 r₀ r₁ rest m₁ oddRest remCols pref suff hsplit ih =>
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero,
      minColQ_append_singleton_countQueries]
    obtain ⟨hl, -⟩ := splitAtElem_some hsplit
    have hlen : remCols.length = pref.length + suff.length := by rw [hl, List.length_append]
    omega
  | case4 r₀ r₁ rest m₁ oddRest remCols hsplit ih =>
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero]
    exact ih
  | case5 => simp only [FreeM.countQueries_pure, Nat.zero_le]

/-- **Linear comparison-query bound for SMAWK**: for every oracle, `smawkQ rows cols` makes at
most `4 * rows.length + 2 * cols.length` comparison queries. This measures entry comparisons in
`FreeM (LEQuery (ℕ × ℕ))` and makes no claim about Word-RAM running time. -/
theorem smawkQ_countQueries_le (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι)
    (rows cols : List ℕ) :
    (smawkQ rows cols).countQueries oracle ≤ 4 * rows.length + 2 * cols.length := by
  fun_induction smawkQ rows cols with
  | case1 => simp only [FreeM.countQueries_pure, Nat.zero_le]
  | case2 cols r hcol => simp only [FreeM.countQueries_pure, Nat.zero_le]
  | case3 cols r hcol =>
    have h := (reduceQ_countQueries_add_length_le oracle [r] cols).2.2
    omega
  | case4 cols r₀ r₁ rest hcol => simp only [FreeM.countQueries_pure, Nat.zero_le]
  | case5 cols r₀ r₁ rest hcol ih =>
    simp only [FreeM.countQueries_bind]
    set rows := r₀ :: r₁ :: rest
    obtain ⟨hlen, -, hred⟩ := reduceQ_countQueries_add_length_le oracle rows cols
    set cols' := (reduceQ rows cols).eval oracle
    have hrec := ih cols'
    have hint := interpQ_countQueries_le oracle rows
      ((smawkQ (oddRows rows) cols').eval oracle) cols'
    have hodd : (oddRows rows).length = rows.length / 2 := length_oddRows rows
    omega

/-- For every oracle, `rowMinimaQ m n` makes at most `4 * m + 2 * n` comparison queries. -/
theorem rowMinimaQ_countQueries_le (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι) (m n : ℕ) :
    (rowMinimaQ m n).countQueries oracle ≤ 4 * m + 2 * n := by
  simpa only [rowMinimaQ, List.length_range] using
    smawkQ_countQueries_le oracle (List.range m) (List.range n)

/-- `Cslib.Query.UpperBound` formulation of the `O(m + n)` comparison-query bound for SMAWK: on
matrices of size `m + n ≤ k`, `rowMinimaQ m n` makes at most `4 * k` comparisons against every
oracle. -/
theorem rowMinimaQ_upperBound :
    UpperBound (fun p : ℕ × ℕ => rowMinimaQ p.1 p.2) (fun p => p.1 + p.2) (4 * ·) :=
  UpperBound.of_pointwise (fun _ _ h => Nat.mul_le_mul_left 4 h) fun oracle p => by
    have h := rowMinimaQ_countQueries_le oracle p.1 p.2
    omega

/-! ### Exact correctness on totally monotone matrices -/

/-- Column `c` is dominated on every row `rows[0], …, rows[t - 1]` by some strictly earlier column
of `colsAll`. -/
private def Dominated [LE β] (M : ℕ → ℕ → β) (rows colsAll : List ℕ) (t c : ℕ) : Prop :=
  ∀ i, i < t → ∃ c' ∈ colsAll, c' < c ∧ M (rows.getD i 0) c' ≤ M (rows.getD i 0) c

private theorem getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private theorem pairwise_lt_getElem {l : List ℕ} (hp : l.Pairwise (· < ·)) {i j : ℕ}
    (hij : i < j) (hj : j < l.length) : l[i] < l[j] :=
  List.pairwise_iff_getElem.1 hp i j (hij.trans hj) hj hij

private theorem forall₂_imp_mem {α γ : Type*} {P Q : α → γ → Prop} {l₁ : List α} {l₂ : List γ}
    (h : List.Forall₂ P l₁ l₂) (himp : ∀ a ∈ l₁, ∀ b, P a b → Q a b) :
    List.Forall₂ Q l₁ l₂ := by
  induction h with
  | nil => exact .nil
  | cons hab _ ih =>
    exact .cons (himp _ List.mem_cons_self _ hab)
      (ih fun a ha b h' => himp a (List.mem_cons_of_mem _ ha) b h')

private theorem forall₂_getElem {α γ : Type*} {P : α → γ → Prop} {l₁ : List α} {l₂ : List γ}
    (h : List.Forall₂ P l₁ l₂) :
    ∀ (i : ℕ) (hi : i < l₁.length), P l₁[i] (l₂[i]'(h.length_eq ▸ hi)) := by
  induction h with
  | nil => intro i hi; simp only [List.length_nil] at hi; omega
  | cons hab _ ih =>
    intro i hi
    cases i with
    | zero => exact hab
    | succ i => exact ih i (by simp only [List.length_cons] at hi; omega)

private theorem getElem_reverse_cons_lt {x : ℕ} {l : List ℕ} {t : ℕ} (ht : t < l.length) :
    (x :: l).reverse[t]'(by simp only [List.length_reverse, List.length_cons]; omega) =
      l.reverse[t]'(by simp only [List.length_reverse]; exact ht) := by
  simp only [List.getElem_reverse, List.length_cons, Nat.add_sub_cancel]
  have h : l.length - t = (l.length - 1 - t) + 1 := by omega
  simp only [h, List.getElem_cons_succ]

private theorem getElem_reverse_cons_eq (x : ℕ) (l : List ℕ) :
    (x :: l).reverse[l.length]'(by simp only [List.length_reverse, List.length_cons]; omega) =
      x := by
  simp only [List.getElem_reverse, List.length_cons, Nat.add_sub_cancel, Nat.sub_self,
    List.getElem_cons_zero]

private theorem reduceAux_spec [LinearOrder β] [DecidableLE β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) {rows colsAll : List ℕ}
    (hrows_ne : rows ≠ []) (hrows_pw : rows.Pairwise (· < ·)) (hrows_lt : ∀ r ∈ rows, r < m)
    (hcols_pw : colsAll.Pairwise (· < ·)) (hcols_lt : ∀ c ∈ colsAll, c < n) :
    ∀ stk rem,
      stk.length ≤ rows.length →
      (stk.reverse ++ rem).Sublist colsAll →
      (∀ (i : ℕ) (hi : i < rows.length) (c : ℕ),
        IsLeftmostMinOn M rows[i] colsAll c → c ∈ stk.reverse ++ rem) →
      (∀ (t : ℕ) (ht : t < stk.length),
        Dominated M rows colsAll t
          (stk.reverse[t]'(by simp only [List.length_reverse]; exact ht))) →
      ∀ (i : ℕ) (hi : i < rows.length) (c : ℕ),
        IsLeftmostMinOn M rows[i] colsAll c →
        c ∈ (reduceAuxQ rows stk rem).eval (LEQuery.keyOracle (Function.uncurry M)) := by
  intro stk rem hstk hsub hsurv hdom
  fun_induction reduceAuxQ rows stk rem with
  | case1 stk =>
    intro i hi c hc
    simpa only [FreeM.eval_pure, List.append_nil] using hsurv i hi c hc
  | case2 c cs ih =>
    refine ih (List.length_pos_iff.2 hrows_ne) ?_ ?_ ?_
    · simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        using hsub
    · simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        using hsurv
    · intro t ht i hi
      simp only [List.length_cons, List.length_nil] at ht
      omega
  | case3 top stk' c cs r ih1 ih2 ih3 =>
    set k := stk'.length
    have hk_lt : k < rows.length := by simp only [List.length_cons] at hstk; omega
    have hpw_cur : ((top :: stk').reverse ++ c :: cs).Pairwise (· < ·) :=
      hcols_pw.sublist hsub
    have htop_mem : top ∈ colsAll :=
      hsub.subset (by simp only [List.reverse_cons, List.mem_append, List.mem_cons,
        true_or, or_true])
    have hc_mem : c ∈ colsAll :=
      hsub.subset (by simp only [List.mem_append, List.mem_cons, true_or, or_true])
    have htop_lt_c : top < c := by
      have hsub2 : ([top, c] : List ℕ).Sublist ((top :: stk').reverse ++ c :: cs) := by
        rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        exact (List.Sublist.cons_cons top
          (List.Sublist.cons_cons c (List.nil_sublist cs))).trans (List.sublist_append_right _ _)
      have hp2 := hpw_cur.sublist hsub2
      exact (List.pairwise_cons.1 hp2).1 c List.mem_cons_self
    have hdom_c : M r top ≤ M r c → Dominated M rows colsAll (k + 1) c := by
      intro hle i hi
      refine ⟨top, htop_mem, htop_lt_c, ?_⟩
      have hi_lt : i < rows.length := by omega
      rw [getD_eq_getElem hi_lt]
      have hle' : M rows[k] top ≤ M rows[k] c := by
        change M (rows.getD k 0) top ≤ M (rows.getD k 0) c at hle
        rwa [getD_eq_getElem hk_lt] at hle
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hil | rfl
      · exact hTM.le_of_le (hrows_lt _ (List.getElem_mem hi_lt))
          (hrows_lt _ (List.getElem_mem hk_lt))
          (pairwise_lt_getElem hrows_pw hil hk_lt)
          (hcols_lt top htop_mem) (hcols_lt c hc_mem) htop_lt_c hle'
      · exact hle'
    simp only [LEQuery.ask, FreeM.eval_liftBind, LEQuery.keyOracle_le]
    by_cases hcmp :
        decide (Function.uncurry M (r, top) ≤ Function.uncurry M (r, c)) = true
    · have hle : M r top ≤ M r c := of_decide_eq_true hcmp
      simp only [hcmp, ↓reduceIte]
      by_cases hlen : k + 1 < rows.length
      · simp only [hlen, ↓reduceIte]
        have hEq_list :
            (c :: top :: stk').reverse ++ cs = (top :: stk').reverse ++ c :: cs := by
          simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        refine ih1 (by simp only [List.length_cons]; omega) (hEq_list ▸ hsub)
          (fun i hi c' hc' => hEq_list ▸ hsurv i hi c' hc') ?_
        intro t ht
        simp only [List.length_cons] at ht
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with ht' | rfl
        · rw [getElem_reverse_cons_lt (by simp only [List.length_cons]; exact ht')]
          exact hdom t ht'
        · have htop_eq : (c :: top :: stk').reverse[k + 1]'(by
              simp only [List.length_reverse, List.length_cons]; omega) = c :=
            getElem_reverse_cons_eq c (top :: stk')
          rw [htop_eq]
          exact hdom_c hle
      · simp only [hlen, ↓reduceIte]
        have hk_eq : k + 1 = rows.length := by omega
        refine ih2 hstk (List.Sublist.trans
          (List.Sublist.append_left (.cons c (.refl cs)) _) hsub) ?_ hdom
        intro i hi cstar hcstar
        have hmem := hsurv i hi cstar hcstar
        rw [List.mem_append, List.mem_cons] at hmem
        rcases hmem with h1 | rfl | h2
        · exact List.mem_append_left _ h1
        · obtain ⟨c', hc'mem, hc'lt, hc'le⟩ := hdom_c hle i (by omega)
          rw [getD_eq_getElem hi] at hc'le
          exact absurd hc'le (hcstar.2.2 c' hc'mem hc'lt).not_ge
        · exact List.mem_append_right _ h2
    · have hgt : M r c < M r top :=
        lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.2 hcmp))
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      refine ih3 (by simp only [List.length_cons] at hstk; omega) ?_ ?_ ?_
      · refine List.Sublist.trans ?_ hsub
        rw [List.reverse_cons, List.append_assoc]
        exact List.Sublist.append_left (.cons top (.refl (c :: cs))) _
      · intro i hi cstar hcstar
        have hmem := hsurv i hi cstar hcstar
        rw [List.reverse_cons, List.append_assoc, List.singleton_append,
          List.mem_append, List.mem_cons] at hmem
        rcases hmem with h1 | hEq | h2
        · exact List.mem_append_left _ h1
        · subst cstar
          rcases lt_trichotomy i k with hik | hEq_ik | hki
          · have htop_dom := hdom k (by simp only [List.length_cons]; omega)
            have htop_eq : (top :: stk').reverse[k]'(by
                simp only [List.length_reverse, List.length_cons]; omega) = top :=
              getElem_reverse_cons_eq top stk'
            rw [htop_eq] at htop_dom
            obtain ⟨c', hc'mem, hc'lt, hc'le⟩ := htop_dom i hik
            rw [getD_eq_getElem hi] at hc'le
            exact absurd hc'le (hcstar.2.2 c' hc'mem hc'lt).not_ge
          · have hgt' : M rows[i] c < M rows[i] top := by
              change M (rows.getD k 0) c < M (rows.getD k 0) top at hgt
              rw [← hEq_ik, getD_eq_getElem hi] at hgt
              exact hgt
            exact absurd (hcstar.2.1 c hc_mem) hgt'.not_ge
          · have hgt' : M rows[k] c < M rows[k] top := by
              change M (rows.getD k 0) c < M (rows.getD k 0) top at hgt
              rwa [getD_eq_getElem hk_lt] at hgt
            have hlt_i := hTM rows[k] (hrows_lt _ (List.getElem_mem hk_lt))
              rows[i] (hrows_lt _ (List.getElem_mem hi))
              (pairwise_lt_getElem hrows_pw hki hi)
              top (hcols_lt top htop_mem) c (hcols_lt c hc_mem) htop_lt_c hgt'
            exact absurd (hcstar.2.1 c hc_mem) hlt_i.not_ge
        · exact List.mem_append_right _ h2
      · intro t ht
        have hprev := hdom t (by simp only [List.length_cons]; omega)
        rwa [getElem_reverse_cons_lt ht] at hprev

/-- **Correctness of `reduce`**: on a totally monotone `m × n` matrix, `reduce M rows cols` is a
sublist of `cols` of length at most `rows.length` that retains the leftmost minimizing column of
every row in `rows`. -/
theorem reduce_spec [LinearOrder β] [DecidableLE β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) {rows cols : List ℕ}
    (hrows_pw : rows.Pairwise (· < ·)) (hrows_lt : ∀ r ∈ rows, r < m)
    (hcols_pw : cols.Pairwise (· < ·)) (hcols_lt : ∀ c ∈ cols, c < n) :
    (reduce M rows cols).length ≤ rows.length ∧
    (reduce M rows cols).Sublist cols ∧
    ∀ r ∈ rows, ∀ c, IsLeftmostMinOn M r cols c → IsLeftmostMinOn M r (reduce M rows cols) c := by
  obtain ⟨hlen, hsub, -⟩ :=
    reduceQ_countQueries_add_length_le (LEQuery.keyOracle (Function.uncurry M)) rows cols
  refine ⟨hlen, hsub, ?_⟩
  cases rows with
  | nil => intro r hr; exact absurd hr (List.not_mem_nil)
  | cons r₀ rs =>
    intro r hr c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hmem : c ∈ reduce M (r₀ :: rs) cols := by
      simp only [reduce, reduceQ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hrefl : (([] : List ℕ).reverse ++ cols).Sublist cols := by
        simpa only [List.reverse_nil, List.nil_append] using List.Sublist.refl cols
      exact reduceAux_spec hTM (List.cons_ne_nil r₀ rs) hrows_pw hrows_lt hcols_pw hcols_lt
        [] cols (Nat.zero_le _) hrefl
        (fun j _ c' hc' => by simpa only [List.reverse_nil, List.nil_append] using hc'.1)
        (fun t ht => by simp only [List.length_nil] at ht; omega) i hi c hc
    exact hc.mono_subset hsub.subset hmem

private theorem scanMinQ_spec [LinearOrder β] [DecidableLE β] (M : ℕ → ℕ → β) (r : ℕ) :
    ∀ best cs, (best :: cs).Pairwise (· < ·) →
      IsLeftmostMinOn M r (best :: cs)
        ((scanMinQ r best cs).eval (LEQuery.keyOracle (Function.uncurry M))) := by
  intro best cs hpw
  induction cs generalizing best with
  | nil =>
    simp only [scanMinQ, FreeM.eval_pure]
    exact ⟨List.mem_cons_self, fun c' hc' => by rw [List.mem_singleton.1 hc'],
      fun c' hc' hlt => by rw [List.mem_singleton.1 hc'] at hlt; omega⟩
  | cons c cs ih =>
    obtain ⟨hbest_lt, hcs_pw⟩ := List.pairwise_cons.1 hpw
    have hbc : best < c := hbest_lt c List.mem_cons_self
    have hbest_cs : (best :: cs).Pairwise (· < ·) :=
      List.pairwise_cons.2 ⟨fun x hx => hbest_lt x (List.mem_cons_of_mem c hx),
        (List.pairwise_cons.1 hcs_pw).2⟩
    simp only [scanMinQ, LEQuery.ask, FreeM.eval_liftBind, LEQuery.keyOracle_le]
    by_cases hcmp :
        decide (Function.uncurry M (r, best) ≤ Function.uncurry M (r, c)) = true
    · have hle : M r best ≤ M r c := of_decide_eq_true hcmp
      simp only [hcmp, ↓reduceIte]
      obtain ⟨hres_mem, hres_le, hres_lt⟩ := ih best hbest_cs
      refine ⟨?_, fun c' hc' => ?_, fun c' hc' hlt => ?_⟩
      · rcases List.mem_cons.1 hres_mem with hEq | hmem
        · rw [hEq]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem c hmem)
      · rcases List.mem_cons.1 hc' with hEq | hc'
        · rw [hEq]; exact hres_le best List.mem_cons_self
        · rcases List.mem_cons.1 hc' with hEq | hc'
          · rw [hEq]; exact (hres_le best List.mem_cons_self).trans hle
          · exact hres_le c' (List.mem_cons_of_mem best hc')
      · rcases List.mem_cons.1 hc' with hEq | hc'
        · rw [hEq]; exact hres_lt best List.mem_cons_self (hEq ▸ hlt)
        · rcases List.mem_cons.1 hc' with hEq | hc'
          · rw [hEq]; exact (hres_lt best List.mem_cons_self (hbc.trans (hEq ▸ hlt))).trans_le hle
          · exact hres_lt c' (List.mem_cons_of_mem best hc') hlt
    · have hgt : M r c < M r best :=
        lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.2 hcmp))
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hres_mem, hres_le, hres_lt⟩ := ih c hcs_pw
      refine ⟨List.mem_cons_of_mem best hres_mem, fun c' hc' => ?_, fun c' hc' hlt => ?_⟩
      · rcases List.mem_cons.1 hc' with rfl | hc'
        · exact (hres_le c List.mem_cons_self).trans hgt.le
        · exact hres_le c' hc'
      · rcases List.mem_cons.1 hc' with rfl | hc'
        · exact (hres_le c List.mem_cons_self).trans_lt hgt
        · exact hres_lt c' hc' hlt

private theorem minColQ_spec [LinearOrder β] [DecidableLE β] (M : ℕ → ℕ → β) (r : ℕ)
    {cs : List ℕ} (hne : cs ≠ []) (hpw : cs.Pairwise (· < ·)) :
    IsLeftmostMinOn M r cs ((minColQ r cs).eval (LEQuery.keyOracle (Function.uncurry M))) := by
  cases cs with
  | nil => exact absurd rfl hne
  | cons c cs => exact scanMinQ_spec M r c cs hpw

private theorem interpQ_spec [LinearOrder β] [DecidableLE β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) :
    ∀ rows oddMins remCols,
      rows.Pairwise (· < ·) →
      (∀ r ∈ rows, r < m) →
      remCols ≠ [] →
      remCols.Pairwise (· < ·) →
      (∀ c ∈ remCols, c < n) →
      List.Forall₂ (fun r c => IsLeftmostMinOn M r remCols c) (oddRows rows) oddMins →
      List.Forall₂ (fun r c => IsLeftmostMinOn M r remCols c) rows
        ((interpQ rows oddMins remCols).eval (LEQuery.keyOracle (Function.uncurry M))) := by
  intro rows oddMins remCols hrows_pw hrows_lt hcols_ne hcols_pw hcols_lt hodd
  fun_induction interpQ rows oddMins remCols with
  | case1 => exact .nil
  | case2 r₀ oddMins remCols =>
    simp only [FreeM.eval_bind, FreeM.eval_pure]
    exact .cons (minColQ_spec M r₀ hcols_ne hcols_pw) .nil
  | case3 r₀ r₁ rest m₁ oddRest remCols pref suff hsplit ih =>
    obtain ⟨hr0_lt, htail_pw⟩ := List.pairwise_cons.1 hrows_pw
    obtain ⟨hr1_lt, hrest_pw⟩ := List.pairwise_cons.1 htail_pw
    obtain ⟨hrem_eq, after, hsuff_eq⟩ := splitAtElem_some hsplit
    have hodd_cons := hodd
    simp only [oddRows] at hodd_cons
    cases hodd_cons with
    | cons hm₁ hoddRest =>
      have hpref_m1_sub : (pref ++ [m₁]).Sublist remCols := by
        rw [hrem_eq, hsuff_eq]
        exact List.Sublist.append_left (.cons_cons m₁ (List.nil_sublist after)) pref
      have hpref_m1_pw : (pref ++ [m₁]).Pairwise (· < ·) := hcols_pw.sublist hpref_m1_sub
      have hm0_pref : IsLeftmostMinOn M r₀ (pref ++ [m₁])
          ((minColQ r₀ (pref ++ [m₁])).eval (LEQuery.keyOracle (Function.uncurry M))) :=
        minColQ_spec M r₀ (by simp only [ne_eq, List.append_eq_nil_iff, List.cons_ne_nil,
          and_false, not_false_eq_true]) hpref_m1_pw
      obtain ⟨c₀, hc₀⟩ := exists_isLeftmostMinOn M r₀ hcols_ne
      have hc₀_le_m1 : c₀ ≤ m₁ :=
        hTM.leftmostMinOn_mono hcols_lt (hrows_lt r₀ List.mem_cons_self)
          (hrows_lt r₁ (List.mem_cons_of_mem r₀ List.mem_cons_self))
          (hr0_lt r₁ List.mem_cons_self) hc₀ hm₁
      have hc₀_in_pref : c₀ ∈ pref ++ [m₁] := by
        have hmem := hc₀.1
        rw [hrem_eq, hsuff_eq, List.mem_append, List.mem_cons] at hmem
        rcases hmem with hp | rfl | ha
        · exact List.mem_append_left _ hp
        · exact List.mem_append_right _ List.mem_cons_self
        · have hsuff_pw : (m₁ :: after).Pairwise (· < ·) :=
            hsuff_eq ▸ (List.pairwise_append.1 (hrem_eq ▸ hcols_pw)).2.1
          have hm1_lt_c0 : m₁ < c₀ := (List.pairwise_cons.1 hsuff_pw).1 c₀ ha
          omega
      have hm0_eq :
          (minColQ r₀ (pref ++ [m₁])).eval (LEQuery.keyOracle (Function.uncurry M)) = c₀ :=
        hm0_pref.unique (hc₀.mono_subset hpref_m1_sub.subset hc₀_in_pref)
      have hsuff_sub : suff.Sublist remCols := by
        rw [hrem_eq]
        exact List.sublist_append_right pref suff
      have hsuff_ne : suff ≠ [] := by rw [hsuff_eq]; exact List.cons_ne_nil _ _
      have hsuff_pw : suff.Pairwise (· < ·) := hcols_pw.sublist hsuff_sub
      have hmem_suff_of_ge : ∀ c ∈ remCols, m₁ ≤ c → c ∈ suff := by
        intro c hc hge
        rw [hrem_eq, List.mem_append] at hc
        rcases hc with hp | hs
        · have hlt_m1 : c < m₁ := by
            have happ := List.pairwise_append.1 (hrem_eq ▸ hcols_pw)
            exact happ.2.2 c hp m₁ (by rw [hsuff_eq]; exact List.mem_cons_self)
          omega
        · exact hs
      have hoddRest_suff :
          List.Forall₂ (fun r c => IsLeftmostMinOn M r suff c) (oddRows rest) oddRest := by
        refine forall₂_imp_mem hoddRest fun r hr_mem c hc => ?_
        have hr1_lt_r : r₁ < r := hr1_lt r ((oddRows_sublist rest).subset hr_mem)
        have hm1_le_c : m₁ ≤ c :=
          hTM.leftmostMinOn_mono hcols_lt
            (hrows_lt r₁ (List.mem_cons_of_mem r₀ List.mem_cons_self))
            (hrows_lt r (List.mem_cons_of_mem r₀ (List.mem_cons_of_mem r₁
              ((oddRows_sublist rest).subset hr_mem))))
            hr1_lt_r hm₁ hc
        exact hc.mono_subset hsuff_sub.subset (hmem_suff_of_ge c hc.1 hm1_le_c)
      have htail_suff := ih hrest_pw
        (fun r hr => hrows_lt r (List.mem_cons_of_mem r₀ (List.mem_cons_of_mem r₁ hr)))
        hsuff_ne hsuff_pw (fun c hc => hcols_lt c (hsuff_sub.subset hc)) hoddRest_suff
      have htail_rem :
          List.Forall₂ (fun r c => IsLeftmostMinOn M r remCols c) rest
            ((interpQ rest oddRest suff).eval (LEQuery.keyOracle (Function.uncurry M))) := by
        refine forall₂_imp_mem htail_suff fun r hr_mem c hc_suff => ?_
        obtain ⟨cstar, hcstar⟩ := exists_isLeftmostMinOn M r hcols_ne
        have hm1_le : m₁ ≤ cstar :=
          hTM.leftmostMinOn_mono hcols_lt
            (hrows_lt r₁ (List.mem_cons_of_mem r₀ List.mem_cons_self))
            (hrows_lt r (List.mem_cons_of_mem r₀ (List.mem_cons_of_mem r₁ hr_mem)))
            (hr1_lt r hr_mem) hm₁ hcstar
        have hcstar_suff : IsLeftmostMinOn M r suff cstar :=
          hcstar.mono_subset hsuff_sub.subset (hmem_suff_of_ge cstar hcstar.1 hm1_le)
        rwa [hc_suff.unique hcstar_suff]
      simp only [FreeM.eval_bind, FreeM.eval_pure, hm0_eq]
      exact .cons hc₀ (.cons hm₁ htail_rem)
  | case4 r₀ r₁ rest m₁ oddRest remCols hsplit _ =>
    simp only [oddRows] at hodd
    cases hodd with
    | cons hm₁ _ =>
      exact absurd hm₁.1 (splitAtElem_eq_none_iff.1 hsplit)
  | case5 r₀ r₁ rest remCols =>
    simp only [oddRows] at hodd
    cases hodd

/-- **Correctness of `smawk`**: on a totally monotone `m × n` matrix, for strictly increasing
`rows` (all `< m`) and nonempty strictly increasing `cols` (all `< n`), `smawk M rows cols`
returns the exact leftmost minimizing column in `cols` for each row in `rows`. -/
theorem smawk_spec [LinearOrder β] [DecidableLE β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) {rows cols : List ℕ}
    (hrows_pw : rows.Pairwise (· < ·)) (hrows_lt : ∀ r ∈ rows, r < m)
    (hcols_ne : cols ≠ []) (hcols_pw : cols.Pairwise (· < ·)) (hcols_lt : ∀ c ∈ cols, c < n) :
    List.Forall₂ (fun r c => IsLeftmostMinOn M r cols c) rows (smawk M rows cols) := by
  unfold smawk
  fun_induction smawkQ rows cols with
  | case1 => exact .nil
  | case2 cols r hcol => exact absurd (List.isEmpty_iff.1 hcol) hcols_ne
  | case3 cols r hcol =>
    obtain ⟨hlen, hsub, hpres⟩ := reduce_spec hTM hrows_pw hrows_lt hcols_pw hcols_lt
    obtain ⟨cstar, hcstar⟩ := exists_isLeftmostMinOn M r hcols_ne
    have hcstar_red : IsLeftmostMinOn M r (reduce M [r] cols) cstar :=
      hpres r List.mem_cons_self cstar hcstar
    have hred_eq : reduce M [r] cols = [cstar] := by
      cases h : reduce M [r] cols with
      | nil => exact absurd (h ▸ hcstar_red.1) List.not_mem_nil
      | cons a rest =>
        cases rest with
        | nil =>
          have := List.mem_singleton.1 (h ▸ hcstar_red.1)
          subst this
          rfl
        | cons b rest' =>
          simp only [h, List.length_cons, List.length_nil] at hlen
          omega
    change List.Forall₂ (fun r c => IsLeftmostMinOn M r cols c) [r] (reduce M [r] cols)
    rw [hred_eq]
    exact .cons hcstar .nil
  | case4 cols r₀ r₁ rest hcol => exact absurd (List.isEmpty_iff.1 hcol) hcols_ne
  | case5 cols r₀ r₁ rest hcol ih =>
    set rows := r₀ :: r₁ :: rest
    set cols' := reduce M rows cols
    obtain ⟨hlen, hsub, hpres⟩ := reduce_spec hTM hrows_pw hrows_lt hcols_pw hcols_lt
    obtain ⟨c₀, hc₀⟩ := exists_isLeftmostMinOn M r₀ hcols_ne
    have hcols'_ne : cols' ≠ [] :=
      List.ne_nil_of_mem (hpres r₀ List.mem_cons_self c₀ hc₀).1
    have hcols'_pw : cols'.Pairwise (· < ·) := hcols_pw.sublist hsub
    have hcols'_lt : ∀ c ∈ cols', c < n := fun c hc => hcols_lt c (hsub.subset hc)
    have hodd_sub := oddRows_sublist rows
    have hodd_spec :
        List.Forall₂ (fun r c => IsLeftmostMinOn M r cols' c) (oddRows rows)
          ((smawkQ (oddRows rows) cols').eval (LEQuery.keyOracle (Function.uncurry M))) :=
      ih cols' (hrows_pw.sublist hodd_sub) (fun r hr => hrows_lt r (hodd_sub.subset hr))
        hcols'_ne hcols'_pw hcols'_lt
    have hinterp := interpQ_spec hTM rows
      ((smawkQ (oddRows rows) cols').eval (LEQuery.keyOracle (Function.uncurry M))) cols'
      hrows_pw hrows_lt hcols'_ne hcols'_pw hcols'_lt hodd_spec
    simp only [FreeM.eval_bind]
    refine forall₂_imp_mem hinterp fun r hr_mem c hc_cols' => ?_
    obtain ⟨cstar, hcstar⟩ := exists_isLeftmostMinOn M r hcols_ne
    have hcstar_cols' := hpres r hr_mem cstar hcstar
    rwa [hc_cols'.unique hcstar_cols']

/-- On any totally monotone `m × n` matrix with `0 < n`, `rowMinima M m n` has length `m`. -/
theorem length_rowMinima [LinearOrder β] [DecidableLE β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) (hn : 0 < n) :
    (rowMinima M m n).length = m := by
  have h := smawk_spec hTM List.pairwise_lt_range (fun _ hr => List.mem_range.1 hr)
    (by simp only [ne_eq, List.range_eq_nil]; omega)
    List.pairwise_lt_range (fun _ hc => List.mem_range.1 hc)
  simpa only [rowMinima, List.length_range] using h.length_eq.symm

/-- **Exact optimality of SMAWK**: on any totally monotone `m × n` matrix with `0 < n`, the
`i`-th entry of `rowMinima M m n` is the leftmost minimizing column of row `i`. -/
theorem isLeftmostRowMin_rowMinima [LinearOrder β] [DecidableLE β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) (hn : 0 < n) (i : ℕ) (hi : i < m) :
    IsLeftmostRowMin M n i
      ((rowMinima M m n)[i]'(by rw [length_rowMinima hTM hn]; exact hi)) := by
  have h := smawk_spec hTM List.pairwise_lt_range (fun _ hr => List.mem_range.1 hr)
    (by simp only [ne_eq, List.range_eq_nil]; omega)
    List.pairwise_lt_range (fun _ hc => List.mem_range.1 hc)
  have hget := forall₂_getElem h i (by simp only [List.length_range]; exact hi)
  simp only [List.getElem_range] at hget
  exact isLeftmostMinOn_range_iff.1 hget

end Cslib.Algorithms.Lean.Matrix.SMAWK
