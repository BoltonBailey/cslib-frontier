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
    {M : ℕ → ℕ → β} {m n : ℕ} (hM : IsMonge M m n) : IsTotallyMonotone M m n :=
  fun i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj hlt => lt_of_not_ge fun hle =>
    (hM i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj).not_gt (add_lt_add_of_lt_of_le hlt hle)

/-- Contrapositive form of total monotonicity: if `j₁ < j₂` and `M i₂ j₁ ≤ M i₂ j₂`, then
`M i₁ j₁ ≤ M i₁ j₂` for every earlier row `i₁ < i₂`. -/
theorem IsTotallyMonotone.le_of_le [LinearOrder β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : i₁ < m) (hi₂ : i₂ < m)
    (hi : i₁ < i₂) (hj₁ : j₁ < n) (hj₂ : j₂ < n) (hj : j₁ < j₂) (hle : M i₂ j₁ ≤ M i₂ j₂) :
    M i₁ j₁ ≤ M i₁ j₂ :=
  le_of_not_gt fun hlt => (hTM i₁ hi₁ i₂ hi₂ hi j₁ hj₁ j₂ hj₂ hj hlt).not_ge hle

theorem isLeftmostMinOn_range_iff [LE β] [LT β] {M : ℕ → ℕ → β} {n r c : ℕ} :
    IsLeftmostMinOn M r (List.range n) c ↔ IsLeftmostRowMin M n r c := by
  simp only [IsLeftmostMinOn, IsLeftmostRowMin, List.mem_range]
  exact ⟨fun ⟨hc, hle, hlt⟩ => ⟨hc, hle, fun c' hc' => hlt c' (hc'.trans hc) hc'⟩,
    fun ⟨hc, hle, hlt⟩ => ⟨hc, hle, fun c' _ hc' => hlt c' hc'⟩⟩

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
  let le (x y : ℕ) : Prop := M r x < M r y ∨ M r x = M r y ∧ x ≤ y
  suffices ∃ c ∈ cols, ∀ c' ∈ cols, le c c' by
    obtain ⟨c, hcm, hle⟩ := this
    exact ⟨c, hcm, fun c' hc' => (hle c' hc').elim le_of_lt (fun h => h.1.le),
      fun c' hc' hlt => (hle c' hc').elim id fun ⟨_, h⟩ => by omega⟩
  have htot (x y : ℕ) : le x y ∨ le y x := by
    rcases lt_trichotomy (M r x) (M r y) with h | h | h
    · exact .inl (.inl h)
    · exact (le_total x y).imp (fun hxy => .inr ⟨h, hxy⟩) (fun hyx => .inr ⟨h.symm, hyx⟩)
    · exact .inr (.inl h)
  have htr {x y z : ℕ} (h1 : le x y) (h2 : le y z) : le x z := by
    rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
    · exact .inl (h1.trans h2)
    · exact .inl (e2 ▸ h1)
    · exact .inl (e1.symm ▸ h2)
    · exact .inr ⟨e1.trans e2, l1.trans l2⟩
  induction cols with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · exact ⟨a, List.mem_cons_self, fun c' hc' => by simp [le, List.mem_singleton.1 hc']⟩
    · obtain ⟨c, hcm, hc⟩ := ih (List.cons_ne_nil b rest')
      rcases htot a c with hac | hca
      · exact ⟨a, List.mem_cons_self,
          List.forall_mem_cons.2 ⟨.inr ⟨rfl, le_rfl⟩, fun _ h => htr hac (hc _ h)⟩⟩
      · exact ⟨c, List.mem_cons_of_mem a hcm, List.forall_mem_cons.2 ⟨hca, hc⟩⟩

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

private theorem length_oddRows : ∀ rows : List ℕ, (oddRows rows).length = rows.length / 2
  | [] => rfl
  | [_] => by simp [oddRows]
  | _ :: _ :: rest => by
    simp only [oddRows, List.length_cons, length_oddRows rest]
    omega

private theorem oddRows_sublist : ∀ rows : List ℕ, (oddRows rows).Sublist rows
  | [] => .slnil
  | [_] => .cons _ .slnil
  | _ :: _ :: rest => .cons _ (.cons_cons _ (oddRows_sublist rest))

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
  | nil => cases h
  | cons y ys ih =>
    simp only [splitAtElem] at h
    split_ifs at h with hy
    · cases h
      exact ⟨rfl, ys, hy ▸ rfl⟩
    · cases hys : splitAtElem x ys with
      | none => simp [hys] at h
      | some p =>
        obtain ⟨rfl, rfl⟩ := by simpa [hys] using h
        obtain ⟨hl, rest, hsuff⟩ := ih hys
        exact ⟨by simp [hl], rest, hsuff⟩

private theorem splitAtElem_eq_none_iff {x : ℕ} {l : List ℕ} :
    splitAtElem x l = none ↔ x ∉ l := by
  induction l with
  | nil => simp [splitAtElem]
  | cons y ys ih =>
    simp only [splitAtElem, List.mem_cons, not_or]
    split_ifs with hy
    · simp [hy]
    · cases hys : splitAtElem x ys <;> simp [← ih, hys, Ne.symm hy]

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
    exact ⟨hstk, .refl _, by omega⟩
  | case2 c cs ih =>
    obtain ⟨hlen, hsub, hcost⟩ := ih (List.length_pos_iff.2 hrows)
    exact ⟨hlen, by simpa using hsub, by grind⟩
  | case3 top stk' c cs r ih1 ih2 ih3 =>
    simp only [LEQuery.ask, FreeM.eval_liftBind, FreeM.countQueries_liftBind,
      List.length_cons] at hstk ⊢
    split_ifs with hcmp hlt
    · obtain ⟨hlen, hsub, hcost⟩ := ih1 (by grind)
      exact ⟨hlen, by simpa using hsub, by grind⟩
    · obtain ⟨hlen, hsub, hcost⟩ := ih2 hstk
      exact ⟨hlen, hsub.trans (.append_left (.cons c (.refl cs)) _), by grind⟩
    · obtain ⟨hlen, hsub, hcost⟩ := ih3 (by omega)
      have hsub' : (stk'.reverse ++ c :: cs).Sublist ((top :: stk').reverse ++ c :: cs) := by
        simp [List.append_assoc]
      exact ⟨hlen, hsub.trans hsub', by grind⟩

/-- For every oracle, `reduceQ` returns a sublist of `cols` of length at most `rows.length`,
and the sum of its query count and output length is at most `2 * cols.length`. -/
theorem reduceQ_countQueries_add_length_le (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι)
    (rows cols : List ℕ) :
    ((reduceQ rows cols).eval oracle).length ≤ rows.length ∧
    ((reduceQ rows cols).eval oracle).Sublist cols ∧
    (reduceQ rows cols).countQueries oracle +
      ((reduceQ rows cols).eval oracle).length ≤ 2 * cols.length := by
  cases rows with
  | nil => simp [reduceQ]
  | cons r rs =>
    simpa [reduceQ] using
      reduceAuxQ_props oracle (r :: rs) (List.cons_ne_nil r rs) [] cols (Nat.zero_le _)

private theorem scanMinQ_countQueries (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι)
    (r best : ℕ) (cs : List ℕ) :
    (scanMinQ r best cs).countQueries oracle = cs.length := by
  induction cs generalizing best with
  | nil => rfl
  | cons c cs ih =>
    simp only [scanMinQ, LEQuery.ask, FreeM.countQueries_liftBind, List.length_cons]
    split_ifs <;> simp [ih, Nat.add_comm]

private theorem minColQ_countQueries (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι)
    (r : ℕ) : ∀ cs : List ℕ, (minColQ r cs).countQueries oracle = cs.length - 1
  | [] => rfl
  | c :: cs => scanMinQ_countQueries oracle r c cs

private theorem interpQ_countQueries_le (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι)
    (rows oddMins remCols : List ℕ) :
    (interpQ rows oddMins remCols).countQueries oracle ≤ remCols.length := by
  fun_induction interpQ rows oddMins remCols with
  | case1 | case5 => simp
  | case2 r₀ _ remCols => simp [minColQ_countQueries]
  | case3 r₀ r₁ rest m₁ oddRest remCols pref suff hsplit ih =>
    obtain ⟨hl, -⟩ := splitAtElem_some hsplit
    simp only [FreeM.countQueries_bind, FreeM.countQueries_pure, Nat.add_zero,
      minColQ_countQueries, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [hl, List.length_append]
    omega
  | case4 _ _ _ _ _ _ _ ih => simpa using ih

/-- **Linear comparison-query bound for SMAWK**: for every oracle, `smawkQ rows cols` makes at
most `4 * rows.length + 2 * cols.length` comparison queries. This measures entry comparisons in
`FreeM (LEQuery (ℕ × ℕ))` and makes no claim about Word-RAM running time. -/
theorem smawkQ_countQueries_le (oracle : {ι : Type} → LEQuery (ℕ × ℕ) ι → ι)
    (rows cols : List ℕ) :
    (smawkQ rows cols).countQueries oracle ≤ 4 * rows.length + 2 * cols.length := by
  fun_induction smawkQ rows cols with
  | case1 | case2 | case4 => simp
  | case3 cols r _ =>
    have := (reduceQ_countQueries_add_length_le oracle [r] cols).2.2
    omega
  | case5 cols r₀ r₁ rest _ ih =>
    simp only [FreeM.countQueries_bind]
    set rows := r₀ :: r₁ :: rest
    obtain ⟨hlen, -, hred⟩ := reduceQ_countQueries_add_length_le oracle rows cols
    set cols' := (reduceQ rows cols).eval oracle
    have := ih cols'
    have := interpQ_countQueries_le oracle rows ((smawkQ (oddRows rows) cols').eval oracle) cols'
    have := length_oddRows rows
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

private theorem reduceAux_spec [LinearOrder β] [DecidableLE β] {M : ℕ → ℕ → β} {m n : ℕ}
    (hTM : IsTotallyMonotone M m n) {rows colsAll : List ℕ}
    (hrows_ne : rows ≠ []) (hrows_pw : rows.Pairwise (· < ·)) (hrows_lt : ∀ r ∈ rows, r < m)
    (hcols_pw : colsAll.Pairwise (· < ·)) (hcols_lt : ∀ c ∈ colsAll, c < n) :
    ∀ stk rem,
      stk.length ≤ rows.length →
      (stk.reverse ++ rem).Sublist colsAll →
      (∀ (i : ℕ) (hi : i < rows.length) (c : ℕ),
        IsLeftmostMinOn M rows[i] colsAll c → c ∈ stk.reverse ++ rem) →
      (∀ (t : ℕ) (ht : t < stk.length) (i : ℕ) (hi : i < rows.length), i < stk.length - 1 - t →
        ¬ IsLeftmostMinOn M rows[i] colsAll stk[t]) →
      ∀ (i : ℕ) (hi : i < rows.length) (c : ℕ),
        IsLeftmostMinOn M rows[i] colsAll c →
        c ∈ (reduceAuxQ rows stk rem).eval (LEQuery.keyOracle (Function.uncurry M)) := by
  intro stk rem hstk hsub hsurv hdom
  fun_induction reduceAuxQ rows stk rem with
  | case1 stk => exact fun i hi c hc => by simpa using hsurv i hi c hc
  | case2 c cs ih =>
    exact ih (List.length_pos_iff.2 hrows_ne) (by simpa using hsub) (by simpa using hsurv)
      (fun _ _ _ _ hit => by simp at hit)
  | case3 top stk' c cs r ih1 ih2 ih3 =>
    set k := stk'.length
    simp only [List.length_cons] at hstk
    have hk_lt : k < rows.length := by omega
    have hr_eq : r = rows[k] := by simp [r, k, List.getD_eq_getElem?_getD, hk_lt]
    have htop_mem : top ∈ colsAll := hsub.subset (by simp)
    have hc_mem : c ∈ colsAll := hsub.subset (by simp)
    have htop_lt_c : top < c :=
      (List.pairwise_cons.1 (List.pairwise_append.1
        (by simpa [List.append_assoc] using hcols_pw.sublist hsub)).2.1).1 c List.mem_cons_self
    have hnot_c : M rows[k] top ≤ M rows[k] c →
        ∀ (i : ℕ) (hi : i < rows.length), i < k + 1 → ¬ IsLeftmostMinOn M rows[i] colsAll c := by
      intro hle i hi hik hcstar
      refine (hcstar.2.2 top htop_mem htop_lt_c).not_ge ?_
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with hil | rfl
      · exact hTM.le_of_le (hrows_lt _ (List.getElem_mem hi))
          (hrows_lt _ (List.getElem_mem hk_lt))
          (List.pairwise_iff_getElem.1 hrows_pw _ _ hi hk_lt hil)
          (hcols_lt top htop_mem) (hcols_lt c hc_mem) htop_lt_c hle
      · exact hle
    simp only [LEQuery.ask, FreeM.eval_liftBind, LEQuery.keyOracle_le]
    by_cases hcmp : decide (Function.uncurry M (r, top) ≤ Function.uncurry M (r, c)) = true
    · have hle : M rows[k] top ≤ M rows[k] c := hr_eq ▸ of_decide_eq_true hcmp
      simp only [hcmp, ↓reduceIte]
      split_ifs with hlen
      · refine ih1 (show k + 2 ≤ rows.length by omega) (by simpa using hsub)
          (fun i hi c' hc' => by simpa using hsurv i hi c' hc') fun t ht i hi hit => ?_
        cases t with
        | zero => exact hnot_c hle i hi (by simpa [k] using hit)
        | succ t =>
          exact hdom t (Nat.lt_of_succ_lt_succ ht) i hi (Nat.succ_sub_succ_eq_sub k t ▸ hit)
      · refine ih2 (show k + 1 ≤ rows.length by omega)
          (List.Sublist.trans (.append_left (.cons c (.refl cs)) _) hsub)
          (fun i hi c' hc' => ?_) hdom
        have hne : c' ≠ c := fun h => hnot_c hle i hi (by omega) (h ▸ hc')
        simpa [hne] using hsurv i hi c' hc'
    · have hgt : M rows[k] c < M rows[k] top :=
        lt_of_not_ge (hr_eq ▸ of_decide_eq_false (Bool.eq_false_iff.2 hcmp))
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      refine ih3 (by omega) (List.Sublist.trans (by simp [List.append_assoc]) hsub)
        (fun i hi c' hc' => ?_) (fun t ht i hi hit =>
          hdom (t + 1) (show t + 1 < k + 1 by omega) i hi (show i < k - (t + 1) by omega))
      have hne : c' ≠ top := fun h => by
        subst c'
        rcases lt_trichotomy i k with hik | rfl | hki
        · exact hdom 0 (Nat.zero_lt_succ k) i hi (show i < k by omega) hc'
        · exact hgt.not_ge (hc'.2.1 c hc_mem)
        · exact (hTM rows[k] (hrows_lt _ (List.getElem_mem hk_lt))
            rows[i] (hrows_lt _ (List.getElem_mem hi))
            (List.pairwise_iff_getElem.1 hrows_pw _ _ hk_lt hi hki)
            top (hcols_lt top htop_mem) c (hcols_lt c hc_mem) htop_lt_c hgt).not_ge
            (hc'.2.1 c hc_mem)
      simpa [hne] using hsurv i hi c' hc'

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
  | nil => exact fun _ hr => nomatch hr
  | cons r₀ rs =>
    intro r hr c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    refine hc.mono_subset hsub.subset (show c ∈ reduce M (r₀ :: rs) cols from ?_)
    simp only [reduce, reduceQ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    exact reduceAux_spec hTM (List.cons_ne_nil r₀ rs) hrows_pw hrows_lt hcols_pw hcols_lt
      [] cols (Nat.zero_le _) (by simp)
      (fun _ _ _ hc' => by simpa using hc'.1) (fun _ ht => nomatch ht) i hi c hc

private theorem scanMinQ_spec [LinearOrder β] [DecidableLE β] (M : ℕ → ℕ → β) (r : ℕ) :
    ∀ best cs, (best :: cs).Pairwise (· < ·) →
      IsLeftmostMinOn M r (best :: cs)
        ((scanMinQ r best cs).eval (LEQuery.keyOracle (Function.uncurry M))) := by
  intro best cs hpw
  induction cs generalizing best with
  | nil => simp [scanMinQ, IsLeftmostMinOn]
  | cons c cs ih =>
    obtain ⟨hbest_lt, hcs_pw⟩ := List.pairwise_cons.1 hpw
    have hbc : best < c := hbest_lt c List.mem_cons_self
    simp only [scanMinQ, LEQuery.ask, FreeM.eval_liftBind, LEQuery.keyOracle_le]
    by_cases hcmp :
        decide (Function.uncurry M (r, best) ≤ Function.uncurry M (r, c)) = true
    · have hle : M r best ≤ M r c := of_decide_eq_true hcmp
      simp only [hcmp, ↓reduceIte]
      obtain ⟨hmem, hres_le, hres_lt⟩ :=
        ih best (hpw.sublist (.cons_cons best (.cons c (.refl cs))))
      refine ⟨by simpa using (List.mem_cons.1 hmem).imp_right Or.inr, fun c' hc' => ?_,
        fun c' hc' hlt => ?_⟩
      · rcases List.mem_cons.1 hc' with rfl | hc'
        · exact hres_le c' List.mem_cons_self
        · exact (List.mem_cons.1 hc').elim
            (fun h => h ▸ (hres_le best List.mem_cons_self).trans hle)
            (fun h => hres_le c' (List.mem_cons_of_mem best h))
      · rcases List.mem_cons.1 hc' with rfl | hc'
        · exact hres_lt c' List.mem_cons_self hlt
        · exact (List.mem_cons.1 hc').elim
            (fun h => (hres_lt best List.mem_cons_self (hbc.trans (h ▸ hlt))).trans_le (h ▸ hle))
            (fun h => hres_lt c' (List.mem_cons_of_mem best h) hlt)
    · have hgt : M r c < M r best :=
        lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.2 hcmp))
      simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hmem, hres_le, hres_lt⟩ := ih c hcs_pw
      exact ⟨List.mem_cons_of_mem best hmem,
        List.forall_mem_cons.2 ⟨(hres_le c List.mem_cons_self).trans hgt.le, hres_le⟩,
        List.forall_mem_cons.2 ⟨fun _ => (hres_le c List.mem_cons_self).trans_lt hgt, hres_lt⟩⟩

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
  | case2 r₀ _ remCols =>
    simpa using List.Forall₂.cons (minColQ_spec M r₀ hcols_ne hcols_pw) .nil
  | case3 r₀ r₁ rest m₁ oddRest remCols pref suff hsplit ih =>
    obtain ⟨hr0_lt, htail_pw⟩ := List.pairwise_cons.1 hrows_pw
    obtain ⟨hr1_lt, hrest_pw⟩ := List.pairwise_cons.1 htail_pw
    obtain ⟨hrem_eq, after, rfl⟩ := splitAtElem_some hsplit
    let .cons hm₁ hoddRest := hodd
    have hr₁_lt : r₁ < m := hrows_lt r₁ (by simp)
    have hpref_sub : (pref ++ [m₁]).Sublist remCols :=
      hrem_eq ▸ .append_left (.cons_cons m₁ (List.nil_sublist after)) pref
    have hsuff_sub : (m₁ :: after).Sublist remCols := hrem_eq ▸ List.sublist_append_right pref _
    have hpw_app := List.pairwise_append.1 (hrem_eq ▸ hcols_pw)
    obtain ⟨c₀, hc₀⟩ := exists_isLeftmostMinOn M r₀ hcols_ne
    have hc₀_le : c₀ ≤ m₁ := hTM.leftmostMinOn_mono hcols_lt (hrows_lt r₀ List.mem_cons_self)
      hr₁_lt (hr0_lt r₁ List.mem_cons_self) hc₀ hm₁
    have hc₀_in_pref : c₀ ∈ pref ++ [m₁] := by
      rcases by simpa [hrem_eq] using hc₀.1 with hp | rfl | ha
      · simp [hp]
      · simp
      · have := (List.pairwise_cons.1 hpw_app.2.1).1 c₀ ha
        omega
    have hm0_eq := (minColQ_spec M r₀ (by simp) (hcols_pw.sublist hpref_sub)).unique
      (hc₀.mono_subset hpref_sub.subset hc₀_in_pref)
    have hiff (r : ℕ) (hr : r ∈ rest) (c : ℕ) :
        IsLeftmostMinOn M r remCols c ↔ IsLeftmostMinOn M r (m₁ :: after) c := by
      have hfwd {c' : ℕ} (hc' : IsLeftmostMinOn M r remCols c') :
          IsLeftmostMinOn M r (m₁ :: after) c' := by
        have hge : m₁ ≤ c' := hTM.leftmostMinOn_mono hcols_lt hr₁_lt
          (hrows_lt r (by simp [hr])) (hr1_lt r hr) hm₁ hc'
        refine hc'.mono_subset hsuff_sub.subset ?_
        rcases List.mem_append.1 (hrem_eq ▸ hc'.1) with hp | hs
        · have := hpw_app.2.2 c' hp m₁ List.mem_cons_self
          omega
        · exact hs
      refine ⟨hfwd, fun hc_s => ?_⟩
      obtain ⟨cstar, hcstar⟩ := exists_isLeftmostMinOn M r hcols_ne
      rwa [hc_s.unique (hfwd hcstar)]
    have htail_suff := ih hrest_pw (fun r hr => hrows_lt r (by simp [hr])) (List.cons_ne_nil _ _)
      (hcols_pw.sublist hsuff_sub) (fun c hc => hcols_lt c (hsuff_sub.subset hc))
      (List.forall₂_iff_get.2 ⟨hoddRest.length_eq, fun i h₁ h₂ =>
        (hiff _ ((oddRows_sublist rest).subset (List.get_mem _ ⟨i, h₁⟩)) _).1
          (hoddRest.get h₁ h₂)⟩)
    simp only [FreeM.eval_bind, FreeM.eval_pure, hm0_eq]
    exact .cons hc₀ (.cons hm₁ (List.forall₂_iff_get.2 ⟨htail_suff.length_eq, fun i h₁ h₂ =>
      (hiff _ (List.get_mem _ ⟨i, h₁⟩) _).2 (htail_suff.get h₁ h₂)⟩))
  | case4 _ _ _ _ _ _ hsplit _ =>
    cases hodd with
    | cons hm₁ _ => exact absurd hm₁.1 (splitAtElem_eq_none_iff.1 hsplit)
  | case5 => cases hodd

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
  | case2 _ _ hcol | case4 _ _ _ _ hcol => exact absurd (List.isEmpty_iff.1 hcol) hcols_ne
  | case3 cols r _ =>
    obtain ⟨hlen, -, hpres⟩ := reduce_spec hTM hrows_pw hrows_lt hcols_pw hcols_lt
    obtain ⟨cstar, hcstar⟩ := exists_isLeftmostMinOn M r hcols_ne
    have hmem : cstar ∈ reduce M [r] cols := (hpres r List.mem_cons_self cstar hcstar).1
    obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (le_antisymm hlen (List.length_pos_of_mem hmem))
    obtain rfl : cstar = a := List.mem_singleton.1 (ha ▸ hmem)
    change List.Forall₂ (fun r c => IsLeftmostMinOn M r cols c) [r] (reduce M [r] cols)
    simp only [ha]
    exact .cons hcstar .nil
  | case5 cols r₀ r₁ rest _ ih =>
    set rows := r₀ :: r₁ :: rest
    set cols' := reduce M rows cols
    obtain ⟨-, hsub, hpres⟩ := reduce_spec hTM hrows_pw hrows_lt hcols_pw hcols_lt
    obtain ⟨c₀, hc₀⟩ := exists_isLeftmostMinOn M r₀ hcols_ne
    have hcols'_ne : cols' ≠ [] := List.ne_nil_of_mem (hpres r₀ List.mem_cons_self c₀ hc₀).1
    have hcols'_pw : cols'.Pairwise (· < ·) := hcols_pw.sublist hsub
    have hcols'_lt : ∀ c ∈ cols', c < n := fun c hc => hcols_lt c (hsub.subset hc)
    have hodd_sub := oddRows_sublist rows
    have hodd_spec := ih cols' (hrows_pw.sublist hodd_sub)
      (fun r hr => hrows_lt r (hodd_sub.subset hr)) hcols'_ne hcols'_pw hcols'_lt
    have hinterp := interpQ_spec hTM rows
      ((smawkQ (oddRows rows) cols').eval (LEQuery.keyOracle (Function.uncurry M))) cols'
      hrows_pw hrows_lt hcols'_ne hcols'_pw hcols'_lt hodd_spec
    simp only [FreeM.eval_bind]
    refine List.forall₂_iff_get.2 ⟨hinterp.length_eq, fun i h₁ h₂ => ?_⟩
    obtain ⟨cstar, hcstar⟩ := exists_isLeftmostMinOn M (rows.get ⟨i, h₁⟩) hcols_ne
    have hc := hinterp.get h₁ h₂
    exact (hc.unique (hpres _ (List.get_mem _ ⟨i, h₁⟩) cstar hcstar)).symm ▸ hcstar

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
  have hget := h.get (i := i) (by simpa using hi)
    (by
      rw [← h.length_eq, List.length_range]
      exact hi)
  simpa only [rowMinima, List.get_eq_getElem, List.getElem_range] using
    isLeftmostMinOn_range_iff.1 hget

end Cslib.Algorithms.Lean.Matrix.SMAWK
