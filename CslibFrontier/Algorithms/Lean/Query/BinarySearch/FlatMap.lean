/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
import CslibFrontier.Foundations.Data.List.FlatMapPositions

/-!
# Binary search for an entry of a flattened list

To locate an entry at offset `j`, use `lowerBound` to test whether each block ends at
or before `j`. Empty blocks create repeated prefix lengths, but for in-range positions
the selected block contains the entry. Only prefixes of the given list matter.

These original results concern functional correctness. They do not charge for computing
prefix lengths or retrieving the selected block.

## Main definitions

* `Cslib.Algorithms.Lean.locateBlock` selects a block by binary search on its boundaries.

## Main results

* `Cslib.Algorithms.Lean.locateBlock_spec` brackets an in-range position.

* `Cslib.Algorithms.Lean.lowerBound_bracket` finds a true-to-false transition between
  given endpoints, even if the predicate changes direction elsewhere.
* `Cslib.ForMathlib.List.getElem?_flatMap_lowerBound` reduces lookup to one block using its prefix
  offset.
-/

public section

namespace Cslib.Algorithms.Lean

/-- Given opposite truth values at `lo` and `hi + 1`, search the intervening positions.
The result is the index of a true value followed by a false value. Without monotonicity
this need not be the first such transition. -/
theorem lowerBound_bracket (P : ℕ → Prop) [DecidablePred P] {lo hi : ℕ}
    (hle : lo ≤ hi) (hl : P lo) (hr : ¬ P (hi + 1)) :
    let i := lowerBound (fun j => decide (P (j + 1))) lo hi
    lo ≤ i ∧ i ≤ hi ∧ P i ∧ ¬ P (i + 1) := by
  have hb := lowerBound_bounds (fun j => decide (P (j + 1))) lo hi
  rw [max_eq_right hle] at hb
  refine ⟨hb.1, hb.2, ?_⟩
  clear hb
  fun_induction lowerBound (fun j => decide (P (j + 1))) lo hi with
  | case1 lo hi hlt hp ih => exact ih (by omega) (of_decide_eq_true hp) hr
  | case2 lo hi hlt hp ih => exact ih (by omega) hl (fun h => hp (decide_eq_true h))
  | case3 lo hi h => exact ⟨hl, (show lo = hi by omega) ▸ hr⟩

/-- Search the prefix boundaries of `k` blocks for the block containing `x`.
For `S 0 ≤ x < S k` the chosen block contains `x`. Outside this range the index has no
such guarantee. In particular, for `k = 0` the search returns zero and there is no block. -/
@[expose] def locateBlock (S : ℕ → ℕ) (k x : ℕ) : ℕ :=
  lowerBound (fun j => decide (S (j + 1) ≤ x)) 0 (k - 1)

/-- A position in `[S 0, S k)` lies in block `locateBlock S k x`, which is one of the `k` blocks.
No monotonicity of `S` is needed. -/
theorem locateBlock_spec {S : ℕ → ℕ} {k x : ℕ} (hx : x < S k) (h₀ : S 0 ≤ x) :
    locateBlock S k x < k ∧ S (locateBlock S k x) ≤ x ∧ x < S (locateBlock S k x + 1) := by
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by subst h; omega
  obtain ⟨_, hj, hl, hr⟩ := lowerBound_bracket (fun t => S t ≤ x)
    (Nat.zero_le (k - 1)) h₀ (by simpa [Nat.sub_add_cancel hk] using hx)
  exact ⟨Nat.lt_of_le_pred hk hj, hl, lt_of_not_ge hr⟩

end Cslib.Algorithms.Lean

open Cslib.Algorithms.Lean

namespace Cslib.ForMathlib.List

/-- Given the prefix lengths `S` of a list of blocks, find the block containing position
`j` by binary search. A position beyond the last block yields `none`. -/
theorem getElem?_flatMap_lowerBound {α β : Type*} (l : List α) (f : α → List β)
    (S : ℕ → ℕ) (hS : ∀ i ≤ l.length, S i = ((l.take i).flatMap f).length) (j : ℕ) :
    let i := locateBlock S l.length j
    (l.flatMap f)[j]? =
      if j < S l.length then l[i]?.bind (fun x => (f x)[j - S i]?) else none := by
  intro i
  have hlen : S l.length = (l.flatMap f).length := by simpa using hS l.length le_rfl
  split_ifs with hj
  · have h0 : S 0 ≤ j := by simp [hS 0 (Nat.zero_le _)]
    obtain ⟨hi', hlo, hhi⟩ : i < l.length ∧ S i ≤ j ∧ j < S (i + 1) := locateBlock_spec hj h0
    rw [hS (i + 1) hi', List.take_succ_eq_append_getElem hi', List.flatMap_append,
      List.flatMap_singleton, List.length_append, ← hS i hi'.le] at hhi
    have hlocal : j - S i < (f l[i]).length := by omega
    rw [List.getElem?_eq_getElem hi', Option.bind_some, List.getElem?_eq_getElem hlocal,
      List.getElem?_eq_getElem (hlen ▸ hj)]
    congr 1
    refine Eq.trans ?_ (List.getElem_flatMap_prefix_add l f hi' hlocal)
    congr 1
    rw [← hS i hi'.le]
    omega
  · exact List.getElem?_eq_none (by omega)

end Cslib.ForMathlib.List

-- The transition skips empty blocks between two nonempty blocks.
private example :
    locateBlock (fun t => ([1, 0, 0, 2].take t).sum) 4 1 = 3 := by
  rw [locateBlock, lowerBound, dite_eq_left (by decide), ite_eq_left (by decide),
    lowerBound, dite_eq_left (by decide), ite_eq_left (by decide),
    lowerBound_of_le _ (by decide)]
