/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.DecisionTree.QueryTree
public import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Query complexity of identifying a linear Boolean function

Given black-box query access to an unknown linear Boolean function `parityOn S : (ι → Bool) → Bool`,
determining the subset `S : Finset ι` takes exactly `n = Fintype.card ι` queries
[O'Donnell, Exercise 1.27][ODonnell2014]:

* **Sufficiency** (`BitString.linearIdTree`, `BitString.eval_linearIdTree_parityOn`): querying the
  `n` standard basis vectors `e_i` recovers every membership bit `i ∈ S` in `n` non-adaptive
  queries.
* **Exact threshold and necessity** (`BitString.exists_queryTree_identifies_parityOn_iff`): any
  adaptive deterministic query tree making `q` Boolean queries has at most `2 ^ q` distinct leaves,
  so a `q`-query tree identifying every linear function exists if and only if `Fintype.card ι ≤ q`.

## Main definitions

* `Cslib.BitString.linearIdTree`: a `QueryTree` making `Fintype.card ι` queries that identifies
  every linear Boolean function `parityOn S`.

## Main results

* `Cslib.BitString.eval_linearIdTree_parityOn`: `linearIdTree` recovers `S` from `parityOn S`.
* `Cslib.BitString.exists_queryTree_identifies_parityOn_iff`: `n` queries are necessary and
  sufficient to identify all linear functions.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Cslib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Query each basis vector in `l`, inserting coordinate `i` into `acc` when the oracle returns
`true`. -/
private def linearIdTreeAux :
    (l : List ι) → Finset ι → QueryTree (ι → Bool) Bool (Finset ι) l.length
  | [], acc => .ret acc
  | i :: rest, acc =>
      .query (fun j => decide (j = i)) fun b =>
        linearIdTreeAux rest (if b then insert i acc else acc)

omit [Fintype ι] in
private theorem eval_linearIdTreeAux (S : Finset ι) :
    ∀ (l : List ι) (acc : Finset ι),
      (linearIdTreeAux l acc).eval (parityOn S) = acc ∪ (l.toFinset ∩ S)
  | [], acc => by simp [linearIdTreeAux]
  | i :: rest, acc => by
      simp only [linearIdTreeAux, QueryTree.eval_query, eval_linearIdTreeAux]
      have hbasis : parityOn S (fun j => decide (j = i)) = decide (i ∈ S) := by
        rw [parityOn_eq_sum]
        have hsum : (∑ j ∈ S, decide (j = i)) = ∑ j ∈ S, if j = i then (true : Bool) else false :=
          sum_congr rfl fun j _ => by by_cases hj : j = i <;> simp [hj]
        rw [hsum]
        by_cases hi : i ∈ S
        · rw [sum_eq_single_of_mem i hi fun j _ hji => by
            simp only [hji, ↓reduceIte]
            rfl]
          simp [hi]
        · rw [sum_eq_zero fun j hj => by
            simp only [show j ≠ i from fun h => hi (h ▸ hj), ↓reduceIte]
            rfl]
          simp only [hi, decide_false]
          rfl
      rw [hbasis]
      ext j
      by_cases hi : i ∈ S
      · simp only [hi, decide_true, ↓reduceIte, mem_union, mem_insert, List.toFinset_cons,
          mem_inter]
        grind
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, mem_union,
          List.toFinset_cons, mem_inter, mem_insert]
        grind

/-- The non-adaptive `n`-query tree that queries the `n` standard basis vectors to identify a
linear Boolean function [O'Donnell, Exercise 1.27][ODonnell2014]. -/
noncomputable def linearIdTree (ι : Type*) [Fintype ι] [DecidableEq ι] :
    QueryTree (ι → Bool) Bool (Finset ι) (Fintype.card ι) :=
  (linearIdTreeAux (univ : Finset ι).toList ∅).weaken
    (le_of_eq ((Finset.length_toList (univ : Finset ι)).trans card_univ))

/-- **`n` queries suffice to identify a linear function**
[O'Donnell, Exercise 1.27][ODonnell2014]: `linearIdTree ι` recovers `S` for every `parityOn S`. -/
theorem eval_linearIdTree_parityOn (S : Finset ι) :
    (linearIdTree ι).eval (parityOn S) = S := by
  rw [linearIdTree, QueryTree.eval_weaken, eval_linearIdTreeAux]
  ext i
  simp

/-- The finite set of all outputs appearing at the leaves of a Boolean-answer query tree. -/
private def queryTreeLeaves {α β : Type*} [DecidableEq β] :
    {q : ℕ} → QueryTree α Bool β q → Finset β
  | _, .ret b => {b}
  | _, .query _ next => queryTreeLeaves (next false) ∪ queryTreeLeaves (next true)

private theorem eval_mem_queryTreeLeaves {α β : Type*} [DecidableEq β] :
    ∀ {q : ℕ} (t : QueryTree α Bool β q) (x : α → Bool), t.eval x ∈ queryTreeLeaves t
  | _, .ret b, _ => mem_singleton_self b
  | _, .query i next, x => by
      simp only [QueryTree.eval_query, queryTreeLeaves, mem_union]
      cases hx : x i
      · exact Or.inl (eval_mem_queryTreeLeaves (next false) x)
      · exact Or.inr (eval_mem_queryTreeLeaves (next true) x)

private theorem card_queryTreeLeaves_le_two_pow {α β : Type*} [DecidableEq β] :
    ∀ {q : ℕ} (t : QueryTree α Bool β q), #(queryTreeLeaves t) ≤ 2 ^ q
  | _, .ret _ => by simp only [queryTreeLeaves, card_singleton]; exact Nat.one_le_two_pow
  | q + 1, .query _ next => by
      simp only [queryTreeLeaves]
      have h1 := card_queryTreeLeaves_le_two_pow (next false)
      have h2 := card_queryTreeLeaves_le_two_pow (next true)
      have hu := card_union_le (queryTreeLeaves (next false)) (queryTreeLeaves (next true))
      rw [pow_succ']
      omega

omit [DecidableEq ι] in
/-- **`n` queries are necessary to identify a linear function**
[O'Donnell, Exercise 1.27][ODonnell2014]: no deterministic adaptive query tree making fewer than
`Fintype.card ι` queries can identify every linear function `parityOn S`. -/
private theorem not_exists_queryTree_identifies_parityOn {q : ℕ} (hq : q < Fintype.card ι) :
    ¬ ∃ t : QueryTree (ι → Bool) Bool (Finset ι) q, ∀ S : Finset ι, t.eval (parityOn S) = S := by
  classical
  rintro ⟨t, ht⟩
  have hsub : (univ : Finset (Finset ι)) ⊆ queryTreeLeaves t := fun S _ => by
    rw [← ht S]
    exact eval_mem_queryTreeLeaves t (parityOn S)
  have hcard : 2 ^ Fintype.card ι ≤ 2 ^ q := by
    calc 2 ^ Fintype.card ι = #(univ : Finset (Finset ι)) := by simp
      _ ≤ #(queryTreeLeaves t) := card_le_card hsub
      _ ≤ 2 ^ q := card_queryTreeLeaves_le_two_pow t
  have hlt : 2 ^ q < 2 ^ Fintype.card ι := Nat.pow_lt_pow_right (by norm_num) hq
  omega

omit [DecidableEq ι] in
/-- **`n` queries are necessary and sufficient to identify a linear function**
[O'Donnell, Exercise 1.27][ODonnell2014]. -/
theorem exists_queryTree_identifies_parityOn_iff (q : ℕ) :
    (∃ t : QueryTree (ι → Bool) Bool (Finset ι) q, ∀ S : Finset ι, t.eval (parityOn S) = S) ↔
      Fintype.card ι ≤ q := by
  classical
  refine ⟨fun h => by_contra fun hlt => not_exists_queryTree_identifies_parityOn (by omega) h,
    fun hle => ⟨(linearIdTree ι).weaken hle, fun S => ?_⟩⟩
  rw [QueryTree.eval_weaken, eval_linearIdTree_parityOn]

end Cslib.BitString
