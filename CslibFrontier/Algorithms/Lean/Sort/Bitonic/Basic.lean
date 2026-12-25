/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Order.MinMax
import Batteries.Data.Vector.Lemmas
import Mathlib.Data.List.FinRange

/-!
# Batcher sorting on finite tuples

The algorithm sorts a power-of-two tuple of records by a separate key. Each layer compares
corresponding records in two halves and moves whole records. Ascending comparisons retain ties;
descending comparisons reverse the ascending result, including ties. The complete sorter is
not a stable sorting algorithm.

## Main definitions

* `Cslib.BitonicSort.arity`: the power-of-two number of records, with a definitional split.
* `Cslib.BitonicSort.IsBitonic`: the four-point lattice invariant used by bitonic merge.
* `Cslib.BitonicSort.compareLayer`: one layer of independent comparisons.
* `Cslib.BitonicSort.merge`: recursively merge a bitonic tuple.
* `Cslib.BitonicSort.sort`: Batcher's recursive sorter.
* `Cslib.BitonicSort.mergeVector`, `Cslib.BitonicSort.sortVector`: the same algorithms on
  vectors, storing each layer once.
* `Cslib.BitonicSort.sortImpl`: compiler implementation of `sort` that reads the stored vector
  from depth 2 on.

## Main results

* `Cslib.BitonicSort.compareLayer_perm`, `Cslib.BitonicSort.merge_perm`, and
  `Cslib.BitonicSort.sort_perm`: each stage preserves the multiset of complete records.
* `Cslib.BitonicSort.get_mergeVector`, `Cslib.BitonicSort.get_sortVector`: the stored vectors
  agree with `merge` and `sort`.
* `Cslib.BitonicSort.sort_eq_sortImpl`: proved compiler replacement, so from depth 2 on
  executed `sort` reads each layer from a vector instead of recomputing it through nested
  closures. The compiler applies `sortImpl` to the index as well, so each executed read of a
  `sort` result rebuilds the vector. This module does not certify a runtime bound.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968].
* Adapted from MassProduction/SortingSemantics/Defs.lean and
  MassProduction/SortingSemantics/Internal.lean in
  [S. Schlesinger, *Boolean circuit mass production formalization*][Schlesinger2026MassProduction].
-/

@[expose] public section

namespace Cslib.BitonicSort

variable {α κ : Type*}

/-- The number of records at a given depth, with a definitional split into two equal halves. -/
def arity : ℕ → ℕ
  | 0 => 1
  | depth + 1 => arity depth + arity depth

/-- The arity at `depth` is `2 ^ depth`. -/
@[simp] theorem arity_eq_two_pow (depth : ℕ) : arity depth = 2 ^ depth := by
  induction depth with
  | zero => rfl
  | succ depth ih => simp [arity, ih, Nat.pow_succ, Nat.mul_two]

/-- A sorter of depth `d ≥ 1` has `2 ^ (d - 1)` comparator leaves of two records each, so
the records of leaf `q` end at most at `arity d`. -/
theorem two_mul_add_two_le_arity {d q : ℕ} (hd : 1 ≤ d) (hq : q < 2 ^ (d - 1)) :
    2 * q + 2 ≤ arity d := by
  rw [arity_eq_two_pow, ← Nat.sub_add_cancel hd, Nat.pow_succ]
  omega

/-- Four-point lattice invariant for bitonic merge. The four indices are in cyclic order;
the two inequalities exclude alternating high and low values. -/
def IsBitonic [LinearOrder κ] {n : ℕ} (input : Fin n → κ) : Prop :=
  ∀ i j k l, i < j → j < k → k < l →
    min (input i) (input k) ≤ max (input j) (input l) ∧
      min (input j) (input l) ≤ max (input i) (input k)

/-- Compare corresponding records in the two halves. Descending order reverses the ascending
comparison, so descending ties are exchanged. -/
def compareLayer [LinearOrder κ] (key : α → κ) {n : ℕ} (ascending : Bool)
    (input : Fin (n + n) → α) : Fin (n + n) → α :=
  input ∘ source key ascending input
where
  /-- The source position selected by a layer; corresponding positions are exchanged together. -/
  source (key : α → κ) {n : ℕ} (ascending : Bool)
      (input : Fin (n + n) → α) :
      Fin (n + n) → Fin (n + n) :=
    let exchange (i : Fin n) :=
      let outOfOrder := key (input (Fin.natAdd n i)) < key (input (Fin.castAdd n i))
      if ascending then outOfOrder else ¬outOfOrder
    Fin.addCases
      (fun i => if exchange i then Fin.natAdd n i else Fin.castAdd n i)
      (fun i => if exchange i then Fin.castAdd n i else Fin.natAdd n i)

/-- Merge a bitonic tuple by comparing corresponding halves and recursively merging each half. -/
def merge [LinearOrder κ] (key : α → κ) : (depth : ℕ) → Bool →
    (Fin (arity depth) → α) → Fin (arity depth) → α
  | 0, _, input => input
  | depth + 1, ascending, input =>
    let compared := compareLayer key (n := arity depth) ascending input
    Fin.append
      (merge key depth ascending (compared ∘ Fin.castAdd (arity depth)))
      (merge key depth ascending (compared ∘ Fin.natAdd (arity depth)))

/-- Sort each half in opposite directions, then merge the resulting bitonic tuple. -/
def sort [LinearOrder κ] (key : α → κ) : (depth : ℕ) → Bool →
    (Fin (arity depth) → α) → Fin (arity depth) → α
  | 0, _, input => input
  | depth + 1, ascending, input =>
    merge key (depth + 1) ascending (Fin.append
      (sort key depth true (input ∘ Fin.castAdd (arity depth)))
      (sort key depth false (input ∘ Fin.natAdd (arity depth))))

private theorem source_involutive [LinearOrder κ] (key : α → κ) {n : ℕ}
    (ascending : Bool) (input : Fin (n + n) → α) :
    Function.Involutive (compareLayer.source key ascending input) := by
  intro index
  cases index using Fin.addCases <;>
    simp only [compareLayer.source, Fin.addCases_left, Fin.addCases_right] <;>
    split_ifs <;> simp_all [-Fin.natAdd_eq_addNat]

/-- A layer preserves the multiset of complete records, even when some keys agree. -/
theorem compareLayer_perm [LinearOrder κ] (key : α → κ) {n : ℕ}
    (ascending : Bool) (input : Fin (n + n) → α) :
    (List.ofFn (compareLayer key ascending input)).Perm (List.ofFn input) :=
  (Function.Involutive.toPerm _ (source_involutive key ascending input)).ofFn_comp_perm input

private theorem perm_fin_append {m : ℕ} {f₁ f₂ : Fin m → α} {g : Fin (m + m) → α}
    (h1 : (List.ofFn f₁).Perm (List.ofFn (g ∘ Fin.castAdd m)))
    (h2 : (List.ofFn f₂).Perm (List.ofFn (g ∘ Fin.natAdd m))) :
    (List.ofFn (Fin.append f₁ f₂)).Perm (List.ofFn g) := by
  simpa only [← List.ofFn_fin_append, Function.comp_def, Fin.append_castAdd_natAdd] using
    h1.append h2

/-- Bitonic merge preserves the multiset of complete records on every input. -/
theorem merge_perm [LinearOrder κ] (key : α → κ) (depth : ℕ)
    (ascending : Bool) (input : Fin (arity depth) → α) :
    (List.ofFn (merge key depth ascending input)).Perm (List.ofFn input) := by
  induction depth generalizing ascending with
  | zero => exact List.Perm.refl _
  | succ depth ih =>
    exact (perm_fin_append (ih ascending _) (ih ascending _)).trans
      (compareLayer_perm key ascending input)

/-- Batcher sorting preserves complete records, not merely their projected keys. -/
theorem sort_perm [LinearOrder κ] (key : α → κ) (depth : ℕ)
    (ascending : Bool) (input : Fin (arity depth) → α) :
    (List.ofFn (sort key depth ascending input)).Perm (List.ofFn input) := by
  induction depth generalizing ascending with
  | zero => exact List.Perm.refl _
  | succ depth ih =>
    exact (merge_perm key (depth + 1) ascending _).trans
      (perm_fin_append (ih true _) (ih false _))

/-- Bitonic merge on a vector. Each layer and each merged half is stored once, so a record is
read from the previous layer without recomputing earlier layers. -/
def mergeVector [LinearOrder κ] (key : α → κ) : (depth : ℕ) → Bool →
    Vector α (arity depth) → Vector α (arity depth)
  | 0, _, input => input
  | depth + 1, ascending, input =>
    let compared := Vector.ofFn (compareLayer key (n := arity depth) ascending input.get)
    Vector.ofFn (Fin.append
      (mergeVector key depth ascending (.ofFn (compared.get ∘ Fin.castAdd (arity depth)))).get
      (mergeVector key depth ascending (.ofFn (compared.get ∘ Fin.natAdd (arity depth)))).get)

/-- Batcher sorting on a vector, storing each sorted half and each merge layer once. -/
def sortVector [LinearOrder κ] (key : α → κ) : (depth : ℕ) → Bool →
    Vector α (arity depth) → Vector α (arity depth)
  | 0, _, input => input
  | depth + 1, ascending, input =>
    mergeVector key (depth + 1) ascending (.ofFn (Fin.append
      (sortVector key depth true (.ofFn (input.get ∘ Fin.castAdd (arity depth)))).get
      (sortVector key depth false (.ofFn (input.get ∘ Fin.natAdd (arity depth)))).get))

private theorem get_ofFn_eq {n : ℕ} (f : Fin n → α) : (Vector.ofFn f).get = f :=
  funext (Vector.get_ofFn f)

/-- The stored merge agrees with `merge`. -/
@[simp] theorem get_mergeVector [LinearOrder κ] (key : α → κ) (depth : ℕ) (ascending : Bool)
    (input : Vector α (arity depth)) :
    (mergeVector key depth ascending input).get = merge key depth ascending input.get := by
  induction depth generalizing ascending with
  | zero => rfl
  | succ depth ih =>
    funext i
    simp only [mergeVector, merge, ih, get_ofFn_eq]
    exact Vector.get_ofFn _ i

/-- The stored sort agrees with `sort`. -/
@[simp] theorem get_sortVector [LinearOrder κ] (key : α → κ) (depth : ℕ) (ascending : Bool)
    (input : Vector α (arity depth)) :
    (sortVector key depth ascending input).get = sort key depth ascending input.get := by
  induction depth generalizing ascending with
  | zero => rfl
  | succ depth ih =>
    funext i
    simp only [sortVector, sort, get_mergeVector, ih, get_ofFn_eq]
    exact congrFun (congrArg (merge key (depth + 1) ascending) (get_ofFn_eq _)) i

/-- Compiler implementation of `sort`, reading a stored vector from depth 2 on. Depths 0 and 1
keep the closures, which are cheaper there. The compiler applies it to the index as well, so each
executed read rebuilds the vector; callers that read every entry can keep `sortVector`. -/
def sortImpl [LinearOrder κ] (key : α → κ) : (depth : ℕ) → Bool →
    (Fin (arity depth) → α) → Fin (arity depth) → α
  | 0, _, input => input
  | 1, ascending, input => merge key 1 ascending input
  | depth + 2, ascending, input => (sortVector key (depth + 2) ascending (.ofFn input)).get

/-- Proved compiler replacement of `sort` by `sortImpl`. -/
@[csimp] theorem sort_eq_sortImpl : @sort = @sortImpl := by
  funext α κ _ key depth ascending input
  match depth with
  | 0 => rfl
  | 1 => exact congrArg (merge key 1 ascending) (Fin.append_castAdd_natAdd (f := input))
  | depth + 2 => rw [sortImpl, get_sortVector, get_ofFn_eq]

end Cslib.BitonicSort
