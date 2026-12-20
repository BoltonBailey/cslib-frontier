/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
import CslibFrontier.Foundations.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums over ranges, consecutive blocks and residue classes

Small facts about list sums and lists of natural numbers.

* **Sums over ranges.** A list sum over `List.range n` is the `Finset` sum over `range n`
  (`List.sum_map_range_eq_sum_range`); a list is its entries at `0, …, length - 1`
  (`List.map_getD_range`), and counting selected positions counts the selected entries
  (`List.length_filter_range_getD`); sums over a `flatMap` and of a filter's length
  (`List.sum_map_flatMap`, `List.length_filter_eq_sum`), and a `Finset` sum of list sums is a
  list sum of `Finset` sums (`Finset.sum_list_sum_comm`).
* **Consecutive blocks.** Numbering blocks of sizes `w 0, w 1, …` consecutively, block `b` is
  `List.blockRange w b`, starting at `List.blockStart w b`; the blocks below `B` are the numbers
  below `List.blockStart w B` (`List.flatMap_blockRange`). The pairs `g J + h` for `g < G`,
  `h < J` are the numbers below `G J` (`List.flatMap_range_mul`). Slicing a length-`r * m` list
  into `r` consecutive length-`m` blocks matches `L` iff the list equals `(List.ofFn L).flatten`
  (`List.sliceBlocks_iff_eq_flatten`).
* **Residue classes.** `List.residueClass J m g` is the numbers `i` below `m` with `i % J = g`.
  Summing over the residue classes modulo `J > 0` sums over the list (`List.sum_filter_mod`),
  and a residue class below `m` has at most `m / J + 1` numbers
  (`List.length_residueClass_le`). The indexed positions in the residue lists are in bijection
  with the original indices (`List.bijective_residueIndex`).

## Main definitions

* `List.blockStart`, `List.blockRange`: starting offset and index list of consecutive blocks.
* `List.residueClass`, `List.residueIndex`: a residue class below `m` and the map from local
  residue-group positions back to `Fin m`.

## Main results

* `List.sum_map_range_eq_sum_range`, `List.map_getD_range`, `List.length_filter_range_getD`,
  `List.sum_range_getD_eq_sum_map`, `List.sum_map_flatMap`, `List.length_filter_eq_sum`,
  `Finset.sum_list_sum_comm`: sums and filtered counts over ranges and lists.
* `List.flatMap_blockRange`, `List.flatMap_range_mul`, `List.sliceBlocks_iff_eq_flatten`:
  consecutive blocks.
* `List.bijective_residueIndex`, `List.sum_filter_mod`, `List.sum_residueClass`,
  `List.sum_length_filter_mod`, `List.length_residueClass_le`: residue classes.
-/

public section

open Finset

namespace List

/-! ### Sums over ranges -/

/-- A list sum over `List.range n` is the `Finset` sum over `range n`. -/
theorem sum_map_range_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i :=
  (List.sum_map_range n f).trans (Finset.sum_range f).symm

/-- A list is its entries at `0, …, length - 1`. -/
theorem map_getD_range {α : Type*} (l : List α) (x : α) :
    (List.range l.length).map (l.getD · x) = l := by
  exact List.ext_getElem (by simp) fun _ _ h₂ => by simp [List.getElem?_eq_getElem h₂]

/-- The number of valid positions whose entries satisfy a predicate is the filtered list length. -/
theorem length_filter_range_getD {α : Type*} (l : List α) (d : α) (p : α → Bool) :
    ((List.range l.length).filter fun i => p (l.getD i d)).length = (l.filter p).length := by
  simpa only [filter_map, length_map, Function.comp_def] using
    congrArg (fun xs => (xs.filter p).length) (map_getD_range l d)

/-- Summing over the valid indices of a list sums its mapped entries. -/
theorem sum_range_getD_eq_sum_map {α M : Type*} [AddCommMonoid M]
    (l : List α) (d : α) (f : α → M) :
    ∑ i ∈ Finset.range l.length, f (l.getD i d) = (l.map f).sum := by
  have h := congrArg (fun xs => (xs.map f).sum) (map_getD_range l d)
  simpa only [map_map, Function.comp_def, sum_map_range_eq_sum_range] using h

/-- A sum over a `flatMap` sums the inner sums. -/
theorem sum_map_flatMap {α β M : Type*} [AddMonoid M] (l : List α) (f : α → List β)
    (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih]

/-- The length of a filtered list counts its elements satisfying the predicate. -/
theorem length_filter_eq_sum {α : Type*} (l : List α) (q : α → Bool) :
    (l.filter q).length = (l.map fun x => if q x then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases hx : q x <;> simp [hx, ih, Nat.add_comm]

end List

/-- A `Finset` sum of list sums is the list sum of the `Finset` sums. -/
theorem Finset.sum_list_sum_comm {ι α : Type*} (s : Finset ι) (l : List α) (f : ι → α → ℕ) :
    ∑ h ∈ s, (l.map (f h)).sum = (l.map fun x => ∑ h ∈ s, f h x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

namespace List

/-! ### Consecutive blocks -/

/-- The first number of block `b` when block `b'` has `w b'` numbers: `Σ_{b' < b} w b'`. -/
@[expose] def blockStart (w : ℕ → ℕ) (b : ℕ) : ℕ := ((List.range b).map w).sum

/-- The numbers of block `b`: `blockStart w b, …, blockStart w b + w b - 1`. -/
@[expose] def blockRange (w : ℕ → ℕ) (b : ℕ) : List ℕ := List.range' (blockStart w b) (w b)

/-- Block `b + 1` starts immediately after block `b`, at `blockStart w b + w b`. -/
theorem blockStart_succ (w : ℕ → ℕ) (b : ℕ) : blockStart w (b + 1) = blockStart w b + w b := by
  simp [blockStart, List.range_succ]

/-- **Consecutive blocks**: the numbers of the blocks below `B`, in order, are the numbers below
`blockStart w B`. -/
theorem flatMap_blockRange (w : ℕ → ℕ) (B : ℕ) :
    (List.range B).flatMap (blockRange w) = List.range (blockStart w B) := by
  induction B with
  | zero => simp [blockStart]
  | succ B ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, blockRange,
      List.range_eq_range', List.range_eq_range', blockStart_succ]
    simpa using List.range'_append_1 (s := 0) (m := blockStart w B) (n := w B)

/-- The pairs `g J + h` for `g < G` and `h < J`, in order, are the numbers below `G J`. -/
theorem flatMap_range_mul (G J : ℕ) :
    (List.range G).flatMap (fun g => (List.range J).map (g * J + ·)) = List.range (G * J) := by
  induction G with
  | zero => simp
  | succ G ih =>
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton,
      ← List.range'_eq_map_range, List.range_eq_range', List.range_eq_range', Nat.succ_mul]
    simpa using List.range'_append_1 (s := 0) (m := G * J) (n := J)

/-- Slicing a list of length `r * m` into `r` consecutive length-`m` blocks matches `L` iff the
list equals `(List.ofFn L).flatten`. -/
theorem sliceBlocks_iff_eq_flatten {α : Type*} {r m : ℕ} (L : Fin r → List α)
    (hL : ∀ g : Fin r, (L g).length = m) {word : List α} (hw : word.length = r * m) :
    (∀ g : Fin r, (word.drop (g.val * m)).take m = L g) ↔ word = (List.ofFn L).flatten := by
  induction r generalizing word with
  | zero =>
    simp only [Nat.zero_mul, List.length_eq_zero_iff] at hw
    subst hw
    exact ⟨fun _ => rfl, fun _ g => Fin.elim0 g⟩
  | succ r ih =>
    have htake_len : (word.take m).length = m :=
      List.length_take_of_le (by rw [hw, Nat.succ_mul]; omega)
    have hih := ih (fun g => L g.succ) (fun g => hL g.succ)
      (show (word.drop m).length = r * m by rw [List.length_drop, hw, Nat.succ_mul]; omega)
    rw [List.ofFn_succ, List.flatten_cons]
    refine ⟨fun h => ?_, fun h g => ?_⟩
    · have h0 : word.take m = L 0 := by simpa using h 0
      have hdrop : word.drop m = (List.ofFn fun g => L g.succ).flatten :=
        hih.mp fun g => by
          simpa only [Fin.val_succ, Nat.succ_mul, add_comm _ m, List.drop_drop] using h g.succ
      rw [← List.take_append_drop m word, h0, hdrop]
    · obtain ⟨h0, hrest⟩ := List.append_inj (by rwa [List.take_append_drop])
        (htake_len.trans (hL 0).symm)
      refine Fin.cases (by simpa using h0) (fun g' => ?_) g
      simpa only [Fin.val_succ, Nat.succ_mul, add_comm _ m, ← List.drop_drop] using
        hih.mpr hrest g'

/-! ### Residue classes -/

/-- **The residue class of `g` modulo `J` below `m`**: the numbers `i` below `m` with
`i % J = g`, in increasing order. It is empty when `0 < J ≤ g`. -/
@[expose] def residueClass (J m g : ℕ) : List ℕ := (List.range m).filter (· % J = g)

/-- A position in one of the residue groups, interpreted in the original list. -/
@[expose] def residueIndex {J m : ℕ} (p : (g : Fin J) × Fin (residueClass J m g).length) :
    Fin m :=
  let i := (List.residueClass J m p.1).get p.2
  ⟨i, List.mem_range.mp (List.mem_filter.mp (List.get_mem _ p.2)).1⟩

/-- Every index coming from residue group `p.1` has residue `p.1` modulo `J`. -/
theorem residueIndex_mod {J m : ℕ} (p : (g : Fin J) × Fin (List.residueClass J m g).length) :
    (residueIndex p).val % J = p.1.val := by
  exact of_decide_eq_true (List.mem_filter.mp (List.get_mem (List.residueClass J m p.1) p.2)).2

/-- The partition into residue classes is a bijection between local positions and the original
indices, for any positive number of groups. -/
theorem bijective_residueIndex {J : ℕ} (hJ : 0 < J) (m : ℕ) :
    Function.Bijective (residueIndex (J := J) (m := m)) := by
  constructor
  · rintro ⟨g, t⟩ ⟨h, u⟩ he
    have he' := congrArg (fun i : Fin m => i.val % J) he
    have hgh : g = h := Fin.ext ((residueIndex_mod ⟨g, t⟩).symm.trans
      (he'.trans (residueIndex_mod ⟨h, u⟩)))
    subst h
    congr 1
    exact (List.nodup_iff_injective_get.mp (List.nodup_range.filter _)) (congrArg Fin.val he)
  · intro i
    let g : Fin J := ⟨i.val % J, Nat.mod_lt _ hJ⟩
    have hi : i.val ∈ List.residueClass J m g := by simp [List.residueClass, g, i.isLt]
    obtain ⟨t, ht⟩ := List.mem_iff_get.mp hi
    exact ⟨⟨g, t⟩, Fin.ext ht⟩


/-- Summing over the residue classes modulo `J > 0` sums over the list. -/
theorem sum_filter_mod {J : ℕ} (hJ : 0 < J) (l : List ℕ) (f : ℕ → ℕ) :
    ∑ h ∈ Finset.range J, ((l.filter (· % J = h)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hc (h : ℕ) : (((x :: l).filter (· % J = h)).map f).sum =
        (if x % J = h then f x else 0) + ((l.filter (· % J = h)).map f).sum := by
      by_cases hx : x % J = h <;> simp [hx]
    rw [Finset.sum_congr rfl fun h _ => hc h]
    simp [Finset.sum_add_distrib, ih, Finset.mem_range.mpr (Nat.mod_lt x hJ)]

/-- Summing over the residue classes below `m` sums over the numbers below `m`. -/
theorem sum_residueClass {J : ℕ} (hJ : 0 < J) (m : ℕ) (f : ℕ → ℕ) :
    ∑ g ∈ Finset.range J, ((residueClass J m g).map f).sum = ((List.range m).map f).sum :=
  sum_filter_mod hJ _ f

/-- Summing the sizes of the residue classes modulo `J > 0` gives the length. -/
theorem sum_length_filter_mod {J : ℕ} (hJ : 0 < J) (l : List ℕ) :
    ∑ h ∈ Finset.range J, (l.filter (· % J = h)).length = l.length := by
  simpa using sum_filter_mod hJ l fun _ => 1

/-- **A residue class modulo `J > 0` below `m` has at most `m / J + 1` numbers.** -/
theorem length_residueClass_le {J : ℕ} (hJ : 0 < J) (m g : ℕ) :
    (residueClass J m g).length ≤ m / J + 1 := by
  rw [residueClass, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  calc #((List.range m).filter (· % J = g)).toFinset
      ≤ #(Finset.range (m / J + 1)) := by
        refine Finset.card_le_card_of_injOn (· / J) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
            decide_eq_true_eq, Finset.coe_range, Set.mem_Iio] at hx ⊢
          rw [Nat.div_lt_iff_lt_mul hJ]
          have hdm := Nat.div_add_mod m J
          have hmod := Nat.mod_lt m hJ
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
          omega
        · simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_range,
            decide_eq_true_eq] at hx hy
          rw [← Nat.div_add_mod x J, ← Nat.div_add_mod y J, hx.2, hy.2]
          exact congrArg (J * · + g) hxy
    _ = m / J + 1 := Finset.card_range _

end List
