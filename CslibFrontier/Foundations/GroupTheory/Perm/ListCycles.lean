/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate (Mathlib GroupTheory/Perm/List)

public import CslibFrontier.Init
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Data.Fin.Basic
import CslibFrontier.Foundations.Data.List.ColorPath
import CslibFrontier.Foundations.GroupTheory.Perm.Doubled
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.GroupTheory.Perm.Basic

/-!
# Successors in a partition into listed directed cycles

The executed successor scans the supplied words and wraps within the first containing word.
When their flattening is duplicate-free, this is exactly the product of Mathlib's
`List.formPerm` permutations. Empty words contribute no points, singleton words retain their
fixed points, and points outside the words are fixed. No bound on the ambient type is needed.

This module also provides complete cycle membership in a disjoint sum
(`Cslib.ForMathlib.Equiv.Perm.sameCycle_sumCongr_iff`), corner color chains along listed cycles,
and directed word equations for joining, splitting, skipping, and relabeling cycles.
-/

public section

namespace Cslib.ForMathlib.List

open _root_.List

variable {α : Type*} [DecidableEq α]

/-- Follow the first listed cycle containing a point; fix points absent from every word.
The scan is bounded by the actual lists, independently of the representation of a point. -/
@[expose] def nextInCycles (cycles : List (List α)) (a : α) : α :=
  let word := (cycles.find? (fun word => decide (a ∈ word))).getD []
  let next := word.idxOf a + 1
  word[if next < word.length then next else 0]?.getD a

/-- The directed permutation represented by a list of cycle words. Overlapping words
are composed in list order; the successor scan agrees when the flattening is Nodup. -/
@[expose] def cyclePermutation (cycles : List (List α)) : Equiv.Perm α :=
  (cycles.map List.formPerm).prod

@[simp] theorem nextInCycles_nil (a : α) : nextInCycles [] a = a := by
  simp [nextInCycles]

/-- A head word not containing the point is skipped by the literal scan. -/
theorem nextInCycles_cons_of_not_mem (word : List α) (cycles : List (List α)) (a : α)
    (ha : a ∉ word) : nextInCycles (word :: cycles) a = nextInCycles cycles a := by
  simp [nextInCycles, ha]

private theorem nextInCycles_cons_of_mem (word : List α) (cycles : List (List α)) (a : α)
    (hw : word.Nodup) (ha : a ∈ word) :
    nextInCycles (word :: cycles) a = word.formPerm a := by
  have hi : word.idxOf a < word.length := List.idxOf_lt_length_of_mem ha
  have hmod : (word.idxOf a + 1) % word.length =
      if word.idxOf a + 1 < word.length then word.idxOf a + 1 else 0 := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show word.idxOf a + 1 = word.length by omega, Nat.mod_self]
  rw [← List.getElem_idxOf hi, List.formPerm_apply_getElem word hw _ hi]
  simp only [List.getElem_idxOf hi, nextInCycles, ha, decide_true, List.find?_cons_of_pos,
    Option.getD_some, hmod]
  rw [List.getD_getElem?, dite_eq_left (by split_ifs <;> omega)]

/-- Points absent from every word are fixed by the product permutation. -/
theorem cyclePermutation_apply_of_not_mem (cycles : List (List α)) (a : α)
    (ha : a ∉ cycles.flatten) : cyclePermutation cycles a = a := by
  induction cycles with
  | nil => rfl
  | cons word cycles ih =>
    obtain ⟨hn1, hn2⟩ := not_or.mp (mt List.mem_append.mpr ha)
    exact (congrArg word.formPerm (ih hn2)).trans (List.formPerm_apply_of_notMem hn1)

/-- The product preserves membership in the union of its words, even if they overlap. -/
theorem cyclePermutation_mem_flatten_iff (cycles : List (List α)) (a : α) :
    cyclePermutation cycles a ∈ cycles.flatten ↔ a ∈ cycles.flatten :=
  ⟨fun hm => by_contra fun ha => ha (cyclePermutation_apply_of_not_mem cycles a ha ▸ hm),
    fun ha => by_contra fun hm => hm <| by
      rwa [(cyclePermutation cycles).injective (cyclePermutation_apply_of_not_mem cycles _ hm)]⟩

/-- A partition into directed words executes precisely the product of its cycle permutations.
In particular the total lookup routine is a permutation on every covered finite carrier. -/
theorem nextInCycles_eq_cyclePermutation (cycles : List (List α))
    (hc : cycles.flatten.Nodup) (a : α) :
    nextInCycles cycles a = cyclePermutation cycles a := by
  induction cycles with
  | nil => rfl
  | cons word cycles ih =>
    have hnd := List.nodup_append'.mp (show (word ++ cycles.flatten).Nodup from hc)
    by_cases ha : a ∈ word
    · rw [nextInCycles_cons_of_mem word cycles a hnd.1 ha]
      exact congrArg word.formPerm
        (cyclePermutation_apply_of_not_mem cycles a (List.disjoint_left.mp hnd.2.2 ha)).symm
    · rw [nextInCycles_cons_of_not_mem word cycles a ha, ih hnd.2.1]
      exact (List.formPerm_apply_of_notMem fun hm => ha <|
        cyclePermutation_apply_of_not_mem cycles a
          (mt (cyclePermutation_mem_flatten_iff cycles a).mpr
            (List.disjoint_left.mp hnd.2.2 hm)) ▸ hm).symm

/-- The product follows each constituent word's own directed successor. -/
theorem cyclePermutation_apply_of_mem (cycles : List (List α))
    (hc : cycles.flatten.Nodup) (word : List α) (hw : word ∈ cycles) (a : α)
    (ha : a ∈ word) : cyclePermutation cycles a = word.formPerm a := by
  induction cycles with
  | nil => simp at hw
  | cons head cycles ih =>
    have hnd := List.nodup_append'.mp (show (head ++ cycles.flatten).Nodup from hc)
    rcases List.mem_cons.mp hw with rfl | hw
    · exact congrArg word.formPerm
        (cyclePermutation_apply_of_not_mem cycles a (List.disjoint_left.mp hnd.2.2 ha))
    · exact (congrArg head.formPerm (ih hnd.2.1 hw)).trans <|
        List.formPerm_apply_of_notMem fun hm => List.disjoint_left.mp hnd.2.2 hm
          (List.mem_flatten.mpr ⟨word, hw, List.formPerm_apply_mem_of_mem ha⟩)

/-- Each nonempty listed word is a complete orbit of the product. Singleton words give
fixed-point orbits; empty words make the assertion vacuous. -/
theorem isCycleOn_cyclePermutation (cycles : List (List α))
    (hc : cycles.flatten.Nodup) (word : List α) (hw : word ∈ cycles) :
    (cyclePermutation cycles).IsCycleOn {a | a ∈ word} := by
  have hword : word.Nodup := (List.nodup_flatten.mp hc).1 word hw
  have hmaps : Set.MapsTo (cyclePermutation cycles) {a | a ∈ word} {a | a ∈ word} := fun a ha => by
    change cyclePermutation cycles a ∈ word
    rw [cyclePermutation_apply_of_mem cycles hc word hw a ha]
    exact List.formPerm_apply_mem_of_mem ha
  refine ⟨(word.finite_toSet.injOn_iff_bijOn_of_mapsTo hmaps).mp
    (cyclePermutation cycles).injective.injOn, fun a ha b hb => ?_⟩
  obtain ⟨n, hn⟩ := hword.isCycleOn_formPerm.exists_pow_eq' word.finite_toSet ha hb
  have hp (k : ℕ) : (cyclePermutation cycles ^ k) a = (word.formPerm ^ k) a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih,
        cyclePermutation_apply_of_mem cycles hc word hw _
          (hword.isCycleOn_formPerm.1.mapsTo.perm_pow k ha),
        ← Equiv.Perm.mul_apply, ← pow_succ']
  exact ⟨(n : ℤ), by rw [zpow_natCast, hp, hn]⟩

/-- A point in a stored word has exactly that word as its complete orbit, with no
ambient finiteness assumption and without discarding singleton cycles. -/
theorem sameCycle_cyclePermutation_iff_of_mem (cycles : List (List α))
    (hc : cycles.flatten.Nodup) (word : List α) (hw : word ∈ cycles) (a b : α)
    (ha : a ∈ word) : (cyclePermutation cycles).SameCycle a b ↔ b ∈ word := by
  have hcycle := isCycleOn_cyclePermutation cycles hc word hw
  exact ⟨fun ⟨k, h⟩ => h ▸ (hcycle.1.perm_zpow k).mapsTo ha, fun hb => hcycle.2 ha hb⟩

/-- Restrict the listed cycle product to a completely covered finite interval. This is a
proof-side permutation of actual positions; the executed successor remains `nextInCycles`. -/
@[expose] def finiteCyclePermutation (cycles : List (List ℕ)) {n : ℕ}
    (hcover : ∀ i, i ∈ cycles.flatten ↔ i < n) : Equiv.Perm (Fin n) :=
  (Fin.equivSubtype (n := n)).symm.permCongr
    ((cyclePermutation cycles).subtypePerm (p := fun i : ℕ => i < n) fun i =>
      (hcover _).symm.trans ((cyclePermutation_mem_flatten_iff cycles i).trans (hcover i)))

/-- Restriction retains the literal natural-number successor. -/
theorem val_finiteCyclePermutation (cycles : List (List ℕ)) {n : ℕ}
    (hcover : ∀ i, i ∈ cycles.flatten ↔ i < n) (i : Fin n) :
    (finiteCyclePermutation cycles hcover i).val = cyclePermutation cycles i.val := rfl

/-- For a partition, the finite successor is the exact bounded lookup routine. -/
theorem val_finiteCyclePermutation_eq_nextInCycles (cycles : List (List ℕ)) {n : ℕ}
    (hcover : ∀ i, i ∈ cycles.flatten ↔ i < n) (hn : cycles.flatten.Nodup) (i : Fin n) :
    (finiteCyclePermutation cycles hcover i).val = nextInCycles cycles i.val :=
  (nextInCycles_eq_cyclePermutation cycles hn i.val).symm

/-- Restriction to the covered interval retains every complete orbit, including fixed points. -/
theorem sameCycle_finiteCyclePermutation_iff (cycles : List (List ℕ)) {n : ℕ}
    (hcover : ∀ i, i ∈ cycles.flatten ↔ i < n) (i j : Fin n) :
    (finiteCyclePermutation cycles hcover).SameCycle i j ↔
      (cyclePermutation cycles).SameCycle i.val j.val := by
  let f := (cyclePermutation cycles).subtypePerm (p := fun i : ℕ => i < n) fun i =>
    (hcover _).symm.trans ((cyclePermutation_mem_flatten_iff cycles i).trans (hcover i))
  have he := Equiv.Perm.sameCycle_equiv_iff (Fin.equivSubtype (n := n)).symm f
    ((Fin.equivSubtype (n := n)).symm.permCongr f) (fun z => by simp)
    (Fin.equivSubtype i) (Fin.equivSubtype j)
  unfold finiteCyclePermutation
  simpa only [Equiv.symm_apply_apply, f, Equiv.Perm.sameCycle_subtypePerm,
    Fin.equivSubtype_apply, Fin.equivSubtype_symm_apply, Fin.eta] using he

end Cslib.ForMathlib.List

namespace Cslib.ForMathlib.Equiv.Perm

open _root_.Equiv _root_.Equiv.Perm

variable {α β : Type*} [Finite α] [Finite β]

/-- The full orbit relation of a disjoint-sum permutation is the original relation in each
summand, with no orbit joining the two sides. -/
theorem sameCycle_sumCongr_iff (f : Perm α) (g : Perm β) (x y : α ⊕ β) :
    SameCycle (Equiv.sumCongr f g) x y ↔ match x, y with
      | Sum.inl a, Sum.inl b => f.SameCycle a b
      | Sum.inr a, Sum.inr b => g.SameCycle a b
      | _, _ => False := by
  refine Iff.trans ⟨fun h => congrArg (sumOrbitEquiv f g) (Quotient.sound h),
    fun h => Quotient.exact ((sumOrbitEquiv f g).injective h)⟩ ?_
  cases x <;> cases y <;>
    simp only [sumOrbitEquiv, Equiv.coe_fn_mk, Quotient.lift_mk, Sum.map_inl, Sum.map_inr]
  exacts [Sum.inl_injective.eq_iff.trans ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩,
    by simp, by simp,
    Sum.inr_injective.eq_iff.trans ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩]

end Cslib.ForMathlib.Equiv.Perm

namespace Cslib.ForMathlib.List

open _root_.List

section ColorPath

variable {α β : Type*}

/-- The forward equations of a listed cycle give every consecutive corner equation. -/
theorem isChain_colorPairs_of_formPerm [DecidableEq α] (word : List α) (hn : word.Nodup)
    (P Q : α → β) (h : ∀ a ∈ word, P (word.formPerm a) = Q a) :
    IsChain (fun p q : β × β => p.2 = q.1) (word.map fun a => (P a, Q a)) := by
  rw [isChain_map, isChain_iff_getElem]
  intro i hi
  exact (h word[i] (getElem_mem (by omega))).symm.trans
    (congrArg P (formPerm_apply_lt_getElem word hn i hi))

/-- Cutting a listed cycle after its marked entry gives a path from that entry's exit
color back to its entry color. An empty tail forces the two colors to be equal. -/
theorem isChain_colorPairs_cut_formPerm [DecidableEq α] (a : α) (tail : List α)
    (hn : (a :: tail).Nodup) (P Q : α → β)
    (h : ∀ b ∈ a :: tail, P ((a :: tail).formPerm b) = Q b) :
    IsChain (fun p q : β × β => p.2 = q.1)
      ((Q a, Q a) :: tail.map (fun b => (P b, Q b)) ++ [(P a, P a)]) := by
  have hc := isChain_colorPairs_of_formPerm (a :: tail) hn P Q h
  have hl : Q ((a :: tail).getLast (cons_ne_nil _ _)) = P a := by
    simpa only [formPerm_apply_getLast] using (h _ (getLast_mem (cons_ne_nil a tail))).symm
  simpa only [map_cons, cons_append, isChain_cons] using
    hc.append (List.IsChain.singleton (P a, P a)) fun x hx y hy => by
      simp only [getLast?_map, getLast?_eq_some_getLast (cons_ne_nil a tail), Option.map_some,
        Option.mem_some_iff] at hx
      simp only [head?_cons, Option.mem_some_iff] at hy
      subst hx
      subst hy
      exact hl

/-- A complete directed cycle is a closed entry/exit color path, anchored at its actual
first entry. No nonempty condition on subsequently substituted blocks is needed. -/
theorem isChain_colorPairs_cycle_formPerm [DecidableEq α] (a : α) (tail : List α)
    (hn : (a :: tail).Nodup) (P Q : α → β)
    (h : ∀ b ∈ a :: tail, P ((a :: tail).formPerm b) = Q b) :
    IsChain (fun p q : β × β => p.2 = q.1)
      ((P a, P a) :: (a :: tail).map (fun b => (P b, Q b)) ++ [(P a, P a)]) := by
  have hc := isChain_colorPairs_cut_formPerm a tail hn P Q h
  have hp : IsChain (fun p q : β × β => p.2 = q.1)
      ((P a, P a) :: [(P a, Q a)] ++ [(Q a, Q a)]) := by
    simp only [cons_append, nil_append, isChain_cons_cons, isChain_singleton, and_self]
  simpa only [map_cons, cons_append, nil_append] using isChain_colorPairs_append hp hc

/-- A closed path of entry/exit colors supplies the exact forward cycle equations of the
original duplicate-free word. Empty words are allowed and have no equations to check. -/
theorem formPerm_colorPairs_of_isChain [DecidableEq α] (word : List α) (hn : word.Nodup)
    (P Q : α → β) (c : β)
    (h : IsChain (fun p q : β × β => p.2 = q.1)
      ((c, c) :: word.map (fun a => (P a, Q a)) ++ [(c, c)])) :
    ∀ a ∈ word, P (word.formPerm a) = Q a := by
  simp only [cons_append] at h
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_iff_getElem.mp ha
  have hfirst := (isChain_iff_getElem.mp h) 0 (by
    simp only [length_append, length_cons, length_map, length_nil]; omega)
  simp only [getElem_cons_zero, getElem_cons_succ] at hfirst
  rw [getElem_append_left (by simpa only [length_map] using Nat.zero_lt_of_lt hi),
    getElem_map] at hfirst
  have hs := (isChain_iff_getElem.mp h) (i + 1) (by
    simp only [length_append, length_cons, length_map, length_nil]; omega)
  simp only [getElem_cons_succ] at hs
  rw [getElem_append_left (by simpa only [length_map] using hi), getElem_map] at hs
  rw [formPerm_apply_getElem word hn i hi]
  by_cases hj : i + 1 < word.length
  · rw [getElem_append_left (by simpa only [length_map] using hj), getElem_map] at hs
    simpa only [Nat.mod_eq_of_lt hj] using hs.symm
  · have hlast : i + 1 = word.length := by omega
    rw [getElem_append_right (by simp only [length_map, hlast, le_rfl])] at hs
    simp only [hlast, length_map, Nat.sub_self, getElem_cons_zero] at hs
    simpa only [hlast, Nat.mod_self] using hfirst.symm.trans hs.symm

end ColorPath

section ListSplice

open _root_.Equiv

variable {α : Type*} [DecidableEq α]

private theorem formPerm_append_comm {u v : List α} (h : (u ++ v).Nodup) :
    (u ++ v).formPerm = (v ++ u).formPerm :=
  List.formPerm_eq_of_isRotated h List.isRotated_append

/-- Joining the outgoing successors of the last points concatenates the directed words.
Only the last left point must be absent from the right word; no ambient finiteness is needed. -/
theorem formPerm_append_of_last_notMem (left right : List α) (hl : left ≠ []) (hr : right ≠ [])
    (h : left.getLast hl ∉ right) :
    (left ++ right).formPerm = left.formPerm * right.formPerm *
      Equiv.swap (left.getLast hl) (right.getLast hr) := by
  rcases left with _ | ⟨a, left⟩
  · exact (hl rfl).elim
  rcases right with _ | ⟨b, right⟩
  · exact (hr rfl).elim
  induction left generalizing a with
  | nil =>
    simp only [List.cons_append, List.nil_append, List.getLast_singleton,
      List.formPerm_singleton, one_mul] at h ⊢
    rw [Equiv.mul_swap_eq_swap_mul, List.formPerm_apply_of_notMem h,
      List.formPerm_apply_getLast]
    rfl
  | cons x left ih =>
    simp only [List.getLast_cons_cons] at h ⊢
    change Equiv.swap a x * ((x :: left) ++ (b :: right)).formPerm =
      (a :: x :: left).formPerm * (b :: right).formPerm *
        Equiv.swap ((x :: left).getLast (by simp)) ((b :: right).getLast hr)
    rw [ih x (by simp) h, List.formPerm_cons_cons]
    simp only [mul_assoc]

/-- Splitting an adjacent pair off a directed word is the inverse of joining its two-point
cycle to the remaining word at the literal predecessor corner. The remaining order is unchanged. -/
theorem formPerm_split_adjacent_pair (left right : List α) (a b : α) (hl : left ≠ [])
    (hn : ((left ++ [a, b]) ++ right).Nodup) :
    ((left ++ [a, b]) ++ right).formPerm =
      (left ++ right).formPerm * Equiv.swap a b * Equiv.swap (left.getLast hl) b := by
  have hrot : ((right ++ left) ++ [a, b]).Nodup := by
    simpa only [List.append_assoc] using List.perm_append_comm.nodup_iff.mp hn
  have hsplit := List.nodup_append'.mp hrot
  have hrest : right ++ left ≠ [] := by simp [hl]
  have hword : ((left ++ [a, b]) ++ right).formPerm = ((right ++ left) ++ [a, b]).formPerm := by
    simpa only [List.append_assoc] using formPerm_append_comm hn
  rw [hword, formPerm_append_of_last_notMem _ _ hrest (by simp)
      (List.disjoint_left.mp hsplit.2.2 (List.getLast_mem _)),
    formPerm_append_comm hsplit.1, List.formPerm_pair, List.getLast_append_of_ne_nil _ hl,
    List.getLast_cons_cons, List.getLast_singleton]

/-- After deleting one letter of a cycle word without repetitions, its predecessor
continues with its old successor. -/
theorem formPerm_skip_letter (left right : List α) (b x y : α)
    (hn : (left ++ b :: right).Nodup) (hx : x ≠ b) (hy : y ≠ b) :
    (left ++ right).formPerm x = y ↔ (left ++ b :: right).formPerm x = y ∨
      (left ++ b :: right).formPerm x = b ∧ (left ++ b :: right).formPerm b = y := by
  by_cases hempty : right ++ left = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hempty
    simp [hx]
  have hn' : ((left ++ [b]) ++ right).Nodup := by
    simpa only [List.append_assoc, List.singleton_append] using hn
  have hrot : ((right ++ left) ++ [b]).Nodup := by
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁ := left ++ [b]) (l₂ := right)).nodup_iff.mp hn'
  have hparts := List.nodup_append'.mp hrot
  have hb : b ∉ right ++ left := fun hm => List.disjoint_left.mp hparts.2.2 hm (by simp)
  let p := (right ++ left).getLast hempty
  let g := (left ++ right).formPerm
  have hf : (left ++ b :: right).formPerm = g * Equiv.swap p b := by
    have he : (left ++ b :: right).formPerm = ((right ++ left) ++ [b]).formPerm := by
      simpa only [List.append_assoc, List.singleton_append] using List.formPerm_eq_of_isRotated hn'
        (List.isRotated_append (l := left ++ [b]) (l' := right))
    rw [he, formPerm_append_of_last_notMem _ _ hempty (by simp)
      (by
        intro hm
        have heq : (right ++ left).getLast hempty = b := List.mem_singleton.mp hm
        exact hb (heq ▸ List.getLast_mem hempty))]
    rw [List.formPerm_eq_of_isRotated hparts.1 (List.isRotated_append (l := right) (l' := left))]
    simp only [List.formPerm_singleton, mul_one, List.getLast_singleton, p, g]
  have hfix : g b = b :=
    List.formPerm_apply_of_notMem (by simpa only [List.mem_append, or_comm] using hb)
  rcases eq_or_ne x p with rfl | hxp
  · simp only [hf, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      hfix, Ne.symm hy, false_or, true_and]
    rfl
  · have hne : g x ≠ b := fun he => hx (g.injective (he.trans hfix.symm))
    simp only [hf, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxp hx, hne,
      false_and, or_false]
    rfl

/-- Relabeling a cycle word injectively on its letters transports its successor
at every letter of that word. -/
private theorem formPerm_map_apply_of_injOn {β : Type*} [DecidableEq β]
    (word : List α) (hn : word.Nodup) (f : α → β)
    (hf : Set.InjOn f {x | x ∈ word}) {x : α} (hx : x ∈ word) :
    (word.map f).formPerm (f x) = f (word.formPerm x) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have hi' : i < (word.map f).length := by simpa only [List.length_map] using hi
  have hmap : (word.map f).Nodup := hn.map_on (fun _ hx _ hy => hf hx hy)
  have hread : (word.map f)[i] = f word[i] := List.getElem_map f
  rw [← hread, List.formPerm_apply_getElem _ hmap _ hi', List.formPerm_apply_getElem _ hn _ hi]
  simp only [List.length_map, List.getElem_map]

/-- An injective partial relabeling defined on every letter of a repetition-free cycle word
preserves its successor at each such letter. -/
theorem formPerm_filterMap_apply_of_injOn {β : Type*} [DecidableEq β]
    (word : List α) (hn : word.Nodup) (f : α → Option β)
    (hdefined : ∀ x ∈ word, (f x).isSome = true) (hf : Set.InjOn f {x | x ∈ word})
    {x : α} (hx : x ∈ word) {y : β} (hy : f x = some y) :
    some ((word.filterMap f).formPerm y) = f (word.formPerm x) := by
  let read (a : α) := (f a).getD y
  have hread (a) (ha : a ∈ word) : f a = some (read a) := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hdefined a ha)
    simp [read, hb]
  have himage := List.filterMap_eq_map_iff_forall_eq_some.mpr hread
  have hinj : Set.InjOn read {x | x ∈ word} := fun a ha b hb he =>
    hf ha hb ((hread a ha).trans ((congrArg some he).trans (hread b hb).symm))
  have hxy : read x = y := by simp [read, hy]
  rw [himage, ← hxy, formPerm_map_apply_of_injOn word hn read hinj hx]
  exact (hread _ (word.formPerm_apply_mem_of_mem hx)).symm

/-- Join two directed cycles at their marked letters and suppress the second marker.
Swapping immediately before both markers places `left` then `right` after `a`. Swapping
immediately after both markers places `right` then `left` after `a`. The equivalences
describe the literal successor after skipping `b`, including empty blocks. -/
theorem formPerm_join_skip_marker_iff (left right : List α) (a b x y : α)
    (hn : ((a :: left) ++ (b :: right)).Nodup) (hx : x ≠ b) (hy : y ≠ b) :
    let g := (a :: left).formPerm * (b :: right).formPerm
    let before := g * Equiv.swap ((a :: left).getLast (by simp)) ((b :: right).getLast (by simp))
    let after := g * Equiv.swap a b
    ((a :: (left ++ right)).formPerm x = y ↔ before x = y ∨ before x = b ∧ before b = y) ∧
      ((a :: (right ++ left)).formPerm x = y ↔ after x = y ∨ after x = b ∧ after b = y) := by
  dsimp only
  have hparts := List.nodup_append'.mp hn
  have hswap := formPerm_append_of_last_notMem (a :: left) (b :: right) (by simp) (by simp)
    (fun hm => List.disjoint_left.mp hparts.2.2 (List.getLast_mem _) hm)
  constructor
  · rw [← hswap]
    exact formPerm_skip_letter (a :: left) right b x y hn hx hy
  · have hl : (left ++ [a]).formPerm = (a :: left).formPerm :=
      (List.formPerm_eq_of_isRotated hparts.1 (List.isRotated_append (l := [a]) (l' := left))).symm
    have hr : (right ++ [b]).formPerm = (b :: right).formPerm :=
      (List.formPerm_eq_of_isRotated hparts.2.1
        (List.isRotated_append (l := [b]) (l' := right))).symm
    have hnot : a ∉ right ++ [b] := by
      rw [List.mem_append, List.mem_singleton, or_comm, ← List.mem_cons]
      exact List.disjoint_left.mp hparts.2.2 (List.mem_cons_self ..)
    have ha : ((left ++ [a]) ++ (right ++ [b])).formPerm =
        (a :: left).formPerm * (b :: right).formPerm * Equiv.swap a b := by
      rw [formPerm_append_of_last_notMem _ _ (by simp) (by simp)
        (by simpa only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
          List.getLast_singleton] using hnot), hl, hr]
      simp only [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
    have hperm : ((a :: left) ++ (b :: right)).Perm ((a :: right) ++ b :: left) := by
      simp only [List.cons_append]
      apply List.Perm.cons
      calc
        left ++ (b :: right) ~ (b :: right) ++ left := List.perm_append_comm
        _ ~ right ++ b :: left := by
          simpa only [List.append_assoc, List.singleton_append] using
            (List.perm_append_comm (l₁ := [b]) (l₂ := right)).append_right left
    have hturn : ((left ++ [a]) ++ (right ++ [b])).formPerm =
        ((a :: right) ++ b :: left).formPerm := by
      have hnafter : (left ++ ((a :: right) ++ [b])).Nodup := by
        apply (List.perm_append_comm (l₁ := ((a :: right) ++ [b])) (l₂ := left)).nodup_iff.mp
        simpa only [List.append_assoc, List.singleton_append] using hperm.nodup_iff.mp hn
      simpa only [List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] using
        List.formPerm_eq_of_isRotated hnafter
          (List.isRotated_append (l := left) (l' := (a :: right) ++ [b]))
    rw [← ha, hturn]
    exact formPerm_skip_letter (a :: right) left b x y (hperm.nodup_iff.mp hn) hx hy

end ListSplice

end Cslib.ForMathlib.List
