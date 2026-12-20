/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Batteries.Data.BinaryHeap
-- `import all` only to unfold Batteries' unexposed definitions (`empty`, `max`, `maxChild`,
-- `heapifyUp`, `heapifyDown`, `insert`, `popMax`, `get`, `increaseKey`), whose bodies Batteries
-- does not expose.
import all Batteries.Data.BinaryHeap.Basic

/-! # Binary heaps the kernel can run

Batteries' binary heaps (`Batteries.BinaryHeap`) come with proofs: inserting and removing the
maximum keep the heap well formed (`Batteries.BinaryHeap.insert_wf`,
`Batteries.BinaryHeap.popMax_wf`), the maximum is at least every element
(`Batteries.BinaryHeap.max_ge_all`), and the operations permute the elements. But their sifting
functions recurse by well-founded recursion, which the kernel does not evaluate, and the CDCL
solver is meant to run in the kernel. So this file defines sifting by structural recursion on a
fuel (`heapifyUpF`, `heapifyDownF`), proves that with enough fuel it computes exactly what
Batteries' functions compute, and defines insertion and removal of the maximum with it
(`Cslib.ForMathlib.Batteries.BinaryHeap.insertF`,
`Cslib.ForMathlib.Batteries.BinaryHeap.popMaxF`), equal to Batteries' operations, so that all of
Batteries' theorems apply. The empty heap, the maximum and the larger child are redefined too
(`Cslib.ForMathlib.Batteries.BinaryHeap.emptyF`, `Cslib.ForMathlib.Batteries.BinaryHeap.maxF`,
`Cslib.ForMathlib.Batteries.BinaryHeap.maxChildF`), as Batteries does not expose their bodies to
other modules, which the kernel would need.

## Main definitions

* `Cslib.ForMathlib.Batteries.BinaryHeap.insertF`,
  `Cslib.ForMathlib.Batteries.BinaryHeap.popMaxF`: insertion and removal of the maximum by
  structural recursion.
* `Cslib.ForMathlib.Batteries.BinaryHeap.emptyF`, `Cslib.ForMathlib.Batteries.BinaryHeap.maxF`:
  the empty heap and the maximum.

## Main results

* `Cslib.ForMathlib.Batteries.BinaryHeap.insertF_eq`,
  `Cslib.ForMathlib.Batteries.BinaryHeap.popMaxF_eq`: they are Batteries' `insert` and `popMax`.
* `Cslib.ForMathlib.Batteries.BinaryHeap.mem_popMaxF`,
  `Cslib.ForMathlib.Batteries.BinaryHeap.mem_of_mem_popMaxF`: removing the maximum removes it and
  nothing else.
* `Cslib.ForMathlib.Batteries.BinaryHeap.heapifyUpF_perm`,
  `Cslib.ForMathlib.Batteries.BinaryHeap.heapifyDownF_perm`: sifting permutes the elements.
* `Cslib.ForMathlib.Batteries.BinaryHeap.topDown_heapifyUp_of_isGE`: after the order changed at
  one element, as when the key of a variable alone grew, sifting it up restores the heap.
-/

@[expose] public section

universe u

open Batteries (BinaryHeap)
open Batteries.BinaryHeap

namespace Cslib.ForMathlib.Batteries.BinaryHeap

variable {α : Type u} [Ord α]

/-- The empty heap, `empty` with an exposed body. -/
def emptyF : BinaryHeap α := ⟨#[]⟩

theorem emptyF_eq : (emptyF : BinaryHeap α) = empty := by unfold emptyF empty; rfl

/-- The maximum, `max` with an exposed body. -/
def maxF (heap : BinaryHeap α) : Option α := heap.arr[0]?

theorem maxF_eq (heap : BinaryHeap α) : maxF heap = heap.max := by unfold maxF BinaryHeap.max; rfl

/-- The larger child, `maxChild` with an exposed body. -/
def maxChildF {sz : Nat} (a : Vector α sz) (i : Fin sz) : Option (Fin sz) :=
  let left := 2 * i.val + 1
  let right := left + 1
  if hleft : left < sz then
    if hright : right < sz then
      if compare a[left] a[right] |>.isLT then some ⟨right, hright⟩ else some ⟨left, hleft⟩
    else some ⟨left, hleft⟩
  else none

theorem maxChildF_eq {sz : Nat} (a : Vector α sz) (i : Fin sz) : maxChildF a i = maxChild a i := by
  unfold maxChildF maxChild; rfl

/-- `heapifyUp` by structural recursion on `fuel`. -/
def heapifyUpF : (fuel : Nat) → {sz : Nat} → Vector α sz → Fin sz → Vector α sz
  | 0, _, a, _ => a
  | _ + 1, _, a, ⟨0, _⟩ => a
  | fuel + 1, _, a, ⟨i' + 1, hi⟩ =>
    let j := i' / 2
    if compare a[j] a[i' + 1] |>.isLT then
      heapifyUpF fuel (a.swap (i' + 1) j) ⟨j, by omega⟩
    else a

/-- With fuel above the position, `heapifyUpF` is `heapifyUp`. -/
theorem heapifyUpF_eq : ∀ (fuel : Nat) {sz : Nat} (a : Vector α sz) (i : Fin sz), i.val < fuel →
    heapifyUpF fuel a i = heapifyUp a i
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, a, ⟨0, _⟩, _ => by rw [heapifyUpF, heapifyUp.eq_def]
  | fuel + 1, _, a, ⟨i' + 1, hi⟩, h => by
    rw [heapifyUpF, heapifyUp.eq_def]
    simp only [Fin.getElem_fin]
    split
    · exact heapifyUpF_eq fuel _ _ (by simp only at h ⊢; omega)
    · rfl

/-- `heapifyDown` by structural recursion on `fuel`. -/
def heapifyDownF : (fuel : Nat) → {sz : Nat} → Vector α sz → Fin sz → Vector α sz
  | 0, _, a, _ => a
  | fuel + 1, _, a, i =>
    match maxChildF a i with
    | none => a
    | some j =>
      if compare a[i] a[j] |>.isLT then heapifyDownF fuel (a.swap i j) j else a

/-- With fuel above the distance to the end, `heapifyDownF` is `heapifyDown`. -/
theorem heapifyDownF_eq : ∀ (fuel : Nat) {sz : Nat} (a : Vector α sz) (i : Fin sz),
    sz - i.val ≤ fuel → heapifyDownF fuel a i = heapifyDown a i
  | 0, _, _, i, h => absurd h (by have := i.isLt; omega)
  | fuel + 1, _, a, i, h => by
    rw [heapifyDown]
    split
    · rename_i hn
      rw [heapifyDownF, maxChildF_eq, hn]
    · rename_i j hj
      have := maxChild_gt hj
      rw [heapifyDownF, maxChildF_eq, hj]
      dsimp only
      by_cases hlt : (compare a[i] a[j]).isLT
      · rw [ite_eq_left hlt, ite_eq_left hlt]
        exact heapifyDownF_eq fuel _ _ (by omega)
      · rw [ite_eq_right hlt, ite_eq_right hlt]

/-- **Insertion** by structural recursion. The size is read before the push, so that the array is
updated in place when the heap is not shared. -/
def insertF (heap : BinaryHeap α) (x : α) : BinaryHeap α :=
  let n := heap.size
  let v := heap.vector.push x
  ⟨heapifyUpF (n + 1) v ⟨n, Nat.lt_succ_self _⟩ |>.toArray⟩

theorem insertF_eq (heap : BinaryHeap α) (x : α) : insertF heap x = heap.insert x := by
  simp only [insertF, BinaryHeap.insert]
  rw [heapifyUpF_eq (heap.size + 1) _ _ (Nat.lt_succ_self _)]

/-- **Removing the maximum** by structural recursion. -/
def popMaxF (heap : BinaryHeap α) : BinaryHeap α :=
  if h0 : heap.size = 0 then heap else
    have hs : heap.size - 1 < heap.size := Nat.pred_lt h0
    have h0 : 0 < heap.size := Nat.zero_lt_of_ne_zero h0
    -- the size is read before the swap, so that the array is updated in place
    let n := heap.size
    let v := heap.vector.swap _ _ h0 hs |>.pop
    if h : 0 < n - 1 then
      ⟨heapifyDownF n v ⟨0, h⟩ |>.toArray⟩
    else
      ⟨v.toArray⟩

theorem popMaxF_eq (heap : BinaryHeap α) : popMaxF heap = heap.popMax := by
  unfold popMaxF popMax
  dsimp only
  split
  · rfl
  · split
    · rw [heapifyDownF_eq heap.size _ _ (by simp only [size] at *; omega)]
    · rfl

/-- The maximum is the first element. -/
theorem eq_getElem_zero_of_max {heap : BinaryHeap α} {x : α} (h : maxF heap = some x) :
    ∃ hpos : 0 < heap.size, x = heap.arr[0] := by
  obtain ⟨hpos, hx⟩ := Array.getElem?_eq_some_iff.1 h
  exact ⟨hpos, hx.symm⟩

theorem mem_of_max {heap : BinaryHeap α} {x : α} (h : maxF heap = some x) : x ∈ heap := by
  obtain ⟨hpos, rfl⟩ := eq_getElem_zero_of_max h
  exact Array.getElem_mem _

/-- Removing the maximum `x` leaves every other element. -/
theorem mem_popMaxF {heap : BinaryHeap α} {x y : α} (hx : maxF heap = some x) (hy : y ∈ heap) :
    y = x ∨ y ∈ popMaxF heap := by
  obtain ⟨hpos, rfl⟩ := eq_getElem_zero_of_max hx
  have : y ∈ heap.arr[0] :: heap.popMax.arr.toList :=
    (popMax_perm hpos).mem_iff.2 (Array.mem_toList_iff.2 hy)
  rw [popMaxF_eq]
  exact (List.mem_cons.1 this).imp_right Array.mem_toList_iff.1

/-- Removing the maximum adds no element. -/
theorem mem_of_mem_popMaxF {heap : BinaryHeap α} {y : α} (hy : y ∈ popMaxF heap) : y ∈ heap := by
  rw [popMaxF_eq] at hy
  exact mem_of_mem_popMax hy

/-- Sifting up permutes the elements. -/
theorem heapifyUpF_perm : ∀ (fuel : Nat) {sz : Nat} (a : Vector α sz) (i : Fin sz),
    (heapifyUpF fuel a i).Perm a
  | 0, _, _, _ => .refl _
  | _ + 1, _, _, ⟨0, _⟩ => .refl _
  | fuel + 1, _, a, ⟨i' + 1, hi⟩ => by
    rw [heapifyUpF]
    dsimp only
    split
    · exact (heapifyUpF_perm fuel _ _).trans (Vector.swap_perm ..)
    · exact .refl _

/-- Sifting down permutes the elements. -/
theorem heapifyDownF_perm : ∀ (fuel : Nat) {sz : Nat} (a : Vector α sz) (i : Fin sz),
    (heapifyDownF fuel a i).Perm a
  | 0, _, _, _ => .refl _
  | fuel + 1, _, a, i => by
    rw [heapifyDownF]
    split
    · exact .refl _
    · split
      · exact (heapifyDownF_perm fuel _ _).trans (Vector.swap_perm ..)
      · exact .refl _

/-- A well-formed vector makes a well-formed heap. -/
theorem wf_of_topDown {sz : Nat} {v : Vector α sz} (h : WF.TopDown v) : WF ⟨v.toArray⟩ := by
  rcases v with ⟨arr, rfl⟩
  exact h

private theorem topDown_of_wf {sz : Nat} {v : Vector α sz} (h : WF ⟨v.toArray⟩) : WF.TopDown v := by
  rcases v with ⟨arr, rfl⟩
  exact h

end Cslib.ForMathlib.Batteries.BinaryHeap

/-! ### Heaps whose order changes -/

namespace Cslib.ForMathlib.Batteries.BinaryHeap

variable {α : Type u}

/-- **A heap stays a heap in another order**: if every comparison `a[k] ≥ a[j]` in the order `o₁`
holds in the order `o₂`, a heap for `o₁` is one for `o₂`. -/
theorem topDown_of_isGE {o₁ o₂ : Ord α} {sz : Nat} {a : Vector α sz}
    (h : ∀ k j : Fin sz, (@compare α o₁ a[k] a[j]).isGE → (@compare α o₂ a[k] a[j]).isGE)
    (hwf : @WF.TopDown α sz o₁ a) : @WF.TopDown α sz o₂ a := fun i =>
  ⟨fun hl => h i ⟨_, hl⟩ ((hwf i).1 hl), fun hr => h i ⟨_, hr⟩ ((hwf i).2 hr)⟩

private theorem topDown_child_isGE [Ord α] {sz : Nat} {a : Vector α sz} (hwf : WF.TopDown a)
    {k c : Fin sz} (hc : c.val = 2 * k.val + 1 ∨ c.val = 2 * k.val + 1 + 1) :
    (compare a[k] a[c]).isGE := by
  rcases hc with hc | hc
  · simpa only [Fin.getElem_fin, hc] using (hwf k).1 (by omega)
  · simpa only [Fin.getElem_fin, hc] using (hwf k).2 (by omega)

/-- Replacing a non-root entry `a[i' + 1]` by its parent yields a heap for `o₂` when every
comparison in `o₁` with right-hand index `≠ i' + 1` still holds in `o₂`. -/
private theorem topDown_set_parent_of_isGE {o₁ o₂ : Ord α} [h₁ : @Std.TransOrd α o₁]
    [h₂ : @Std.TransOrd α o₂] {sz : Nat} {a : Vector α sz} {i' : Nat} (hi : i' + 1 < sz)
    (h : ∀ k j : Fin sz, j ≠ ⟨i' + 1, hi⟩ →
      (@compare α o₁ a[k] a[j]).isGE → (@compare α o₂ a[k] a[j]).isGE)
    (hwf : @WF.TopDown α sz o₁ a) :
    @WF.TopDown α sz o₂ (a.set (i' + 1) a[i' / 2]) := by
  let _ := o₂
  have hpi : (@compare α o₁ a[i' / 2] a[i' + 1]).isGE :=
    @topDown_child_isGE α o₁ sz a hwf ⟨i' / 2, by omega⟩ ⟨i' + 1, hi⟩ (by
      change i' + 1 = 2 * (i' / 2) + 1 ∨ i' + 1 = 2 * (i' / 2) + 1 + 1
      omega)
  have hb_edge (k c : Fin sz) (hc : c.val = 2 * k.val + 1 ∨ c.val = 2 * k.val + 1 + 1) :
      (compare (a.set (i' + 1) a[i' / 2])[k] (a.set (i' + 1) a[i' / 2])[c]).isGE := by
    have hkc := @topDown_child_isGE α o₁ sz a hwf k c hc
    simp only [Fin.getElem_fin, Vector.getElem_set]
    split
    · split
      · omega
      · rename_i hki hci
        have hic : (@compare α o₁ a[i' + 1] a[c]).isGE := by
          simpa only [Fin.getElem_fin, ← hki] using hkc
        exact h ⟨i' / 2, by omega⟩ c (Fin.ne_of_val_ne (Ne.symm hci))
          (@Std.TransOrd.isGE_trans α o₁ h₁ _ _ _ hpi hic)
    · split
      · have hkp : k.val = i' / 2 := by omega
        simp only [hkp, Std.ReflOrd.compare_self, Ordering.isGE]
      · rename_i _ hci
        exact h k c (Fin.ne_of_val_ne (Ne.symm hci)) hkc
  exact fun k => ⟨fun hl => hb_edge k ⟨_, hl⟩ (.inl rfl), fun hr => hb_edge k ⟨_, hr⟩ (.inr rfl)⟩

private theorem topDown_heapifyUp_of_wf_eq [Ord α] {m n : Nat} {v : Vector α m} {a : Vector α n}
    {i : Fin m} {j : Fin n} (harr : v.toArray = a.toArray) (hij : i.val = j.val)
    (h : WF ⟨(heapifyUp v i).toArray⟩) : WF.TopDown (heapifyUp a j) := by
  rcases v with ⟨va, rfl⟩
  rcases a with ⟨aa, rfl⟩
  dsimp only at harr
  subst harr
  obtain rfl : i = j := Fin.ext hij
  exact topDown_of_wf h

/-- **Sifting up after the order changed at one element**: if `a` is a heap for the order `o₁`,
and every comparison `a[k] ≥ a[j]` in `o₁` with `j ≠ i` holds in the order `o₂` (as when the key
of `a[i]` alone grew), sifting `a[i]` up in `o₂` gives a heap for `o₂`. -/
theorem topDown_heapifyUp_of_isGE {o₁ o₂ : Ord α} [h₁ : @Std.TransOrd α o₁]
    [h₂ : @Std.TransOrd α o₂] {sz : Nat} {a : Vector α sz} {i : Fin sz}
    (h : ∀ k j : Fin sz, j ≠ i →
      (@compare α o₁ a[k] a[j]).isGE → (@compare α o₂ a[k] a[j]).isGE)
    (hwf : @WF.TopDown α sz o₁ a) : @WF.TopDown α sz o₂ (@heapifyUp α sz o₂ a i) := by
  let _ := o₂
  rcases i with ⟨_ | i', hi⟩
  · rw [heapifyUp.eq_def]
    exact fun k =>
      ⟨fun hl => h k ⟨_, hl⟩ (Fin.ne_of_val_ne (Nat.succ_ne_zero _)) ((hwf k).1 hl),
       fun hr => h k ⟨_, hr⟩ (Fin.ne_of_val_ne (Nat.succ_ne_zero _)) ((hwf k).2 hr)⟩
  · by_cases hlt : (compare a[i' / 2] a[i' + 1]).isLT
    · let b : Vector α sz := a.set (i' + 1) a[i' / 2]
      let ib : Fin (⟨b.toArray⟩ : BinaryHeap α).size :=
        ⟨i' + 1, by simp only [size, Vector.size_toArray, hi]⟩
      have hge : (compare a[i' + 1] ((⟨b.toArray⟩ : BinaryHeap α).get ib)).isGE := by
        have hget : (⟨b.toArray⟩ : BinaryHeap α).get ib = a[i' / 2] :=
          (Vector.getElem_toArray _).trans (Vector.getElem_set_self hi)
        rw [hget]
        exact Std.OrientedOrd.isGE_of_isLT hlt
      have hba : ((⟨b.toArray⟩ : BinaryHeap α).vector.set ib a[i' + 1]).toArray = a.toArray := by
        change b.toArray.set (i' + 1) a[i' + 1] (b.size_toArray.symm ▸ hi) = a.toArray
        simp only [b, Vector.toArray_set, Array.set_set]
        rw [← Vector.getElem_toArray (a.size_toArray.symm ▸ hi)]
        exact Array.set_getElem_self _
      exact topDown_heapifyUp_of_wf_eq hba rfl
        (increaseKey_wf (wf_of_topDown (topDown_set_parent_of_isGE hi h hwf)) hge)
    · rw [heapifyUp.eq_def]
      simp only [Fin.getElem_fin]
      rw [ite_eq_right hlt]
      have hge : (compare a[i' / 2] a[i' + 1]).isGE :=
        Ordering.isGE_iff_ne_lt.mpr (mt Ordering.isLT_iff_eq_lt.mpr hlt)
      have hedge (k c : Fin sz) (hc : c.val = 2 * k.val + 1 ∨ c.val = 2 * k.val + 1 + 1) :
          (compare a[k] a[c]).isGE := by
        by_cases hci : c.val = i' + 1
        · have hkp : k.val = i' / 2 := by omega
          simpa only [Fin.getElem_fin, hci, hkp] using hge
        · exact h k c (Fin.ne_of_val_ne hci) (@topDown_child_isGE α o₁ sz a hwf k c hc)
      exact fun k => ⟨fun hl => hedge k ⟨_, hl⟩ (.inl rfl), fun hr => hedge k ⟨_, hr⟩ (.inr rfl)⟩

end Cslib.ForMathlib.Batteries.BinaryHeap
