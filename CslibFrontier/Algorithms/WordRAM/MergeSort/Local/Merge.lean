/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MergeSort.Local.Simulation
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# Cursor primitives and single-pair merge verification

Internal implementation module for `CslibFrontier.Algorithms.WordRAM.MergeSort.Local`. Proves
lockstep execution and framing specifications for the low-level buffer operations (`writeEntry`,
cursor walking, `takeRun`) and for merging an adjacent pair of sorted runs (`mergeStep`,
`drainRight`, and the full merge suffix loop).

## Implementation notes

A null local cursor at the end of the `3 * n`-cell array represents its one-past-end position via
`localPos`. Multi-field loop invariants and postconditions (`WalkInv`, `WalkSpec`, `WriteEntrySpec`,
`TakeRunSpec`, `LocalMergeContents`, `LocalMergeFrame`, `LocalEmission`, `LocalMergeRead`,
`LocalCompareSpec`, `LocalMergeSuffixSpec`) are modeled as `Prop`-valued `structure`s with named
fields so frame composition and cursor arithmetic remain projection-free.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal

open Cslib.WordRAM.Local

/-! ### Cursor positions and low-level buffer primitives -/

/-- Cursor position in `0..cells`, interpreting a null pointer as the one-past-end position. -/
def localPos {cells : ℕ} (a : Option (Fin cells)) : ℕ :=
  a.elim cells Fin.val

theorem localPos_some {cells : ℕ} {a : Option (Fin cells)} (h : localPos a < cells) :
    ∃ p : Fin cells, a = some p ∧ p.val = localPos a := by
  cases a with
  | none => exact (Nat.lt_irrefl _ h).elim
  | some p => exact ⟨p, rfl, rfl⟩

@[local simp]
private theorem localPos_some_val {cells : ℕ} (a : Fin cells) :
    localPos (some a) = a.val := rfl

@[local simp]
private theorem localPos_next {cells : ℕ} (a : Fin cells) :
    localPos (Direction.move .next a) = a.val + 1 := by
  rw [Direction.move]
  split_ifs with h
  · rfl
  · exact (Nat.le_antisymm a.isLt (Nat.not_lt.mp h)).symm

/-- Resulting local-address state after executing `writeEntry head item`. -/
def writeEntryState {cells : ℕ} (head item : Fin 8)
    (x : MachineState cells) : MachineState cells :=
  let a := (Op.storeData out lvalue).eval x
  let b := (Op.storeAddr out item).eval a
  let c := (Op.move .next out out).eval b
  (Op.move .next head head).eval c

/-- State transition effect of `writeEntry head item` writing cell `a` and advancing `out` and
`head`. -/
structure WriteEntrySpec {cells : ℕ} (head item : Fin 8) (a h : Fin cells)
    (x y : MachineState cells) : Prop where
  /-- Scalar registers are untouched. -/
  scalars : y.scalars = x.scalars
  /-- Cell `a` receives scalar `lvalue`. -/
  values : y.values = Function.update x.values a (x.scalars lvalue)
  /-- Cell `a` receives reference `x.addr item`. -/
  refs : y.refs = Function.update x.refs a (x.addr item)
  /-- Only `out` and `head` advance by one cell. -/
  addr : y.addr =
    Function.update (Function.update x.addr out (Direction.move .next a))
      head (Direction.move .next h)

theorem writeEntry_both {n : ℕ} (head item : Fin 8) (x : MachineState (3 * n))
    {a h : Fin (3 * n)} (ho : x.addr out = some a) (hh : x.addr head = some h)
    (hne : head ≠ out) (ha : n ≤ a.val) (h1 : x.scalars one = 1) (h2 : x.scalars two = 2)
    (hhead : if head = key then h.val < n else n ≤ h.val) :
    BothWithin n (writeEntry head item) x (writeEntryState head item x) 4 5 ∧
      WriteEntrySpec head item a h x (writeEntryState head item x) := by
  let s₁ := (Op.storeData out lvalue).eval x
  let s₂ := (Op.storeAddr out item).eval s₁
  let s₃ := (Op.move .next out out).eval s₂
  refine ⟨(both_storeData out lvalue x ho).seq
      ((both_storeAddr out item s₁ (by simp [s₁, Op.eval, ho]) ha
        (by simp [s₁, Op.eval, ho, h1])).seq
        ((both_next out s₂ (a := a) (by simp [s₂, s₁, Op.eval, ho])
            (by simp [show out ≠ key by decide, ha, s₂, s₁, Op.eval, ho, h2])).seq
          (both_next head s₃ (a := h)
            (by simp [s₃, s₂, s₁, Op.eval, ho, Function.update_of_ne hne, hh])
            (by split <;> simp_all [s₃, s₂, s₁, Op.eval])))),
    ?_, ?_, ?_, ?_⟩ <;>
    simp only [writeEntryState, Op.eval, ho, Option.elim_some, Function.update_of_ne hne, hh]

/-- Loop invariant for advancing `right` by `walk` buffer cells. -/
private structure WalkInv {n : ℕ} (x : MachineState (3 * n)) (endPos : ℕ)
    (z : MachineState (3 * n)) : Prop where
  scalars : ∀ i, i ≠ walk → z.scalars i = x.scalars i
  addr : ∀ i, i ≠ right → z.addr i = x.addr i
  values : z.values = x.values
  refs : z.refs = x.refs
  right_lo : n ≤ localPos (z.addr right)
  pos_add : localPos (z.addr right) + z.scalars walk = endPos

/-- Postcondition after advancing `right` by `x.scalars walk` cells. -/
structure WalkSpec {n : ℕ} (x y : MachineState (3 * n)) : Prop where
  /-- All scalar registers except `walk` are preserved. -/
  scalars : ∀ i, i ≠ walk → y.scalars i = x.scalars i
  /-- All pointer registers except `right` are preserved. -/
  addr : ∀ i, i ≠ right → y.addr i = x.addr i
  /-- Cell values are unchanged. -/
  values : y.values = x.values
  /-- Cell references are unchanged. -/
  refs : y.refs = x.refs
  /-- Cursor `right` has advanced by `x.scalars walk`. -/
  right_pos : localPos (y.addr right) = localPos (x.addr right) + x.scalars walk

theorem walk_both {n : ℕ} (x : MachineState (3 * n))
    (h1 : x.scalars one = 1) (h2 : x.scalars two = 2)
    (hlo : n ≤ localPos (x.addr right)) (hhi : localPos (x.addr right) + x.scalars walk ≤ 3 * n) :
    ∃ y, BothWithin n (.loopUntil (less walk one) (next right ▷ dec walk)) x y
        (4 * x.scalars walk + 1) (4 * x.scalars walk + 1) ∧
      WalkSpec x y := by
  let endPos := localPos (x.addr right) + x.scalars walk
  obtain ⟨y, hy, hPy, hzero⟩ := BothWithin.countdown walk (next right ▷ dec walk)
    (WalkInv x endPos) (fun _ hz => (hz.scalars one (by decide)).trans h1) (fun z hz hp => by
      have hpos := hz.pos_add
      have h1z : z.scalars one = 1 := (hz.scalars one (by decide)).trans h1
      dsimp only [endPos, model] at hpos hp
      obtain ⟨a, ha, haval⟩ := localPos_some (by omega : localPos (z.addr right) < 3 * n)
      let u := (Op.move .next right right).eval z
      let y := (Op.scalar (M := model) .sub walk walk one).eval u
      refine ⟨y,
        (both_next right z ha (by
          simpa [show right ≠ key by decide] using
            ⟨haval ▸ hz.right_lo, (hz.scalars two (by decide)).trans h2⟩)).seq
          (both_scalar .sub walk walk one u
            (by simp only [u, Op.eval, ha, Option.elim_some, model]; omega)),
        ⟨fun i hi => by simp [y, u, Op.eval, ha, hi, hz.scalars i hi],
         fun i hi => by simp [y, u, Op.eval, ha, hi, hz.addr i hi],
         by simp [y, u, Op.eval, ha, hz.values],
         by simp [y, u, Op.eval, ha, hz.refs],
         by have := hz.right_lo; simp [y, u, Op.eval, ha]; omega,
         by simp [y, u, Op.eval, ha, model, h1z, endPos]; omega⟩,
        by simp [y, u, Op.eval, ha, h1z]⟩)
    ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, hlo, rfl⟩
  exact ⟨y, hy.mono (by omega) (by omega),
    ⟨hPy.scalars, hPy.addr, hPy.values, hPy.refs, by simpa [hzero] using hPy.pos_add⟩⟩

/-- Postcondition of `takeRun count` claiming `min remain width` items. -/
structure TakeRunSpec {cells : ℕ} (count : Fin 11) (x y : MachineState cells) : Prop where
  /-- `count` receives `min remain width`. -/
  count_eq : y.scalars count = min (x.scalars remain : ℕ) (x.scalars width)
  /-- `remain` drops by `width` (truncated at `0`). -/
  remain_eq : y.scalars remain = (x.scalars remain : ℕ) - x.scalars width
  /-- All other scalar registers are preserved. -/
  scalars : ∀ i, i ≠ count → i ≠ remain → y.scalars i = x.scalars i
  /-- Pointer registers are unchanged. -/
  addr : y.addr = x.addr
  /-- Cell values are unchanged. -/
  values : y.values = x.values
  /-- Cell references are unchanged. -/
  refs : y.refs = x.refs

theorem takeRun_both {n : ℕ} (x : MachineState (3 * n)) {count : Fin 11}
    (hr : count ≠ remain) (hrem : x.scalars remain ≤ 5 * n + 2) :
    ∃ y, BothWithin n (takeRun count) x y 4 4 ∧ TakeRunSpec count x y := by
  let w : ℕ := min (x.scalars remain) (x.scalars width)
  have ⟨a, ha, hsc, haa, hav, har⟩ : ∃ a,
      BothWithin n (.branch (less remain width) (copyScalar count remain) (copyScalar count width))
        x a 3 3 ∧ a.scalars = Function.update x.scalars count w ∧
        a.addr = x.addr ∧ a.values = x.values ∧ a.refs = x.refs := by
    by_cases h : (x.scalars remain : ℕ) < x.scalars width
    · exact ⟨_, (BothWithin.branch_pos h (both_copyData count remain x)).mono
          (by decide) (by decide),
        by simp [Op.eval, w, min_eq_left h.le], rfl, rfl, rfl⟩
    · exact ⟨_, BothWithin.branch_neg h (both_copyData count width x),
        by simp [Op.eval, w, min_eq_right (Nat.le_of_not_gt h)], rfl, rfl, rfl⟩
  let y := (Op.scalar (M := model) .sub remain remain count).eval a
  exact ⟨y, ha.seq (both_scalar .sub remain remain count a (by
      rw [hsc, Function.update_of_ne hr.symm]
      exact (Nat.sub_le _ _).trans hrem)),
    by simp [y, Op.eval, hr, hsc, w],
    by simp only [y, Op.eval, Function.update_self, hsc, Function.update_of_ne hr.symm,
      model, w]; omega,
    fun i hi hj => by simp [y, Op.eval, hsc, hi, hj], haa, hav, har⟩

/-! ### Buffer-entry, key-memory, and merge-frame invariants -/

/-- Contiguous slice of buffer cells starting at `base` storing `indices` together with matching
key-cell references. -/
def LocalEntries {cells : ℕ} (x : MachineState cells) (base : ℕ) (indices : List ℕ) : Prop :=
  ∀ j (hj : j < indices.length), ∃ a k : Fin cells, a.val = base + j ∧
    k.val = indices[j] ∧ x.values a = k.val ∧ x.refs a = some k

/-- The first `keys.length` local cells store the original input `keys`. -/
def LocalKeyMem (keys : List ℕ) (x : MachineState (3 * keys.length)) : Prop :=
  ∀ i : Fin keys.length, x.values ⟨i.val, by omega⟩ = keys[i]

section EntryLemmas

variable {cells : ℕ}

private theorem LocalEntries.head {x : MachineState cells} {i : ℕ}
    {p : Option (Fin cells)} {xs : List ℕ} (h : LocalEntries x (localPos p) (i :: xs)) :
    ∃ a k : Fin cells, p = some a ∧ k.val = i ∧ x.values a = i ∧ x.refs a = some k := by
  obtain ⟨a, k, ha, hk, hv, hr⟩ := h 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at ha hk
  obtain ⟨b, hbp, hb⟩ := localPos_some (ha ▸ a.isLt)
  exact ⟨a, k, Fin.ext (ha.trans hb.symm) ▸ hbp, hk, hv.trans hk, hr⟩

private theorem LocalEntries.tail {x : MachineState cells} {base i : ℕ}
    {xs : List ℕ} (h : LocalEntries x base (i :: xs)) : LocalEntries x (base + 1) xs := fun j hj =>
  let ⟨a, k, ha, hk, hv, hr⟩ := h (j + 1) (by simpa using hj)
  ⟨a, k, by omega, by simpa using hk, hv, hr⟩

theorem LocalEntries.frame {x y : MachineState cells} {base : ℕ}
    {xs : List ℕ} (h : LocalEntries x base xs)
    (hmem : ∀ a : Fin cells, base ≤ a.val → a.val < base + xs.length →
      y.values a = x.values a ∧ y.refs a = x.refs a) : LocalEntries y base xs := fun j hj =>
  let ⟨a, k, ha, hk, hv, hr⟩ := h j hj
  let ⟨hval, href⟩ := hmem a (by omega) (by omega)
  ⟨a, k, ha, hk, hval.trans hv, href.trans hr⟩

private theorem LocalEntries.snoc {x : MachineState cells} {base : ℕ}
    {xs : List ℕ} (h : LocalEntries x base xs) {a k : Fin cells}
    (ha : a.val = base + xs.length) (hv : x.values a = k.val) (hr : x.refs a = some k) :
    LocalEntries x base (xs ++ [k.val]) := fun j hj => by
  by_cases hj' : j < xs.length
  · obtain ⟨b, l, hb, hl, hw, hq⟩ := h j hj'
    exact ⟨b, l, hb, by simpa only [List.getElem_append_left hj'] using hl, hw, hq⟩
  · obtain rfl : j = xs.length := by
      simp only [List.length_append, List.length_singleton] at hj; omega
    exact ⟨a, k, ha, by simp, hv, hr⟩

theorem localEntries_slice {x : MachineState cells} {base : ℕ} {xs : List ℕ}
    (h : LocalEntries x base xs) (lo len : ℕ) :
    LocalEntries x (base + lo) ((xs.drop lo).take len) := fun j hj => by
  obtain ⟨a, k, ha, hk, hv, hr⟩ :=
    h (lo + j) (by simp only [List.length_take, List.length_drop] at hj; omega)
  exact ⟨a, k, by omega, by rwa [List.getElem_take, List.getElem_drop], hv, hr⟩

private theorem LocalKeyMem.getD {keys : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalKeyMem keys x) {a : Fin (3 * keys.length)} (ha : a.val < keys.length) :
    x.values a = keys.getD a.val 0 :=
  (h ⟨a.val, ha⟩).trans (List.getD_eq_getElem keys 0 ha).symm

end EntryLemmas

/-- Scalar registers outside `{lcount, rcount, lvalue, rvalue}` are preserved across merge steps. -/
def MergeFrame {cells : ℕ} (x y : MachineState cells) : Prop :=
  ∀ i, i ≠ lcount → i ≠ rcount → i ≠ lvalue → i ≠ rvalue → y.scalars i = x.scalars i

private theorem MergeFrame.trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : MergeFrame x y) (hyz : MergeFrame y z) : MergeFrame x z :=
  fun i hi hj hk hm => (hyz i hi hj hk hm).trans (hxy i hi hj hk hm)

/-- Total number of unmerged elements remaining in `lcount` and `rcount`. -/
private def mergeSize {cells : ℕ} (x : MachineState cells) : ℕ :=
  x.scalars lcount + x.scalars rcount

/-- Memory values and references outside `[lo, hi)` are unchanged between `x` and `y`. -/
def LocalMemoryFrame {cells : ℕ} (x y : MachineState cells) (lo hi : ℕ) : Prop :=
  ∀ i : Fin cells, i.val < lo ∨ hi ≤ i.val → y.values i = x.values i ∧ y.refs i = x.refs i

/-- Full memory and cursor invariant while merging left run `L` and right run `R` after having
emitted `emitted` into the output slice starting at `base`. -/
structure LocalMergeContents (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact in `[0, n)`. -/
  keys_mem : LocalKeyMem keys x
  /-- Output buffer lies above the key slice. -/
  keys_separate : keys.length ≤ base
  /-- Remaining left run `L` starts at cursor `left`. -/
  left_entries : LocalEntries x (localPos (x.addr left)) L
  /-- Remaining right run `R` starts at cursor `right`. -/
  right_entries : LocalEntries x (localPos (x.addr right)) R
  /-- Already-emitted prefix sits at `base`. -/
  output_entries : LocalEntries x base emitted
  /-- Output cursor sits immediately past `emitted`. -/
  output_cursor : localPos (x.addr out) = base + emitted.length
  /-- `lcount` equals `L.length`. -/
  left_count : x.scalars lcount = L.length
  /-- `rcount` equals `R.length`. -/
  right_count : x.scalars rcount = R.length
  /-- Left cursor lies in the buffer region `[n, 3 * n]`. -/
  left_lo : keys.length ≤ localPos (x.addr left)
  /-- Right cursor lies in the buffer region `[n, 3 * n]`. -/
  right_lo : keys.length ≤ localPos (x.addr right)
  /-- Left run is disjoint from the output slice. -/
  left_separate : localPos (x.addr left) + L.length ≤ base ∨
    localPos (x.addr out) + (L.length + R.length) ≤ localPos (x.addr left)
  /-- Right run is disjoint from the output slice. -/
  right_separate : localPos (x.addr right) + R.length ≤ base ∨
    localPos (x.addr out) + (L.length + R.length) ≤ localPos (x.addr right)
  /-- Remaining output fits inside `[0, 3 * n)`. -/
  output_room : localPos (x.addr out) + (L.length + R.length) ≤ 3 * keys.length

/-- Head cursor selected by `side` (`false = left`, `true = right`). -/
private abbrev localSideHead (side : Bool) : Fin 8 := if side then right else left
/-- Key-address register selected by `side` (`false = lkey`, `true = rkey`). -/
private abbrev localSideItem (side : Bool) : Fin 8 := if side then rkey else lkey
/-- Run-length counter selected by `side` (`false = lcount`, `true = rcount`). -/
private abbrev localSideCount (side : Bool) : Fin 11 := if side then rcount else lcount

/-- One merge step leaves the ends of both input runs, the end of the output slice, buffer
registers `src`/`dst`, and memory outside `[out_x, out_y)` unchanged. -/
private structure LocalMergeFrame {cells : ℕ} (x y : MachineState cells) : Prop where
  /-- Outer scalar registers are preserved. -/
  scalars : MergeFrame x y
  /-- `src` buffer register is unchanged. -/
  src : y.addr LocalRef.Internal.src = x.addr LocalRef.Internal.src
  /-- `dst` buffer register is unchanged. -/
  dst : y.addr LocalRef.Internal.dst = x.addr LocalRef.Internal.dst
  /-- End of the left run is invariant. -/
  left_end : localPos (y.addr left) + y.scalars lcount = localPos (x.addr left) + x.scalars lcount
  /-- End of the right run is invariant. -/
  right_end : localPos (y.addr right) + y.scalars rcount =
    localPos (x.addr right) + x.scalars rcount
  /-- Output cursor only moves forward. -/
  out_le : localPos (x.addr out) ≤ localPos (y.addr out)
  /-- Output cursor plus remaining merge size is invariant. -/
  out_end : localPos (y.addr out) + mergeSize y = localPos (x.addr out) + mergeSize x
  /-- Only cells in `[out_x, out_y)` are modified. -/
  mem : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out))

private theorem LocalMergeFrame.refl {cells : ℕ} (x : MachineState cells) :
    LocalMergeFrame x x :=
  ⟨fun _ _ _ _ _ => rfl, rfl, rfl, rfl, rfl, le_rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

private theorem LocalMergeFrame.trans {cells : ℕ} {x y z : MachineState cells}
    (hxy : LocalMergeFrame x y) (hyz : LocalMergeFrame y z) : LocalMergeFrame x z :=
  ⟨hxy.scalars.trans hyz.scalars, hyz.src.trans hxy.src,
    hyz.dst.trans hxy.dst, hyz.left_end.trans hxy.left_end, hyz.right_end.trans hxy.right_end,
    hxy.out_le.trans hyz.out_le, hyz.out_end.trans hxy.out_end, fun a ha => ha.elim
      (fun hlo => ⟨(hyz.mem a (Or.inl (hlo.trans_le hxy.out_le))).1.trans
          (hxy.mem a (Or.inl hlo)).1,
        (hyz.mem a (Or.inl (hlo.trans_le hxy.out_le))).2.trans (hxy.mem a (Or.inl hlo)).2⟩)
      (fun hhi => ⟨(hyz.mem a (Or.inr hhi)).1.trans (hxy.mem a (Or.inr (hyz.out_le.trans hhi))).1,
        (hyz.mem a (Or.inr hhi)).2.trans (hxy.mem a (Or.inr (hyz.out_le.trans hhi))).2⟩)⟩

/-- Effect of emitting a single entry `i` from `side` into `out`. -/
private structure LocalEmission {cells : ℕ} (x y : MachineState cells) (side : Bool) (i : ℕ) :
    Prop where
  /-- Preserves the merge frame invariants. -/
  frame : LocalMergeFrame x y
  /-- Advances `left` iff `side = false`. -/
  left_cursor : localPos (y.addr left) = localPos (x.addr left) + if side then 0 else 1
  /-- Advances `right` iff `side = true`. -/
  right_cursor : localPos (y.addr right) = localPos (x.addr right) + if side then 1 else 0
  /-- Advances `out` by one cell. -/
  out_cursor : localPos (y.addr out) = localPos (x.addr out) + 1
  /-- Stores entry `(i, &keys[i])` at the previous `out` position. -/
  stored : ∃ a k : Fin cells, a.val = localPos (x.addr out) ∧ k.val = i ∧
    y.values a = i ∧ y.refs a = some k

private theorem LocalEmission.decreases {cells : ℕ} {x y : MachineState cells}
    {side : Bool} {i : ℕ} (h : LocalEmission x y side i) : mergeSize y + 1 = mergeSize x :=
  Nat.add_left_cancel
    (by simpa only [h.out_cursor, Nat.add_assoc, Nat.add_comm 1] using h.frame.out_end)

/-- Read-only merge frame touching only `{lvalue, rvalue}` and `{lkey, rkey}`. -/
private structure LocalMergeRead {cells : ℕ} (x y : MachineState cells) : Prop where
  /-- Scalars outside `{lvalue, rvalue}` are preserved. -/
  scalar : ∀ j, j ≠ lvalue → j ≠ rvalue → y.scalars j = x.scalars j
  /-- Pointers outside `{lkey, rkey}` are preserved. -/
  addr : ∀ j, j ≠ lkey → j ≠ rkey → y.addr j = x.addr j
  /-- Memory values are untouched. -/
  values : y.values = x.values
  /-- Memory references are untouched. -/
  refs : y.refs = x.refs

section ReadFrames

variable {cells : ℕ}

private theorem LocalMergeRead.trans {x y z : MachineState cells}
    (hxy : LocalMergeRead x y) (hyz : LocalMergeRead y z) : LocalMergeRead x z :=
  ⟨fun j hj hk => (hyz.scalar j hj hk).trans (hxy.scalar j hj hk),
    fun j hj hk => (hyz.addr j hj hk).trans (hxy.addr j hj hk),
    hyz.values.trans hxy.values, hyz.refs.trans hxy.refs⟩

private theorem LocalMergeRead.frame {x y : MachineState cells}
    (h : LocalMergeRead x y) : LocalMergeFrame x y :=
  ⟨fun j _ _ hj hk => h.scalar j hj hk,
    h.addr _ (by decide) (by decide), h.addr _ (by decide) (by decide),
    by rw [h.addr left (by decide) (by decide), h.scalar lcount (by decide) (by decide)],
    by rw [h.addr right (by decide) (by decide), h.scalar rcount (by decide) (by decide)],
    by rw [h.addr out (by decide) (by decide)],
    by rw [h.addr out (by decide) (by decide), mergeSize, mergeSize,
      h.scalar lcount (by decide) (by decide), h.scalar rcount (by decide) (by decide)],
    fun _ _ => ⟨congrFun h.values _, congrFun h.refs _⟩⟩

private theorem LocalMergeRead.size {x y : MachineState cells}
    (h : LocalMergeRead x y) : mergeSize y = mergeSize x :=
  congrArg₂ (· + ·) (h.scalar lcount (by decide) (by decide))
    (h.scalar rcount (by decide) (by decide))

private theorem LocalMergeContents.read {keys : List ℕ} {base : ℕ}
    {L R emitted : List ℕ} {x y : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base L R emitted x) (hf : LocalMergeRead x y) :
    LocalMergeContents keys base L R emitted y :=
  let hl := hf.addr left (by decide) (by decide)
  let hr := hf.addr right (by decide) (by decide)
  let ho := hf.addr out (by decide) (by decide)
  let hm (a : Fin (3 * keys.length)) : y.values a = x.values a ∧ y.refs a = x.refs a :=
    ⟨congrFun hf.values a, congrFun hf.refs a⟩
  ⟨fun j => (congrFun hf.values _).trans (h.keys_mem j), h.keys_separate,
    hl.symm ▸ h.left_entries.frame (fun a _ _ => hm a),
    hr.symm ▸ h.right_entries.frame (fun a _ _ => hm a),
    h.output_entries.frame (fun a _ _ => hm a),
    ho.symm ▸ h.output_cursor, (hf.scalar lcount (by decide) (by decide)).trans h.left_count,
    (hf.scalar rcount (by decide) (by decide)).trans h.right_count,
    hl.symm ▸ h.left_lo, hr.symm ▸ h.right_lo,
    hl.symm ▸ ho.symm ▸ h.left_separate, hr.symm ▸ ho.symm ▸ h.right_separate,
    ho.symm ▸ h.output_room⟩

private theorem localLoadRef_frame (x : MachineState cells) (head item : Fin 8)
    (hi : item = lkey ∨ item = rkey) :
    LocalMergeRead x ((Op.loadAddr item head).eval x) := by
  cases h : x.addr head <;> simp only [Op.eval, h, Option.elim_none, Option.elim_some]
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  · exact ⟨fun _ _ _ => rfl,
      fun j h₁ h₂ => Function.update_of_ne (hi.elim (· ▸ h₁) (· ▸ h₂)) _ _, rfl, rfl⟩

private theorem localLoadData_frame (x : MachineState cells) (item : Fin 8)
    (r : Fin 11) (hr : r = lvalue ∨ r = rvalue) :
    LocalMergeRead x ((Op.loadData r item).eval x) := by
  cases h : x.addr item <;> simp only [Op.eval, h, Option.elim_none, Option.elim_some]
  · exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  · exact ⟨fun j h₁ h₂ => Function.update_of_ne (hr.elim (· ▸ h₁) (· ▸ h₂)) _ _,
      fun _ _ _ => rfl, rfl, rfl⟩

end ReadFrames

/-! ### Emitting, comparing, and single-pair merge loops -/

/-- Execute `emit` from `side`, writing the head entry to `out` and decrementing its counter. -/
private theorem localEmit_both {n : ℕ} {x : MachineState (3 * n)} (side : Bool)
    {a h k : Fin (3 * n)} (ha : x.addr out = some a) (haLo : n ≤ a.val)
    (hh : x.addr (localSideHead side) = some h) (hhLo : n ≤ h.val)
    (hk : x.addr (localSideItem side) = some k)
    (hv : x.values h = k.val) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hp : 0 < x.scalars (localSideCount side))
    (hcntLe : x.scalars (localSideCount side) ≤ 5 * n + 2) :
    ∃ y, BothWithin n (emit (localSideHead side) (localSideItem side) (localSideCount side))
        x y 6 7 ∧
      LocalEmission x y side k.val := by
  let hd := localSideHead side
  let item := localSideItem side
  let count := localSideCount side
  let z := (Op.loadData lvalue hd).eval x
  let w := writeEntryState hd item z
  let y := (Op.scalar (M := model) .sub count count one).eval w
  have hne : hd ≠ out := by cases side <;> decide
  have hc : count ≠ lvalue := by cases side <;> decide
  have hz : z = { x with scalars := Function.update x.scalars lvalue k.val } := by
    simp only [z, hd, Op.eval, hh, Option.elim_some, hv]
  obtain ⟨hbw, hws⟩ := writeEntry_both hd item z (hz ▸ ha)
    (by simpa only [hz, hd] using hh) hne haLo
    (by update_simp [hz] using ho) (by update_simp [hz] using ht)
    (by cases side <;>
      simp [hd, localSideHead, show left ≠ key by decide, show right ≠ key by decide, hhLo])
  have hw_sc : w.scalars = z.scalars := hws.scalars
  have hby := both_scalar .sub count count one w (by
    simp only [hw_sc, hz, model, Function.update_of_ne hc]
    exact (Nat.sub_le (x.scalars count : ℕ) _).trans hcntLe)
  have hys : y.scalars =
      Function.update (Function.update x.scalars lvalue k.val) count (x.scalars count - 1) := by
    simp only [y, Op.eval, model, hw_sc, hz, Function.update_of_ne hc,
      Function.update_of_ne (by decide : one ≠ lvalue), ho]
  have hya : y.addr = Function.update (Function.update x.addr out (Direction.move .next a))
      hd (Direction.move .next h) := hws.addr.trans (by rw [hz])
  have hyv : y.values = Function.update x.values a k.val := by
    simpa [y, w, Op.eval, hz] using hws.values
  have hyr : y.refs = Function.update x.refs a (some k) := by
    simpa [y, w, Op.eval, hz, item, hk] using hws.refs
  have hout : localPos (y.addr out) = localPos (x.addr out) + 1 := by
    simp [hya, Function.update_of_ne hne.symm, ha]
  have hleft : localPos (y.addr left) = localPos (x.addr left) + if side then 0 else 1 := by
    cases side
    · simp [hya, hd, localSideHead, show x.addr left = some h from hh]
    · simp [hya, hd, localSideHead, Function.update_of_ne (by decide : left ≠ right),
        Function.update_of_ne (by decide : left ≠ out)]
  have hright : localPos (y.addr right) = localPos (x.addr right) + if side then 1 else 0 := by
    cases side
    · simp [hya, hd, localSideHead, Function.update_of_ne (by decide : right ≠ left),
        Function.update_of_ne (by decide : right ≠ out)]
    · simp [hya, hd, localSideHead, show x.addr right = some h from hh]
  refine ⟨y, (both_loadData lvalue hd x hh).seq (hbw.seq hby),
    ⟨?_, hleft, hright, hout, ⟨a, k, by simp [ha], rfl, by simp [hyv], by simp [hyr]⟩⟩⟩
  have hyl := congrFun hys lcount
  have hyr' := congrFun hys rcount
  cases side <;>
    simp only [hd, count, localSideHead, localSideCount, Bool.false_eq_true, ↓reduceIte, model,
      Function.update_self, Function.update_of_ne (by decide : lcount ≠ lvalue),
      Function.update_of_ne (by decide : rcount ≠ lvalue),
      Function.update_of_ne (by decide : lcount ≠ rcount),
      Function.update_of_ne (by decide : rcount ≠ lcount)] at hys hya hyl hyr' hp hleft hright ⊢ <;>
    exact ⟨fun r _ _ _ _ => by update_simp [hys], by update_simp [hya], by update_simp [hya],
      by omega, by omega, by omega, by simp only [mergeSize, hyl, hyr', hout]; omega,
      fun q hq => by
        rw [hout, ha] at hq
        simp [hyv, hyr, show q ≠ a from fun h => by simp [h] at hq]⟩

private theorem LocalMergeContents.emit {keys : List ℕ} {base i : ℕ} {side : Bool}
    {L R U V emitted : List ℕ} {x y : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base L R emitted x) (he : LocalEmission x y side i)
    (hleft : LocalEntries x (localPos (y.addr left)) U)
    (hright : LocalEntries x (localPos (y.addr right)) V)
    (hl : localPos (y.addr left) + U.length = localPos (x.addr left) + L.length)
    (hr : localPos (y.addr right) + V.length = localPos (x.addr right) + R.length) :
    LocalMergeContents keys base U V (emitted ++ [i]) y := by
  have hlc : y.scalars lcount = U.length :=
    Nat.add_left_cancel (hl.symm ▸ h.left_count ▸ he.frame.left_end)
  have hrc : y.scalars rcount = V.length :=
    Nat.add_left_cancel (hr.symm ▸ h.right_count ▸ he.frame.right_end)
  have htotal : localPos (y.addr out) + (U.length + V.length) =
      localPos (x.addr out) + (L.length + R.length) := by
    simpa only [mergeSize, hlc, hrc, h.left_count, h.right_count] using he.frame.out_end
  have hlo := h.output_cursor
  have hstepL : localPos (x.addr left) ≤ localPos (y.addr left) :=
    he.left_cursor ▸ Nat.le_add_right _ _
  have hstepR : localPos (x.addr right) ≤ localPos (y.addr right) :=
    he.right_cursor ▸ Nat.le_add_right _ _
  obtain ⟨a, k, ha, hk, hv, hq⟩ := he.stored
  refine ⟨fun j => (he.frame.mem _ (Or.inl (lt_of_lt_of_le j.isLt
      (h.keys_separate.trans (hlo ▸ Nat.le_add_right _ _))))).1.trans (h.keys_mem j),
    h.keys_separate,
    hleft.frame fun p hp₁ hp₂ => he.frame.mem p
      (h.left_separate.imp (fun h₁ => by omega) (fun h₂ => by omega)),
    hright.frame fun p hp₁ hp₂ => he.frame.mem p
      (h.right_separate.imp (fun h₁ => by omega) (fun h₂ => by omega)),
    hk ▸ (h.output_entries.frame fun a _ hlt =>
      he.frame.mem a (Or.inl (hlo.symm ▸ hlt))).snoc (ha.trans hlo) (hv.trans hk.symm) hq,
    by rw [he.out_cursor, hlo, List.length_append, List.length_singleton, Nat.add_assoc],
    hlc, hrc, h.left_lo.trans hstepL, h.right_lo.trans hstepR,
    hl.symm ▸ htotal.symm ▸ h.left_separate.imp_right (·.trans hstepL),
    hr.symm ▸ htotal.symm ▸ h.right_separate.imp_right (·.trans hstepR),
    htotal.symm ▸ h.output_room⟩

/-- Postcondition of `compareHeads`: loads `rkey`, `lvalue`, and `rvalue` within a read frame. -/
private structure LocalCompareSpec {n : ℕ} (ki kj : Fin (3 * n))
    (x y : MachineState (3 * n)) : Prop where
  /-- Only `{lvalue, rvalue}` and `{lkey, rkey}` are modified. -/
  read : LocalMergeRead x y
  /-- `lkey` still points to `ki`. -/
  lkey_eq : y.addr lkey = some ki
  /-- `rkey` points to `kj`. -/
  rkey_eq : y.addr rkey = some kj
  /-- `lvalue` holds the key at `ki`. -/
  lvalue_eq : y.scalars lvalue = x.values ki
  /-- `rvalue` holds the key at `kj`. -/
  rvalue_eq : y.scalars rvalue = x.values kj

/-- Execute `compareHeads` to load the right key reference and both head key values. -/
private theorem localCompare_both {n : ℕ} {x : MachineState (3 * n)} {a ki kj : Fin (3 * n)}
    (hl : x.addr lkey = some ki) (hr : x.addr right = some a) (ha : n ≤ a.val)
    (hj : x.refs a = some kj) (h1 : x.scalars one = 1) :
    ∃ y, BothWithin n compareHeads x y 3 4 ∧ LocalCompareSpec ki kj x y := by
  let a₁ := (Op.loadAddr rkey right).eval x
  let a₂ := (Op.loadData lvalue lkey).eval a₁
  let y := (Op.loadData rvalue rkey).eval a₂
  have h₁ : a₁.addr lkey = some ki := by
    simp [a₁, Op.eval, hr, Function.update_of_ne (by decide : lkey ≠ rkey), hl]
  have h₂ : a₁.addr rkey = some kj := by simp [a₁, Op.eval, hr, hj]
  have h₃ : a₂.addr rkey = some kj := by simp [a₂, Op.eval, h₁, h₂]
  have hf := ((localLoadRef_frame x right rkey (Or.inr rfl)).trans
    (localLoadData_frame a₁ lkey lvalue (Or.inl rfl))).trans
    (localLoadData_frame a₂ rkey rvalue (Or.inr rfl))
  exact ⟨y, (both_loadAddr rkey right x hr ha h1).seq
      ((both_loadData lvalue lkey a₁ h₁).seq (both_loadData rvalue rkey a₂ h₃)),
    hf, by simp [y, a₂, Op.eval, h₂, h₁], by simp [y, Op.eval, h₃],
    by simp [y, a₂, a₁, Op.eval, hr, hj, hl,
         Function.update_of_ne (by decide : lkey ≠ rkey),
         Function.update_of_ne (by decide : lvalue ≠ rvalue)],
    by simp [y, a₂, a₁, Op.eval, hr, hj, hl,
         Function.update_of_ne (by decide : lkey ≠ rkey)]⟩

private theorem localEmitSide_both {keys : List ℕ} {base i : ℕ}
    {L R emitted : List ℕ} {x : MachineState (3 * keys.length)} (side : Bool)
    (h : LocalMergeContents keys base (if side then L else i :: L) (if side then i :: R else R)
      emitted x) {k : Fin (3 * keys.length)}
    (hk : x.addr (localSideItem side) = some k) (hi : k.val = i)
    (h1 : x.scalars one = 1) (h2 : x.scalars two = 2) :
    ∃ y, BothWithin keys.length
        (emit (localSideHead side) (localSideItem side) (localSideCount side)) x y 6 7 ∧
      LocalEmission x y side i ∧ LocalMergeContents keys base L R (emitted ++ [i]) y := by
  have hroom := h.output_room
  have hlen : (if side then L else i :: L).length + (if side then i :: R else R).length =
      L.length + R.length + 1 := by cases side <;> simp <;> omega
  have hlo := h.output_cursor
  have hsep := h.keys_separate
  obtain ⟨a, ha, haval⟩ := localPos_some (by omega : localPos (x.addr out) < 3 * keys.length)
  have ⟨p, hp, hpLo, hv, hc, hle⟩ : ∃ p, x.addr (localSideHead side) = some p ∧
      keys.length ≤ p.val ∧ x.values p = i ∧ 0 < (x.scalars (localSideCount side) : ℕ) ∧
      x.scalars (localSideCount side) ≤ 5 * keys.length + 2 := by
    cases side <;> simp only [localSideCount, Bool.false_eq_true, ↓reduceIte]
    · obtain ⟨p, _, hp, _, hv, _⟩ := h.left_entries.head
      have hcnt : x.scalars lcount = L.length + 1 := by simpa using h.left_count
      exact ⟨p, hp, by simpa [hp] using h.left_lo, hv,
        by simp only [hcnt]; omega, by simp only [hcnt]; omega⟩
    · obtain ⟨p, _, hp, _, hv, _⟩ := h.right_entries.head
      have hcnt : x.scalars rcount = R.length + 1 := by simpa using h.right_count
      exact ⟨p, hp, by simpa [hp] using h.right_lo, hv,
        by simp only [hcnt]; omega, by simp only [hcnt]; omega⟩
  obtain ⟨y, hy, he⟩ := localEmit_both side ha (by omega) hp hpLo hk (hv.trans hi.symm) h1 h2 hc hle
  rw [hi] at he
  have hL := he.left_cursor
  have hR := he.right_cursor
  cases side <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hL hR h
  · exact ⟨y, hy, he, h.emit he (hL.symm ▸ h.left_entries.tail) (hR.symm ▸ h.right_entries)
      (by simp only [hL, List.length_cons]; omega) (by rw [hR])⟩
  · exact ⟨y, hy, he, h.emit he (hL.symm ▸ h.left_entries) (hR.symm ▸ h.right_entries.tail)
      (by rw [hL]) (by simp only [hR, List.length_cons]; omega)⟩

/-- Boolean comparator `keys[a] ≤ keys[b]` used by `List.merge` for stable merging. -/
abbrev localKeyLE (keys : List ℕ) (a b : ℕ) : Bool :=
  decide (keys.getD a 0 ≤ keys.getD b 0)

/-- Existential merge invariant tying the live buffer contents to the target merged list `goal`. -/
private structure LocalMergeModel (keys : List ℕ) (base : ℕ) (goal : List ℕ)
    (x : MachineState (3 * keys.length)) : Prop where
  /-- Witness runs `L`, `R`, and emitted prefix `emitted` whose stable merge yields `goal`. -/
  runs : ∃ L R emitted, LocalMergeContents keys base L R emitted x ∧
    emitted ++ List.merge L R (localKeyLE keys) = goal

/-- Execute one stable comparison-and-emit step `mergeStep` while the left run is nonempty. -/
private theorem localMergeStep_both {keys : List ℕ} {base : ℕ}
    {goal : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeModel keys base goal x) (hindex : ∀ i ∈ goal, i < keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hp : 0 < x.scalars lcount) :
    ∃ y, BothWithin keys.length mergeStep x y 13 16 ∧ LocalMergeFrame x y ∧
      mergeSize y + 1 = mergeSize x ∧ LocalMergeModel keys base goal y := by
  obtain ⟨L, R, emitted, hc, he⟩ := h.runs
  cases L with
  | nil => exact (Nat.lt_irrefl _ (hc.left_count ▸ hp)).elim
  | cons i L =>
    obtain ⟨p, ki, hpi, hki, _, hri⟩ := hc.left_entries.head
    let a := (Op.loadAddr lkey left).eval x
    have ha := both_loadAddr lkey left x hpi (by simpa [hpi] using hc.left_lo) ho
    have haf := localLoadRef_frame x left lkey (Or.inl rfl)
    have hca := hc.read haf
    have hao := (haf.scalar one (by decide) (by decide)).trans ho
    have hat := (haf.scalar two (by decide) (by decide)).trans ht
    have hai : a.addr lkey = some ki := by simp [a, Op.eval, hpi, hri]
    cases R with
    | nil =>
      obtain ⟨y, hy, hyf, hout⟩ := localEmitSide_both false hca hai hki hao hat
      exact ⟨y, (ha.seq (BothWithin.branch_neg (by simp [hca.right_count]) hy)).mono
          (by decide) (by decide),
        haf.frame.trans hyf.frame, hyf.decreases.trans haf.size,
        ⟨L, [], emitted ++ [i], hout, by simpa [List.append_assoc] using he⟩⟩
    | cons j R =>
      have hmem (u : ℕ) (hu : u ∈ (i :: L) ++ (j :: R)) : u < keys.length :=
        hindex u (he ▸ List.mem_append_right _ ((List.merge_perm_append _).symm.subset hu))
      have htest : a.scalars zero < a.scalars rcount := by
        simpa only [a, (haf.scalar zero (by decide) (by decide)).trans hz, hca.right_count,
          List.length_cons] using Nat.zero_lt_succ R.length
      obtain ⟨q, kj, hqj, hkj, _, hrj⟩ := hca.right_entries.head
      obtain ⟨b, hb, hcmpSpec⟩ :=
        localCompare_both hai hqj (by simpa [hqj] using hca.right_lo) hrj hao
      have hbo := (hcmpSpec.read.scalar one (by decide) (by decide)).trans hao
      have hbt := (hcmpSpec.read.scalar two (by decide) (by decide)).trans hat
      have hleft : b.scalars lvalue = keys.getD i 0 := by
        rw [hcmpSpec.lvalue_eq, hca.keys_mem.getD (hki.symm ▸ hmem i (by simp)), hki]
      have hright : b.scalars rvalue = keys.getD j 0 := by
        rw [hcmpSpec.rvalue_eq, hca.keys_mem.getD (hkj.symm ▸ hmem j (by simp)), hkj]
      have hfr := haf.trans hcmpSpec.read
      rw [List.cons_merge_cons] at he
      by_cases hcmp : keys.getD j 0 < keys.getD i 0
      · obtain ⟨y, hy, hyf, hout⟩ :=
          localEmitSide_both true (hca.read hcmpSpec.read) hcmpSpec.rkey_eq hkj hbo hbt
        exact ⟨y, (ha.seq (BothWithin.branch_pos htest
            (hb.seq (BothWithin.branch_pos (by rwa [hleft, hright]) hy)))).mono
            (by decide) (by decide),
          hfr.frame.trans hyf.frame, hyf.decreases.trans hfr.size,
          ⟨i :: L, R, emitted ++ [j], hout, by
            simpa only [localKeyLE, decide_eq_false (Nat.not_le_of_gt hcmp),
              Bool.false_eq_true, ite_false, List.append_assoc, List.singleton_append] using he⟩⟩
      · obtain ⟨y, hy, hyf, hout⟩ :=
          localEmitSide_both false (hca.read hcmpSpec.read) hcmpSpec.lkey_eq hki hbo hbt
        exact ⟨y, ha.seq (BothWithin.branch_pos htest
            (hb.seq (BothWithin.branch_neg (by rwa [hleft, hright]) hy))),
          hfr.frame.trans hyf.frame, hyf.decreases.trans hfr.size,
          ⟨L, j :: R, emitted ++ [i], hout, by
            simpa only [localKeyLE, decide_eq_true (Nat.le_of_not_gt hcmp), ite_true,
              List.append_assoc, List.singleton_append] using he⟩⟩

/-- Execute one right-run drain step `drainRight` after the left run is exhausted. -/
private theorem localDrainStep_both {keys : List ℕ} {base : ℕ}
    {goal : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeModel keys base goal x) (ho : x.scalars one = 1) (ht : x.scalars two = 2)
    (hl : x.scalars lcount = 0) (hp : 0 < x.scalars rcount) :
    ∃ y, BothWithin keys.length drainRight x y 7 9 ∧ LocalMergeFrame x y ∧
      mergeSize y + 1 = mergeSize x ∧ y.scalars lcount = 0 ∧ LocalMergeModel keys base goal y := by
  obtain ⟨L, R, emitted, hc, he⟩ := h.runs
  obtain rfl : L = [] := List.length_eq_zero_iff.mp (hc.left_count.symm.trans hl)
  cases R with
  | nil => exact (Nat.lt_irrefl _ (hc.right_count ▸ hp)).elim
  | cons j R =>
    obtain ⟨p, ki, hpi, hki, _, hri⟩ := hc.right_entries.head
    have ha := both_loadAddr rkey right x hpi (by simpa [hpi, localPos] using hc.right_lo) ho
    have haf := localLoadRef_frame x right rkey (Or.inr rfl)
    obtain ⟨y, hy, hyf, hout⟩ := localEmitSide_both true (hc.read haf)
      (by simp [localSideItem, Op.eval, hpi, hri])
      hki ((haf.scalar one (by decide) (by decide)).trans ho)
      ((haf.scalar two (by decide) (by decide)).trans ht)
    exact ⟨y, ha.seq hy, haf.frame.trans hyf.frame, hyf.decreases.trans haf.size,
      hout.left_count, ⟨[], R, emitted ++ [j], hout, by simpa [List.append_assoc] using he⟩⟩

private theorem localMergeLoop_both {n : ℕ} (counter : Fin 11) (body : SortCode)
    (P : MachineState (3 * n) → Prop)
    (step : ∀ x, P x → x.scalars one = 1 → x.scalars two = 2 → 0 < x.scalars counter →
      ∃ y, BothWithin n body x y 13 16 ∧ LocalMergeFrame x y ∧
        mergeSize y + 1 = mergeSize x ∧ P y)
    (x : MachineState (3 * n)) (h1 : x.scalars one = 1) (h2 : x.scalars two = 2) (hx : P x) :
    ∃ y tL tW, BothWithin n (.loopUntil (less counter one) body) x y tL tW ∧
      LocalMergeFrame x y ∧ y.scalars counter = 0 ∧
      tL + 15 * mergeSize y ≤ 15 * mergeSize x + 1 ∧
      tW + 18 * mergeSize y ≤ 18 * mergeSize x + 1 ∧ P y := by
  induction hn : mergeSize x using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    by_cases hy : (x.scalars counter : ℕ) = 0
    · exact ⟨x, 1, 1, BothWithin.loopUntil_exit (by rw [hy, h1]; decide),
        LocalMergeFrame.refl x, hy, by omega, by omega, hx⟩
    · obtain ⟨y, hyb, hxy, hdecr, hyp⟩ := step x hx h1 h2 (Nat.pos_of_ne_zero hy)
      obtain ⟨z, tL, tW, hz, hyz, hstop, htL, htW, hzp⟩ := ih (mergeSize y) (by omega) y
        ((hxy.scalars one (by decide) (by decide) (by decide) (by decide)).trans h1)
        ((hxy.scalars two (by decide) (by decide) (by decide) (by decide)).trans h2) hyp rfl
      exact ⟨z, 13 + tL + 2, 16 + tW + 2,
        BothWithin.loopUntil_iter
          (by rw [h1]; exact Nat.not_lt_of_ge (Nat.pos_of_ne_zero hy)) hyb hz,
        hxy.trans hyz, hstop, by omega, by omega, hzp⟩

/-- Postcondition after merging runs `L` and `R` into `base` and advancing `left` to the end of
`R`. -/
structure LocalMergeSuffixSpec (keys : List ℕ) (base : ℕ) (L R emitted : List ℕ)
    (x y : MachineState (3 * keys.length)) : Prop where
  /-- Input keys remain intact. -/
  keys_mem : LocalKeyMem keys y
  /-- Output slice now holds `emitted ++ List.merge L R (localKeyLE keys)`. -/
  output : LocalEntries y base (emitted ++ List.merge L R (localKeyLE keys))
  /-- `left` advances to the end of `R`. -/
  left_cursor : localPos (y.addr left) = localPos (x.addr right) + R.length
  /-- `out` advances by `L.length + R.length`. -/
  out_cursor : localPos (y.addr out) = localPos (x.addr out) + (L.length + R.length)
  /-- Only cells in `[out_x, out_y)` were written. -/
  memory : LocalMemoryFrame x y (localPos (x.addr out)) (localPos (y.addr out))
  /-- Outer scalar registers are preserved. -/
  scalars : MergeFrame x y
  /-- `src` buffer register is unchanged. -/
  src : y.addr LocalRef.Internal.src = x.addr LocalRef.Internal.src
  /-- `dst` buffer register is unchanged. -/
  dst : y.addr LocalRef.Internal.dst = x.addr LocalRef.Internal.dst

theorem localMergeSuffix_both {keys : List ℕ} {base : ℕ}
    {L R emitted : List ℕ} {x : MachineState (3 * keys.length)}
    (h : LocalMergeContents keys base L R emitted x)
    (hindex : ∀ i ∈ emitted ++ (L ++ R), i < keys.length)
    (hz : x.scalars zero = 0) (ho : x.scalars one = 1) (ht : x.scalars two = 2) :
    ∃ y, BothWithin keys.length ((.loopUntil (less lcount one) mergeStep ▷
        .loopUntil (less rcount one) drainRight) ▷ copyRef left right)
        x y (15 * (L.length + R.length) + 3) (18 * (L.length + R.length) + 3) ∧
      LocalMergeSuffixSpec keys base L R emitted x y := by
  let goal := emitted ++ List.merge L R (localKeyLE keys)
  have hgoal : ∀ i ∈ goal, i < keys.length := fun i hi =>
    hindex i ((List.Perm.append_left emitted (List.merge_perm_append _)).subset hi)
  obtain ⟨a, tL₁, tW₁, ha, hxa, hla, htL₁, htW₁, hpa⟩ := localMergeLoop_both lcount mergeStep
    (fun z => z.scalars zero = 0 ∧ LocalMergeModel keys base goal z)
    (fun _ hy hone htwo hp => by
      obtain ⟨z, hz', hf, hd, hm⟩ := localMergeStep_both hy.2 hgoal hy.1 hone htwo hp
      exact ⟨z, hz', hf, hd,
        (hf.scalars zero (by decide) (by decide) (by decide) (by decide)).trans hy.1, hm⟩)
    x ho ht ⟨hz, ⟨L, R, emitted, h, rfl⟩⟩
  obtain ⟨b, tL₂, tW₂, hb, hab, hrb, htL₂, htW₂, hpb⟩ := localMergeLoop_both rcount drainRight
    (fun z => z.scalars lcount = 0 ∧ LocalMergeModel keys base goal z)
    (fun _ hy hone htwo hp => by
      obtain ⟨z, hz', hf, hd, hl, hm⟩ := localDrainStep_both hy.2 hone htwo hy.1 hp
      exact ⟨z, hz'.mono (by decide) (by decide), hf, hd, hl, hm⟩)
    a ((hxa.scalars one (by decide) (by decide) (by decide) (by decide)).trans ho)
    ((hxa.scalars two (by decide) (by decide) (by decide) (by decide)).trans ht) ⟨hla, hpa.2⟩
  obtain ⟨L', R', emitted', hc, he⟩ := hpb.2.runs
  obtain rfl : L' = [] := List.length_eq_zero_iff.mp (hc.left_count.symm.trans hpb.1)
  obtain rfl : R' = [] := List.length_eq_zero_iff.mp (hc.right_count.symm.trans hrb)
  let y := (Op.copyAddr left right).eval b
  have hbframe := hxa.trans hab
  have hyo : y.addr out = b.addr out := by update_simp [y, Op.eval]
  exact ⟨y, ((ha.seq hb).seq (both_copyAddr left right b)).mono
      (by simp only [mergeSize, h.left_count, h.right_count, hpb.1, hrb] at htL₁ htL₂ ⊢; omega)
      (by simp only [mergeSize, h.left_count, h.right_count, hpb.1, hrb] at htW₁ htW₂ ⊢; omega),
    hc.keys_mem, (by simpa [goal] using he : emitted' = _) ▸ hc.output_entries,
    by rw [show y.addr left = b.addr right by update_simp [y, Op.eval]]
       simpa only [hrb, h.right_count, Nat.add_zero] using hbframe.right_end,
    by simpa only [hyo, mergeSize, hpb.1, hrb, h.left_count, h.right_count, Nat.add_zero] using
      hbframe.out_end,
    hyo.symm ▸ hbframe.mem, hbframe.scalars,
    (by update_simp [y, Op.eval] : y.addr src = b.addr src).trans hbframe.src,
    (by update_simp [y, Op.eval] : y.addr dst = b.addr dst).trans hbframe.dst⟩

end Cslib.Algorithms.WordRAM.MergeSort.LocalRef.Internal
