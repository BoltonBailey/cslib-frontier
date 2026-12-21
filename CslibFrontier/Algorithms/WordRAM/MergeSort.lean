/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.ListArray
public import Mathlib.Data.Nat.Log

import CslibFrontier.Computability.WordRAM.Copy
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Tactic.StrideOmega

/-!
# Stable Key-Indexed Bottom-Up Merge Sort on the Word RAM

This module implements deterministic `O(n log n)` bottom-up iterative key-indexed permutation merge
sort (`mergeSortPerm`) over `Cslib.WordRAM.Basis.standard`. Given an `n`-word array `keys : List ℕ`
at `keyBase`, an `n`-word output slice at `permBase`, and an `n`-word scratch buffer at `bufBase`
(`keyBase + n ≤ permBase` and `permBase + n ≤ bufBase`), `mergeSortPerm` initializes
`perm[0..n) := [0, …, n - 1]` and performs `⌈log₂ n⌉` bottom-up merge passes using
`Cslib.WordRAM.ArrayCopy.program` for each pass's copy-back step.

Because equal keys break ties toward the left run, `mergeSortPerm` preserves the strict asymmetric
order `StableKeyOrder keys`, so indexing any list `xs` by the resulting permutation `perm` agrees
propositionally (`=`) with Lean's stable `List.mergeSort` (`filterMap_getElem?_eq_mergeSort`).

## Main definitions

* `Cslib.Algorithms.WordRAM.MergeSort.Reg.len`, `Cslib.Algorithms.WordRAM.MergeSort.Reg.keyBase`,
  `Cslib.Algorithms.WordRAM.MergeSort.Reg.permBase`,
  `Cslib.Algorithms.WordRAM.MergeSort.Reg.bufBase`: caller parameter registers of the 18-register
  program.
* `Cslib.Algorithms.WordRAM.MergeSort.StableKeyOrder`: strict tie-breaking key order
  `keys[a] < keys[b] ∨ (keys[a] = keys[b] ∧ a < b)`.
* `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`: structured 18-register Word-RAM key-indexed
  merge sort program.

## Main results

* `Cslib.Algorithms.WordRAM.MergeSort.not_readsWidth_mergeSortPerm`: `mergeSortPerm` never reads
  the physical word width.
* `Cslib.Algorithms.WordRAM.MergeSort.isRandFree_mergeSortPerm`: `mergeSortPerm` is deterministic
  (randomness-free).
* `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm_exec`: `52 * n * ⌈log₂ n⌉ + 5 * n + 7`
  instruction bound producing a stable index permutation `perm` of `List.range keys.length`,
  modifying only the `permBase` and `bufBase` slices.
* `Cslib.Algorithms.WordRAM.MergeSort.filterMap_getElem?_eq_mergeSort`: indexing `xs` by any stable
  key permutation equals `xs.mergeSort (fun x y => decide (key x ≤ key y))`.

## References

* [D. E. Knuth, *The Art of Computer Programming, Volume 3: Sorting and Searching*,
  Section 5.2.4][Knuth1998]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein, *Introduction to Algorithms*
  (3rd ed.), Section 2.3][CLRS2009]
-/

public section

namespace Cslib.Algorithms.WordRAM.MergeSort

open Cslib.WordRAM

/-- Strict tie-breaking key order on `0 .. keys.length - 1`: orders indices by strictly increasing
`keys.getD · 0`, breaking ties by smaller original index. -/
@[expose] def StableKeyOrder (keys : List ℕ) (a b : ℕ) : Prop :=
  keys.getD a 0 < keys.getD b 0 ∨ (keys.getD a 0 = keys.getD b 0 ∧ a < b)

theorem StableKeyOrder.le {keys : List ℕ} {a b : ℕ} (h : StableKeyOrder keys a b) :
    keys.getD a 0 ≤ keys.getD b 0 := by
  rcases h with h | ⟨h, _⟩ <;> omega

theorem StableKeyOrder.asym {keys : List ℕ} {a b : ℕ} (h : StableKeyOrder keys a b) :
    ¬ StableKeyOrder keys b a := by
  simp only [StableKeyOrder] at h ⊢; omega

/-! ## Pure Stability Equivalence with `List.mergeSort` -/

private theorem pairwise_stableKeyOrder_merge {keys A B : List ℕ}
    (hA : A.Pairwise (StableKeyOrder keys)) (hB : B.Pairwise (StableKeyOrder keys))
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a < b) :
    (List.merge A B (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0))).Pairwise
      (StableKeyOrder keys) := by
  induction A generalizing B with
  | nil => simpa using hB
  | cons a as iha =>
    induction B with
    | nil => simpa using hA
    | cons b bs ihb =>
      rw [List.cons_merge_cons]
      obtain ⟨ha, has⟩ := List.pairwise_cons.mp hA
      obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hB
      split_ifs with hle <;> refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ?_⟩
      · grind [StableKeyOrder, (List.merge_perm_append _).subset hz]
      · exact iha has hB fun p hp q hq => hAB p (.tail _ hp) q hq
      · grind [StableKeyOrder, (List.merge_perm_append _).subset hz]
      · exact ihb hbs fun p hp q hq => hAB p hp q (.tail _ hq)

/-- Indexing `xs : List α` by any permutation `perm` of `List.range xs.length` ordered by
`StableKeyOrder (xs.map key)` yields `xs.mergeSort (fun x y => decide (key x ≤ key y))`
identically. -/
theorem filterMap_getElem?_eq_mergeSort {α : Type*} (xs : List α) (key : α → ℕ)
    {perm : List ℕ} (hperm : perm.Perm (List.range xs.length))
    (hpw : perm.Pairwise (StableKeyOrder (xs.map key))) :
    perm.filterMap (xs[·]?) = xs.mergeSort (fun x y => decide (key x ≤ key y)) := by
  classical
  let Z := xs.zipIdx
  let le : α × ℕ → α × ℕ → Bool := fun p q => decide (key p.1 ≤ key q.1)
  let R : α × ℕ → α × ℕ → Prop := fun p q => key p.1 < key q.1 ∨ (key p.1 = key q.1 ∧ p.2 < q.2)
  have hperm_Z : (perm.filterMap (Z[·]?)).Perm Z := by
    conv_rhs => rw [← List.filterMap_range_getElem? (xs := Z), List.length_zipIdx]
    exact hperm.filterMap _
  have hpw_Z : (perm.filterMap (Z[·]?)).Pairwise R :=
    hpw.filterMap _ fun a b hab p hp q hq => by
      simp only [Z, List.getElem?_zipIdx, Option.map_eq_some_iff] at hp hq
      obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩ := And.intro hp hq
      simp only [StableKeyOrder, List.getD_eq_getElem?_getD, List.getElem?_map, hx, hy,
        Option.map_some, Option.getD_some] at hab
      simpa only [R, Nat.zero_add] using hab
  have hle_tr : ∀ a b c, le a b = true → le b c = true → le a c = true := fun _ _ _ => by grind
  have hle_tot : ∀ a b, (le a b || le b a) = true := fun _ _ => by grind
  have hnd : (Z.mergeSort le).Nodup :=
    ((hperm_Z.trans (List.mergeSort_perm _ _).symm).nodup_iff).mp (hpw_Z.imp fun h => by grind)
  have hidx : ∀ {l : List (α × ℕ)}, l.Nodup → l.Pairwise (fun a b => l.idxOf a < l.idxOf b) := by
    intro l hnd
    induction l with
    | nil => exact .nil
    | cons x xs ih =>
      obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
      refine List.pairwise_cons.mpr ⟨fun _ hy => by simp [show x ≠ _ from fun e => hx (e ▸ hy)],
        (ih hnd').imp_of_mem fun ha hb h => by
          simp [show x ≠ _ from fun e => hx (e ▸ ha), show x ≠ _ from fun e => hx (e ▸ hb), h]⟩
  have hms_pw : (Z.mergeSort le).Pairwise R := by
    refine List.pairwise_iff_forall_sublist.mpr fun {p q} hpq => ?_
    rcases p with ⟨px, pi⟩
    rcases q with ⟨qx, qi⟩
    have hle : key px ≤ key qx := by
      simpa [le] using (List.pairwise_mergeSort hle_tr hle_tot Z).sublist hpq
    have hne : (px, pi) ≠ (qx, qi) := by simpa using hnd.sublist hpq
    by_contra hnot
    have hp_mem :=
      List.mem_zipIdx ((List.mergeSort_perm _ _).subset (hpq.subset List.mem_cons_self))
    have hq_mem := List.mem_zipIdx ((List.mergeSort_perm _ _).subset
      (hpq.subset (List.mem_cons_of_mem _ List.mem_cons_self)))
    have hlt : qi < pi := by dsimp only [R] at hnot; grind
    have hqp_Z : [(qx, qi), (px, pi)].Sublist Z := by
      simpa only [List.take_append_drop, List.singleton_append] using
        (List.singleton_sublist.mpr (show (qx, qi) ∈ Z.take (qi + 1) from
          List.mem_take_iff_getElem.mpr ⟨qi, by simp [Z]; omega, by simp [Z, hq_mem.2.2]⟩)).append
          (List.singleton_sublist.mpr (show (px, pi) ∈ Z.drop (qi + 1) from
            List.mem_drop_iff_getElem.mpr ⟨pi - (qi + 1), by simp [Z]; omega,
              by simp [Z, hp_mem.2.2, show qi + 1 + (pi - (qi + 1)) = pi by omega]⟩))
    have h1 : (Z.mergeSort le).idxOf (px, pi) < (Z.mergeSort le).idxOf (qx, qi) := by
      simpa using (hidx hnd).sublist hpq
    have h2 : (Z.mergeSort le).idxOf (qx, qi) < (Z.mergeSort le).idxOf (px, pi) := by
      simpa using (hidx hnd).sublist (List.pair_sublist_mergeSort hle_tr hle_tot (by grind) hqp_Z)
    omega
  have heq_Z : perm.filterMap (Z[·]?) = Z.mergeSort le :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => by grind) hpw_Z hms_pw
      (hperm_Z.trans (List.mergeSort_perm _ _).symm)
  rw [← List.zipIdx_map_fst 0 xs,
    ← List.map_mergeSort (f := Prod.fst) (r := le) (fun _ _ _ _ => rfl),
    ← heq_Z, List.map_filterMap]
  simp only [← List.getElem?_map, Z, List.zipIdx_map_fst]

/-! ## Private Slice & Memory Helpers -/

private def slice {α : Type*} (L : List α) (a k : ℕ) : List α :=
  (L.drop a).take k

private theorem slice_zero {α : Type*} (L : List α) (a : ℕ) : slice L a 0 = [] := by
  simp [slice]

private theorem slice_eq_cons {α : Type*} (L : List α) {a b : ℕ} (hab : a < b)
    (hb : b ≤ L.length) :
    slice L a (b - a) = L[a]'(by omega) :: slice L (a + 1) (b - (a + 1)) := by
  have ha : a < L.length := by omega
  rw [slice, List.drop_eq_getElem_cons ha, show b - a = (b - (a + 1)) + 1 by omega,
    List.take_succ_cons]
  rfl

private theorem take_append_slice {α : Type*} (L : List α) {a b : ℕ} (hab : a ≤ b) :
    L.take a ++ slice L a (b - a) = L.take b := by
  rw [slice, ← List.take_add, Nat.add_sub_of_le hab]

private theorem slice_append_left {α : Type*} {xs ys : List α} {a k : ℕ}
    (h : a + k ≤ xs.length) : slice (xs ++ ys) a k = slice xs a k := by
  rw [slice, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by simp; omega)]
  rfl

private theorem holdsList_read_key {kb pb : ℕ} {keys L : List ℕ} {mem : ℕ → ℕ}
    (hkeys : Block.HoldsList kb keys mem) (hL : Block.HoldsList pb L mem)
    (hbound : ∀ v ∈ L, v < keys.length) {p : ℕ} (hp : p < L.length) :
    mem (pb + p) = L[p] ∧ L[p] < keys.length ∧ mem (kb + L[p]) = keys.getD L[p] 0 := by
  have hu : L[p] < keys.length := hbound _ (List.getElem_mem hp)
  refine ⟨hL.get p hp, hu, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu]
  exact hkeys.get _ hu

/-! ## Registers (`Fin 18`) and Structured Program -/

namespace Reg

/-- Number of elements `n = keys.length` to sort. -/
abbrev len : Fin 18 := 0
/-- Base address `kb` of the `n`-word key array `keys`. -/
abbrev keyBase : Fin 18 := 1
/-- Base address `pb` of the `n`-word output index permutation `perm`. -/
abbrev permBase : Fin 18 := 2
/-- Base address `bb` of the `n`-word merge scratch buffer. -/
abbrev bufBase : Fin 18 := 3

private abbrev one : Fin 18 := 4
private abbrev step : Fin 18 := 5
private abbrev wRun : Fin 18 := 6
private abbrev lo : Fin 18 := 7
private abbrev mid : Fin 18 := 8
private abbrev hi : Fin 18 := 9
private abbrev pA : Fin 18 := 10
private abbrev pB : Fin 18 := 11
private abbrev outIdx : Fin 18 := 12
private abbrev uA : Fin 18 := 13
private abbrev wA : Fin 18 := 14
private abbrev uB : Fin 18 := 15
private abbrev wB : Fin 18 := 16
private abbrev addr : Fin 18 := 17

end Reg

open Reg

private def copyMap : Fin 7 → Fin 18
  | 0 => bufBase
  | 1 => permBase
  | 2 => len
  | 3 => step
  | 4 => addr
  | 5 => uA
  | 6 => one

private theorem copyMap_injective : Function.Injective copyMap := by decide

private def initPermBody : Code .standard 18 := ram[
  addr ← permBase + step;
  *addr ← step;
  step ← step + one ]

private def mergeElemBody : Code .standard 18 := ram[
  if pA < mid then [
    if pB < hi then [
      addr ← permBase + pA; uA ← *addr;
      addr ← permBase + pB; uB ← *addr;
      addr ← keyBase + uA; wA ← *addr;
      addr ← keyBase + uB; wB ← *addr;
      if wB < wA then [
        addr ← bufBase + outIdx; *addr ← uB; pB ← pB + one
      ] else [
        addr ← bufBase + outIdx; *addr ← uA; pA ← pA + one
      ]
    ] else [
      addr ← permBase + pA; uA ← *addr;
      addr ← bufBase + outIdx; *addr ← uA; pA ← pA + one
    ]
  ] else [
    addr ← permBase + pB; uB ← *addr;
    addr ← bufBase + outIdx; *addr ← uB; pB ← pB + one
  ];
  outIdx ← outIdx + one ]

private def mergePassSetup : Code .standard 18 := ram[
  mid ← lo + wRun;
  if len < mid then [ mid ← len ] else [ mid ← mid ];
  hi ← mid + wRun;
  if len < hi then [ hi ← len ] else [ hi ← hi ];
  pA ← lo;
  pB ← mid;
  outIdx ← lo ]

private def mergePassBody : Code .standard 18 :=
  .seq mergePassSetup (.seq (.loop (.lt outIdx hi) mergeElemBody) (.op (.copy lo hi)))

private def outerPassBody : Code .standard 18 := ram[
  one ← #1;
  lo ← #0;
  while lo < len do [ ⟪mergePassBody⟫ ];
  ⟪ArrayCopy.program.rename copyMap⟫;
  wRun ← wRun + wRun ]

/-- Deterministic bottom-up iterative key-indexed permutation merge sort over `Basis.standard`. -/
def mergeSortPerm : Code .standard 18 := ram[
  one ← #1;
  step ← #0;
  while step < len do [ ⟪initPermBody⟫ ];
  wRun ← #1;
  while wRun < len do [ ⟪outerPassBody⟫ ] ]

/-- `mergeSortPerm` never reads the physical word width. -/
theorem not_readsWidth_mergeSortPerm : ¬ mergeSortPerm.ReadsWidth := by
  decide

/-- `mergeSortPerm` is deterministic (randomness-free). -/
theorem isRandFree_mergeSortPerm : mergeSortPerm.IsRandFree := by
  decide

/-! ## Loop Invariants and Execution Proof -/

/-- Each block of the given width is stable-sorted and contains only indices in the
corresponding original interval. The last block may be shorter than the width. -/
structure StableRuns (keys : List ℕ) (width : ℕ) (indices : List ℕ) : Prop where
  /-- Every block is sorted by key and then by original index. -/
  ordered : ∀ q : ℕ, ((indices.drop (q * width)).take width).Pairwise (StableKeyOrder keys)
  /-- Every index in a block belongs to that block's original interval. -/
  index_bounds : ∀ q a : ℕ, a ∈ (indices.drop (q * width)).take width →
    q * width ≤ a ∧ a < (q + 1) * width

/-- The completed prefix of a pass permutes the same prefix of the source and has
stable-sorted, range-bounded blocks at the new width. -/
structure StableMergePrefix (keys source : List ℕ) (width written : ℕ)
    (output : List ℕ) : Prop where
  /-- The output occupies exactly the written prefix. -/
  length_eq : output.length = written
  /-- The output contains exactly the indices of the written part of the source. -/
  perm : output.Perm (source.take written)
  /-- The written blocks have the new width. -/
  runs : StableRuns keys width output

private structure OuterInv (keys : List ℕ) (pb bb : ℕ) (x_mem : ℕ → ℕ) (y : Data 18) : Prop where
  mod : Modifies ((Block.mk pb keys.length).footprint ∪ (Block.mk bb keys.length).footprint)
    x_mem y.mem
  state :
    ∃ (pass : ℕ) (L : List ℕ),
      pass ≤ Nat.clog 2 keys.length ∧
      y.regs wRun = 2 ^ pass ∧
      Block.HoldsList pb L y.mem ∧
      L.Perm (List.range keys.length) ∧
      StableRuns keys (2 ^ pass) L

private structure MidInv (keys L : List ℕ) (bb W : ℕ)
    (y_mem : ℕ → ℕ) (u : Data 18) : Prop where
  lo_le : u.regs lo ≤ keys.length
  lo_div : u.regs lo < keys.length → ∃ p : ℕ, u.regs lo = p * (2 * W)
  mod : Modifies (Block.mk bb keys.length).footprint y_mem u.mem
  state :
    ∃ acc : List ℕ,
      Block.HoldsList bb acc u.mem ∧ StableMergePrefix keys L (2 * W) (u.regs lo) acc

private structure InInv (keys L : List ℕ) (bb lo_v mid_v hi_v : ℕ)
    (u_mem : ℕ → ℕ) (idx_v : ℕ) (v : Data 18) : Prop where
  pA_lo : lo_v ≤ v.regs pA
  pA_hi : v.regs pA ≤ mid_v
  pB_lo : mid_v ≤ v.regs pB
  pB_hi : v.regs pB ≤ hi_v
  idx_lo : lo_v ≤ idx_v
  rem_sum : (mid_v - v.regs pA) + (hi_v - v.regs pB) = hi_v - idx_v
  mod : Modifies (Block.mk (bb + lo_v) (hi_v - lo_v)).footprint u_mem v.mem
  state :
    ∃ pref : List ℕ,
      pref.length = idx_v - lo_v ∧
      Block.HoldsList (bb + lo_v) pref v.mem ∧
      pref ++ List.merge (slice L (v.regs pA) (mid_v - v.regs pA))
          (slice L (v.regs pB) (hi_v - v.regs pB))
          (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0)) =
        List.merge (slice L lo_v (mid_v - lo_v)) (slice L mid_v (hi_v - mid_v))
          (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0))

private theorem mergeElemBody_exec {w kb pb bb lo_v mid_v hi_v : ℕ}
    (keys L : List ℕ) (u_mem : ℕ → ℕ)
    (hL_len : L.length = keys.length)
    (hL_bound : ∀ v ∈ L, v < keys.length)
    (hhi_le : hi_v ≤ keys.length)
    (hdisj1 : kb + keys.length ≤ pb) (hdisj2 : pb + keys.length ≤ bb)
    (hfit : Fits w (bb + 2 * keys.length + 1))
    (hu_keys : Block.HoldsList kb keys u_mem)
    (hu_L : Block.HoldsList pb L u_mem)
    (v : Data 18)
    (hvo : v.regs one = 1) (hvkb : v.regs keyBase = kb)
    (hvpb : v.regs permBase = pb) (hvbb : v.regs bufBase = bb)
    (hvmid : v.regs mid = mid_v) (hvhi : v.regs hi = hi_v)
    {k : ℕ} (hk : v.regs outIdx = k)
    (hv : InInv keys L bb lo_v mid_v hi_v u_mem k v)
    (hlt_in : k < hi_v) :
    WP w mergeElemBody v fun v' t => t ≤ 16 ∧
      v'.regs outIdx = k + 1 ∧
      InInv keys L bb lo_v mid_v hi_v u_mem (k + 1) v' := by
  subst hk
  obtain ⟨hpa1, hpa2, hpb1, hpb2, hidx_lo, hrem_sum, hmod_in, pref, hpref_len, hpref_mem,
    hmerge_inv⟩ := hv
  have hv_keys : Block.HoldsList kb keys v.mem := by ram_keep hu_keys using hmod_in
  have hv_L : Block.HoldsList pb L v.mem := by ram_keep hu_L using hmod_in
  have hstep (elem pa' pb' : ℕ) (v' : Data 18)
      (hbds : lo_v ≤ pa' ∧ pa' ≤ mid_v ∧ mid_v ≤ pb' ∧ pb' ≤ hi_v ∧
        (mid_v - pa') + (hi_v - pb') = hi_v - (v.regs outIdx + 1))
      (hmrg : elem :: List.merge (slice L pa' (mid_v - pa')) (slice L pb' (hi_v - pb'))
          (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0)) =
        List.merge (slice L (v.regs pA) (mid_v - v.regs pA))
          (slice L (v.regs pB) (hi_v - v.regs pB))
          (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0)))
      (hmem : v'.mem = Function.update v.mem (bb + v.regs outIdx) elem)
      (hpA : v'.regs pA = pa') (hpB : v'.regs pB = pb')
      (hout : v'.regs outIdx = v.regs outIdx + 1) :
      v'.regs outIdx = v.regs outIdx + 1 ∧
        InInv keys L bb lo_v mid_v hi_v u_mem (v.regs outIdx + 1) v' :=
    ⟨hout, hpA ▸ hbds.1, hpA ▸ hbds.2.1, hpB ▸ hbds.2.2.1, hpB ▸ hbds.2.2.2.1, by omega,
      by grind,
      by simpa only [hmem, Finset.union_self] using hmod_in.trans
          (Modifies.write_of_owns (base := bb + lo_v) (n := hi_v - lo_v)
            (a := bb + v.regs outIdx) (by omega) elem),
      pref ++ [elem], by simp [hpref_len]; omega,
      by simpa only [hmem, show bb + lo_v + pref.length = bb + v.regs outIdx by omega] using
          hpref_mem.append_one elem,
      by rw [List.append_assoc, List.singleton_append, hpA, hpB, hmrg, hmerge_inv]⟩
  unfold mergeElemBody
  by_cases hcA : v.regs pA < mid_v
  · obtain ⟨hread_uA, _, hread_wA⟩ :=
      holdsList_read_key hv_keys hv_L hL_bound (p := v.regs pA) (by omega)
    have hslA := slice_eq_cons L hcA (by omega)
    by_cases hcB : v.regs pB < hi_v
    · obtain ⟨hread_uB, _, hread_wB⟩ :=
        holdsList_read_key hv_keys hv_L hL_bound (p := v.regs pB) (by omega)
      have hslB := slice_eq_cons L hcB (by omega)
      by_cases hcW : keys.getD L[v.regs pB] 0 < keys.getD L[v.regs pA] 0 <;>
        wram_exec * [hvo, hvkb, hvpb, hvbb, hvmid, hvhi, hcA, hcB,
          hread_uA, hread_uB, hread_wA, hread_wB, hcW]
      · refine hstep L[v.regs pB] (v.regs pA) (v.regs pB + 1) _ (by omega) ?_ ?_ ?_ ?_ ?_
        · simp only [hslA, hslB, List.cons_merge_cons,
            decide_eq_false (by omega : ¬ keys.getD L[v.regs pA] 0 ≤ keys.getD L[v.regs pB] 0),
            Bool.false_eq_true, ↓reduceIte]
        all_goals wram_simp [Data.write_mem]
      · refine hstep L[v.regs pA] (v.regs pA + 1) (v.regs pB) _ (by omega) ?_ ?_ ?_ ?_ ?_
        · simp only [hslA, hslB, List.cons_merge_cons,
            decide_eq_true (by omega : keys.getD L[v.regs pA] 0 ≤ keys.getD L[v.regs pB] 0),
            ↓reduceIte]
        all_goals wram_simp [Data.write_mem]
    · wram_exec * [hvo, hvpb, hvbb, hvmid, hvhi, hcA, hcB, hread_uA]
      refine hstep L[v.regs pA] (v.regs pA + 1) (v.regs pB) _ (by omega) ?_ ?_ ?_ ?_ ?_
      · simp [hslA, show hi_v - v.regs pB = 0 by omega, slice_zero]
      all_goals wram_simp [Data.write_mem]
  · have hread_uB : v.mem (pb + v.regs pB) = L[v.regs pB]'(by omega) := hv_L.get _ (by omega)
    have hslB := slice_eq_cons L (by omega : v.regs pB < hi_v) (by omega)
    wram_exec * [hvo, hvpb, hvbb, hvmid, hcA, hread_uB]
    refine hstep L[v.regs pB] (v.regs pA) (v.regs pB + 1) _ (by omega) ?_ ?_ ?_ ?_ ?_
    · simp [hslB, show mid_v - v.regs pA = 0 by omega, slice_zero]
    all_goals wram_simp [Data.write_mem]

private theorem mergePassSetup_exec {w bb W lo_v mid_v hi_v : ℕ}
    (keys L : List ℕ) (u : Data 18)
    (hW_lt : W < keys.length) (hlo_lt : lo_v < keys.length)
    (hmid_def : mid_v = min keys.length (lo_v + W))
    (hhi_def : hi_v = min keys.length (mid_v + W))
    (hfit : Fits w (bb + 2 * keys.length + 1))
    (hun : u.regs len = keys.length) (huw : u.regs wRun = W) (hlo_def : u.regs lo = lo_v) :
    ∃ u1 : Data 18, ExecWithin w mergePassSetup u u1 11 ∧
      u1.regs mid = mid_v ∧ u1.regs hi = hi_v ∧ u1.regs outIdx = lo_v ∧
      InInv keys L bb lo_v mid_v hi_v u.mem lo_v u1 := by
  have hinv (u1 : Data 18) (hmem : u1.mem = u.mem)
      (hmid : u1.regs mid = mid_v) (hhi : u1.regs hi = hi_v)
      (hpA : u1.regs pA = lo_v) (hpB : u1.regs pB = mid_v) (hout : u1.regs outIdx = lo_v) :
      u1.regs mid = mid_v ∧ u1.regs hi = hi_v ∧ u1.regs outIdx = lo_v ∧
        InInv keys L bb lo_v mid_v hi_v u.mem lo_v u1 :=
    ⟨hmid, hhi, hout, ⟨by omega, by omega, by omega, by omega, le_rfl, by omega,
      hmem ▸ Modifies.refl _ _, [], by simp, Block.holdsList_nil _ _, by simp [hpA, hpB]⟩⟩
  unfold mergePassSetup
  by_cases hm1 : keys.length < lo_v + W
  · have hh2 : keys.length < keys.length + W := by omega
    wram_exec * [hun, huw, hlo_def, hm1, hh2]
    refine hinv _ rfl ?_ ?_ ?_ ?_ ?_ <;> wram_simp [hlo_def, show mid_v = keys.length by omega,
      show hi_v = keys.length by omega]
  · by_cases hh2 : keys.length < lo_v + W + W <;> wram_exec * [hun, huw, hlo_def, hm1, hh2]
    · refine hinv _ rfl ?_ ?_ ?_ ?_ ?_ <;> wram_simp [hlo_def, show mid_v = lo_v + W by omega,
        show hi_v = keys.length by omega]
    · refine hinv _ rfl ?_ ?_ ?_ ?_ ?_ <;> wram_simp [hlo_def, show mid_v = lo_v + W by omega,
        show hi_v = lo_v + W + W by omega]

private theorem mergeRuns_stable {keys L M : List ℕ} {W p lo_v mid_v hi_v : ℕ}
    (hL_len : L.length = keys.length)
    (hlo_eq : lo_v = p * (2 * W))
    (hmid_def : mid_v = min keys.length (lo_v + W))
    (hhi_def : hi_v = min keys.length (mid_v + W))
    (hruns : StableRuns keys W L)
    (hM_eq : M = List.merge (slice L lo_v (mid_v - lo_v)) (slice L mid_v (hi_v - mid_v))
      (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0))) :
    M.Pairwise (StableKeyOrder keys) ∧
      (∀ z ∈ M, p * (2 * W) ≤ z ∧ z < (p + 1) * (2 * W)) := by
  have hslice (a : ℕ) : slice L a (min keys.length (a + W) - a) = slice L a W := by
    rw [slice, slice, show min keys.length (a + W) - a = min W (L.drop a).length by
      simp only [List.length_drop, hL_len]; omega, ← List.take_eq_take_min]
  have hA_eq : slice L lo_v (mid_v - lo_v) = slice L ((2 * p) * W) W := by
    rw [hmid_def, hslice, show (2 * p) * W = lo_v by grind]
  have hB_eq : slice L mid_v (hi_v - mid_v) = slice L ((2 * p + 1) * W) W := by
    by_cases hm_lt : lo_v + W < keys.length
    · rw [hhi_def, show mid_v = (2 * p + 1) * W by grind, hslice]
    · rw [show hi_v - mid_v = 0 by omega, slice_zero, slice,
        List.drop_eq_nil_of_le (by grind), List.take_nil]
  subst hM_eq
  rw [hA_eq, hB_eq]
  refine ⟨pairwise_stableKeyOrder_merge (hruns.ordered _) (hruns.ordered _) fun a ha b hb => ?_,
    fun z hz => ?_⟩
  · grind [hruns.index_bounds (2 * p) a ha, hruns.index_bounds (2 * p + 1) b hb]
  · rcases List.mem_append.mp ((List.merge_perm_append _).subset hz) with h | h
    · grind [hruns.index_bounds (2 * p) z h]
    · grind [hruns.index_bounds (2 * p + 1) z h]

/-- The initial list of original indices has stable runs of width one. -/
theorem stableRuns_range (keys : List ℕ) : StableRuns keys 1 (List.range keys.length) := by
  refine ⟨fun q => ?_, fun q a ha => ?_⟩
  · have hlen : (((List.range keys.length).drop (q * 1)).take 1).length ≤ 1 := by
      simp only [List.length_take]; exact Nat.min_le_left ..
    rcases h : ((List.range keys.length).drop (q * 1)).take 1 with _ | ⟨_, _ | ⟨_, _⟩⟩
    · exact .nil
    · exact List.pairwise_singleton _ _
    · rw [h] at hlen; simp at hlen
  · rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
    simp only [List.length_take, List.length_drop, List.length_range, Nat.mul_one,
      List.getElem_take, List.getElem_drop, List.getElem_range] at hi ⊢
    omega

/-- A merge pass starts with an empty written prefix. -/
theorem stableMergePrefix_empty (keys source : List ℕ) (width : ℕ) :
    StableMergePrefix keys source width 0 [] :=
  ⟨rfl, by simp, ⟨fun _ => by simp, fun _ _ ha => by simp at ha⟩⟩

/-- Appending the merge of the two adjacent source blocks advances the output prefix.
The target block has twice the width and remains stable-sorted and range-bounded. -/
theorem stableMergePrefix_step {keys source output merged : List ℕ} {width p lo mid hi : ℕ}
    (hlen : source.length = keys.length)
    (hs : StableRuns keys width source)
    (ho : StableMergePrefix keys source (2 * width) lo output)
    (hlo : lo = p * (2 * width))
    (hmid : mid = min keys.length (lo + width))
    (hhi : hi = min keys.length (mid + width))
    (hm : merged = ((source.drop lo).take (mid - lo)).merge
      ((source.drop mid).take (hi - mid)) (fun a b => decide (keys.getD a 0 ≤ keys.getD b 0))) :
    StableMergePrefix keys source (2 * width) hi (output ++ merged) := by
  have hlo_le : lo ≤ keys.length := by
    have := ho.perm.length_eq; simp only [ho.length_eq, List.length_take, hlen] at this; omega
  have hmPerm : merged.Perm (slice source lo (mid - lo) ++ slice source mid (hi - mid)) :=
    hm ▸ List.merge_perm_append _
  have hM_len : merged.length = hi - lo := by
    have := hmPerm.length_eq
    simp only [List.length_append, slice, List.length_take, List.length_drop, hlen] at this; omega
  obtain ⟨hmOrder, hmRange⟩ := mergeRuns_stable hlen hlo hmid hhi hs hm
  have hblock (q : ℕ) :
      slice (output ++ merged) (q * (2 * width)) (2 * width) =
        slice output (q * (2 * width)) (2 * width) ∨
      (q = p ∧ slice (output ++ merged) (q * (2 * width)) (2 * width) = merged) ∨
      slice (output ++ merged) (q * (2 * width)) (2 * width) = [] := by
    rcases lt_trichotomy q p with hqp | rfl | hpq
    · exact .inl (slice_append_left (by rw [ho.length_eq, hlo]; stride_omega))
    · exact .inr (.inl ⟨rfl, by rw [slice, hlo.symm.trans ho.length_eq.symm, List.drop_left' rfl,
        List.take_of_length_le (by omega)]⟩)
    · exact .inr (.inr (by rw [slice, List.drop_eq_nil_of_le
        (by simp only [List.length_append, ho.length_eq, hlo]; stride_omega), List.take_nil]))
  refine ⟨by simp only [List.length_append, ho.length_eq, hM_len]; omega, ?_,
    ⟨fun q => ?_, fun q a ha => ?_⟩⟩
  · exact (by rw [← List.append_assoc, take_append_slice source (by omega),
      take_append_slice source (by omega)] :
      source.take lo ++ (slice source lo (mid - lo) ++ slice source mid (hi - mid)) =
        source.take hi) ▸
      ho.perm.append hmPerm
  · change (slice (output ++ merged) (q * (2 * width)) (2 * width)).Pairwise _
    rcases hblock q with h | ⟨-, h⟩ | h
    · exact h.symm ▸ ho.runs.ordered q
    · exact h.symm ▸ hmOrder
    · exact h.symm ▸ .nil
  · change a ∈ slice (output ++ merged) (q * (2 * width)) (2 * width) at ha
    rcases hblock q with h | ⟨rfl, h⟩ | h
    · exact ho.runs.index_bounds q a (by change a ∈ slice output _ _; rwa [← h])
    · exact hmRange a (h ▸ ha)
    · simp [h] at ha

/-- When the run width covers the full input, its indices are stable-sorted. -/
theorem StableRuns.finish {keys indices : List ℕ} {width : ℕ}
    (h : StableRuns keys width indices) (hlen : indices.length ≤ width) :
    indices.Pairwise (StableKeyOrder keys) := by
  simpa only [Nat.zero_mul, List.drop_zero, List.take_of_length_le hlen] using h.ordered 0

/-- A completed pass whose width covers the full input returns a stable permutation. -/
theorem StableMergePrefix.finish {keys source output : List ℕ} {width : ℕ}
    (h : StableMergePrefix keys source width source.length output)
    (hlen : source.length ≤ width) : output.Perm source ∧ output.Pairwise (StableKeyOrder keys) :=
  ⟨by simpa only [List.take_length] using h.perm, h.runs.finish (h.length_eq ▸ hlen)⟩

private theorem mergePassBody_exec {w kb pb bb W : ℕ}
    (keys L : List ℕ) (y_mem : ℕ → ℕ)
    (hL_len : L.length = keys.length)
    (hL_bound : ∀ v ∈ L, v < keys.length)
    (hruns : StableRuns keys W L) (hW_pos : 0 < W) (hW_lt : W < keys.length)
    (hdisj1 : kb + keys.length ≤ pb) (hdisj2 : pb + keys.length ≤ bb)
    (hfit : Fits w (bb + 2 * keys.length + 1))
    (u : Data 18)
    (huo : u.regs one = 1) (hun : u.regs len = keys.length)
    (hukb : u.regs keyBase = kb) (hupb : u.regs permBase = pb)
    (hubb : u.regs bufBase = bb) (huw : u.regs wRun = W)
    (hu_keys : Block.HoldsList kb keys u.mem)
    (hu_L : Block.HoldsList pb L u.mem)
    (hu : MidInv keys L bb W y_mem u)
    (hlo_lt : u.regs lo < keys.length) :
    WP w mergePassBody u fun u' t =>
      MidInv keys L bb W y_mem u' ∧
      t + 2 + 34 * (keys.length - u'.regs lo) ≤ 34 * (keys.length - u.regs lo) := by
  obtain ⟨hulo_le, hulo_div, hmodM_u, acc, hacc_mem, hacc⟩ := hu
  let lo_v := u.regs lo
  have hacc_len : acc.length = lo_v := hacc.length_eq
  obtain ⟨p, hlo_eq⟩ := hulo_div hlo_lt
  let mid_v := min keys.length (lo_v + W)
  let hi_v := min keys.length (mid_v + W)
  unfold mergePassBody
  wram_call (mergePassSetup_exec (mid_v := mid_v) (hi_v := hi_v) keys L u hW_lt hlo_lt rfl rfl
    hfit hun huw rfl) framed with v₁ m₁ ⟨hmid1, hhi1, hout1, hP1⟩
  wram_loop_count (InInv keys L bb lo_v mid_v hi_v u.mem) limit hi_v cost 16 [hhi1, hout1]
  · intro k hlt v₂ m₂ hk_eq hIk
    exact mergeElemBody_exec keys L u.mem hL_len hL_bound (by omega) hdisj1 hdisj2 hfit
      hu_keys hu_L _ (by wram_simp [huo]) (by wram_simp [hukb]) (by wram_simp [hupb])
      (by wram_simp [hubb]) (by wram_simp [hmid1]) (by wram_simp [hhi1])
      (by wram_simp [hk_eq]) hIk hlt
  · intro v₂ m₂ _ ⟨_, hpa2, _, hpb2, _, hrem_end, hmod_u2, M, _, hM_mem, hM_eq⟩
    wram_simp at hpa2 hpb2 hrem_end hM_eq hmod_u2 hM_mem
    rw [show v₂ pA = mid_v by omega, show v₂ pB = hi_v by omega, Nat.sub_self, Nat.sub_self,
      slice_zero, slice_zero, List.nil_merge, List.append_nil] at hM_eq
    have hprefix := stableMergePrefix_step hL_len hruns hacc hlo_eq rfl rfl hM_eq
    wram_exec * [hhi1]
    refine ⟨⟨by wram_simp; omega, fun hlt_hi => ⟨p + 1, ?_⟩, ?_, acc ++ M, ?_,
      by wram_simp; exact hprefix⟩, by wram_simp [hout1]; omega⟩
    · wram_simp at hlt_hi ⊢
      grind
    · wram_simp
      exact Modifies.block_iff.mpr fun a ha =>
        (Modifies.block_iff.mp hmod_u2 a (by dsimp only at ha ⊢; omega)).trans
          (Modifies.block_iff.mp hmodM_u a ha)
    · have hprev : Block.HoldsList bb acc m₂ := by ram_keep hacc_mem using hmod_u2
      simpa only [Data.set_mem, Data.havoc_mem] using hprev.append (hacc_len ▸ hM_mem)

/-- **`O(n log n)` Word-RAM Stable Key-Indexed Permutation Merge Sort**: given `keys : List ℕ` at
`kb` and disjoint `n`-word output and scratch blocks at `pb` and `bb` (`kb + n ≤ pb` and
`pb + n ≤ bb`), `mergeSortPerm` halts within `52 * n * Nat.clog 2 n + 5 * n + 7` instructions,
modifying only the `n`-word blocks at `pb` and `bb`, and writes a permutation `perm` of
`List.range n` at `pb` sorted under both `StableKeyOrder keys` and
`fun a b => keys.getD a 0 ≤ keys.getD b 0`. -/
theorem mergeSortPerm_exec {w kb pb bb : ℕ} (keys : List ℕ) (x : Data 18)
    (hn : x.regs len = keys.length)
    (hkb : x.regs keyBase = kb) (hpb : x.regs permBase = pb) (hbb : x.regs bufBase = bb)
    (hkeys : Block.HoldsList kb keys x.mem)
    (hdisj1 : kb + keys.length ≤ pb) (hdisj2 : pb + keys.length ≤ bb)
    (hfit : Fits w (bb + 2 * keys.length + 1)) :
    ∃ y : Data 18, ExecWithin w mergeSortPerm x y
        (52 * keys.length * Nat.clog 2 keys.length + 5 * keys.length + 7) ∧
      ∃ perm : List ℕ,
        Modifies ((Block.mk pb keys.length).footprint ∪ (Block.mk bb keys.length).footprint)
          x.mem y.mem ∧
        Block.HoldsList pb perm y.mem ∧
        perm.Perm (List.range keys.length) ∧
        perm.Pairwise (StableKeyOrder keys) ∧
        perm.Pairwise (fun a b => keys.getD a 0 ≤ keys.getD b 0) ∧
        y.regs len = keys.length ∧
        y.regs keyBase = kb ∧ y.regs permBase = pb ∧ y.regs bufBase = bb := by
  wram_exec * [mergeSortPerm]
  wram_loop_count (fun s y => Modifies (Block.mk pb keys.length).footprint x.mem y.mem ∧
      Block.HoldsList pb (List.range s) y.mem) limit keys.length cost 3 [hn, List.range_zero]
  · exact ⟨Modifies.refl _ _, Block.holdsList_nil _ _⟩
  · intro s hlt v m hs_eq ⟨hmod, hpre⟩
    wram_exec * [initPermBody, hpb, hs_eq]
    exact ⟨by wram_simp,
      by wram_simp [Data.write_mem]; simpa only [Finset.union_self] using
          hmod.trans (Modifies.write_of_owns (base := pb) (n := keys.length)
            (a := pb + s) (by omega) s),
      by wram_simp [Data.write_mem]; simpa only [List.range_succ, List.length_range] using
          hpre.append_one s⟩
  · intro vI mI _ ⟨hmodI, hpreI⟩
    wram_exec *
    wram_loop_invariant (OuterInv keys pb bb x.mem) measure
      (fun y => Nat.clog 2 keys.length - Nat.log 2 (y.regs wRun)) cost (41 * keys.length + 9) [hn]
    · exact ⟨by wram_simp; exact hmodI.mono Finset.subset_union_left, 0, List.range keys.length,
        Nat.zero_le _, by wram_simp; rfl, by wram_simp [hpreI], .refl _, stableRuns_range keys⟩
    · intro vO mO ⟨hmodO, pass, L, hpass_le, hwrun, hL_hold, hL_perm, hRuns⟩ hc
      wram_simp at hmodO hwrun hL_hold
      have hL_len : L.length = keys.length := by simpa using hL_perm.length_eq
      have hpass_lt : pass < Nat.clog 2 keys.length :=
        (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
      have hy_keys : Block.HoldsList kb keys mO := hkeys.frame fun a ha _ =>
        hmodO a (by simp only [Finset.mem_union, Block.mem_footprint, Block.Owns]; omega)
      wram_exec * [outerPassBody]
      let midPot (u : Data 18) : ℕ := 34 * (keys.length - u.regs lo)
      wram_loop_potential (MidInv keys L bb (2 ^ pass) mO) potential midPot [hn]
      · exact ⟨by wram_simp; omega, fun _ => ⟨0, by wram_simp; simp⟩, by wram_simp [Modifies.refl],
          [], Block.holdsList_nil _ _, by wram_simp; exact stableMergePrefix_empty keys L _⟩
      · intro vM mM hIM hcu
        exact mergePassBody_exec keys L mO hL_len
          (fun v hv => List.mem_range.mp (hL_perm.subset hv))
          hRuns (Nat.two_pow_pos pass) (by omega) hdisj1 hdisj2 hfit _
          (by wram_simp) (by wram_simp [hn]) (by wram_simp [hkb]) (by wram_simp [hpb])
          (by wram_simp [hbb]) (by wram_simp [hwrun]) (by ram_keep hy_keys using hIM.mod)
          (by ram_keep hL_hold using hIM.mod) hIM (by wram_simp [hcu])
      · intro vM mM ⟨hulo_le, _, hmodM_end, L', hL'_mem, hfull⟩ hstopM
        wram_simp at hulo_le hmodM_end hL'_mem hfull
        rw [show vM lo = keys.length by omega] at hfull
        wram_call @ArrayCopy.exec_of_separated_or_eq renamed copyMap_injective
          [(by fits : Fits w 1), hbb, hpb, hn, (by fits : Fits w (bb + keys.length)),
            (by fits : Fits w (pb + keys.length)),
            (Or.inr (Or.inl hdisj2) : bb + keys.length ≤ pb ∨ pb + keys.length ≤ bb ∨ bb = pb)]
          with uC ⟨⟨huCm, _, _, _⟩, hout_cp⟩
        wram_simp [copyMap, ArrayCopy.src, ArrayCopy.dst, ArrayCopy.len, hbb, hpb, hn] at huCm
        have huCw : uC.regs wRun = 2 ^ pass :=
          (hout_cp wRun (by decide)).trans (by wram_simp [hwrun])
        wram_exec * [huCw, midPot]
        have hpow_succ : 2 ^ pass + 2 ^ pass = 2 ^ (pass + 1) := by grind [Nat.pow_succ]
        refine ⟨⟨fun a ha => ?_, pass + 1, L', by omega, by wram_simp [hpow_succ], ?_,
          List.Perm.trans (by simpa only [← hL_len, List.take_length] using hfull.perm) hL_perm,
          by simpa only [← hpow_succ, ← two_mul] using hfull.runs⟩,
          by wram_simp [hpow_succ, hwrun, Nat.log_pow Nat.one_lt_two]; omega⟩
        · have hnot := by
            simpa only [Finset.mem_union, Block.mem_footprint, Block.Owns, not_or] using ha
          simpa only [Data.set_mem, huCm,
            ArrayCopy.copyPrefix_outside (dst := pb) (k := keys.length) (a := a) (by omega)] using
            (Modifies.block_iff.mp hmodM_end a (by dsimp only; omega)).trans (hmodO a ha)
        · intro i
          simpa only [Block.read, Data.set_mem, huCm,
            ArrayCopy.copyPrefix_read
              (show i.val < keys.length from hfull.length_eq ▸ i.isLt)] using
            hL'_mem i
    · intro vF mF ⟨hmodF, pass, perm, _, hwrunF, hperm_hold, hperm_range, hruns⟩ hstopF
      wram_simp at hmodF hwrunF hperm_hold
      have hperm_stable := hruns.finish (by grind [hperm_range.length_eq])
      refine ⟨?_, perm, hmodF, hperm_hold, hperm_range, hperm_stable,
        hperm_stable.imp StableKeyOrder.le, hkb, hpb, hbb⟩
      simp only [Nat.log_one_right, Nat.sub_zero]
      rcases eq_or_ne keys.length 0 with h0 | hpos
      · simp [h0]
      · grind [Nat.mul_le_mul_left (Nat.clog 2 keys.length)
          (show 41 * keys.length + 9 + 2 ≤ 52 * keys.length by omega)]

end Cslib.Algorithms.WordRAM.MergeSort
