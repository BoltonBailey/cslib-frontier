/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Data.List.GetD

/-!
# Huffman Tree and Codeword-Length Construction on the Word RAM

This module implements van Leeuwen's two-queue Huffman construction ([VanLeeuwen1976]) and
unsorted Huffman coding ([Huffman1952]; [CLRS2009], Section 16.3) as deterministic structured and
compiled programs over `Cslib.WordRAM.Basis.standard`, charging every array load, store, address
calculation, weight addition, comparison, loop test, and final `halt`:

1. **Linear-time `O(n)` construction from pre-sorted weights (`fromSortedCode`,
   `fromSortedProgram`)**: given `n = ws.length` nondecreasing symbol weights `ws : List ℕ` in
   standard Word-RAM input layout (`State.init ws`), runs `n - 1` iterations of van Leeuwen's
   two-queue merge pass directly over the input leaf slice and an internal-node FIFO array, records
   explicit left/right child arrays in memory, propagates root-to-leaf depths in a single reverse
   pass of `n - 1` iterations, and halts within `57 * n + 24` instructions outputting the exact
   per-symbol Huffman codeword-length list via `ExecutesList` whenever `Fits w (6 * n + 2)` and
   `Fits w ws.sum`.
2. **`O(n log n)` construction from arbitrary unsorted weights (`huffmanCode`,
   `huffmanProgram`)**: sorts an index permutation `[0, …, n - 1]` by nondecreasing input weight
   using `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`, gathers the sorted weight array,
   invokes the shared two-queue subroutine, and scatters the resulting leaf depths back to the
   original symbol indices within `52 * n * Nat.clog 2 n + 82 * n + 47` instructions whenever
   `Fits w (10 * n + 3)` and `Fits w ws.sum`.

## Main definitions

* `Cslib.Algorithms.WordRAM.Huffman.symWeight`: symbol weight lookup `i ↦ ws[i]` on `Fin ws.length`.
* `Cslib.Algorithms.WordRAM.Huffman.Reg.out`: output register (`Fin 23`) holding the returned
  length-prefixed codeword-length array address.
* `Cslib.Algorithms.WordRAM.Huffman.fromSortedCode`,
  `Cslib.Algorithms.WordRAM.Huffman.fromSortedProgram`: `O(n)` Word-RAM Huffman construction from
  pre-sorted weights.
* `Cslib.Algorithms.WordRAM.Huffman.huffmanCode`,
  `Cslib.Algorithms.WordRAM.Huffman.huffmanProgram`: `O(n log n)` Word-RAM Huffman construction
  from arbitrary unsorted weights.

## Main results

* `Cslib.Algorithms.WordRAM.Huffman.fromSortedCode_exec`,
  `Cslib.Algorithms.WordRAM.Huffman.fromSortedProgram_spec`: `57 * n + 23` structured /
  `57 * n + 24` compiled Word-RAM instruction bounds, input-slice preservation, `ExecutesList`
  codeword-length output, `IsHuffmanBuild` certificate (covering full-tree and `IsPrefixFree`
  optimality for all `n ≥ 1`, with the degenerate `n = 1` case producing `lens = [0]` and
  `CodeTree.leaf 0`), and uniquely decodable feasibility (`IsUniquelyDecodable T.codewordSet`) and
  optimality for `2 ≤ n` on pre-sorted weights at word widths fitting `6 * n + 2` and `ws.sum`.
* `Cslib.Algorithms.WordRAM.Huffman.huffmanCode_exec`,
  `Cslib.Algorithms.WordRAM.Huffman.huffmanProgram_spec`: `52 * n * Nat.clog 2 n + 82 * n + 46`
  structured / `+ 47` compiled Word-RAM instruction bounds, input-slice preservation,
  `ExecutesList` codeword-length output, `IsHuffmanBuild` certificate (with the same `n = 1`,
  `lens = [0]` degeneracy), and uniquely decodable feasibility and optimality for `2 ≤ n` on
  arbitrary weights at word widths fitting `10 * n + 3` and `ws.sum`.

## References

* [VanLeeuwen1976] Jan van Leeuwen, *On the Construction of Huffman Trees*, ICALP 1976, pp. 382–410.
* [Huffman1952] David A. Huffman, *A Method for the Construction of Minimum-Redundancy Codes*, 1952.
* [CLRS2009] Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms* (3rd ed.), Section 16.3, 2009.
-/

public section

namespace Cslib.Algorithms.WordRAM.Huffman

open Cslib.WordRAM
open Cslib.Algorithms.Lean.Huffman

/-- Weight of symbol `i : Fin ws.length` in weight list `ws`. -/
@[expose] def symWeight (ws : List ℕ) (i : Fin ws.length) : ℕ := ws[i]

/-! ## Private Arithmetic and Optimality Helpers -/

private theorem map_range_sub_eq_cons {α : Type*} (f : ℕ → α) {i n : ℕ} (hi : i < n) :
    (List.range (n - i)).map (fun d => f (i + d)) =
      f i :: (List.range (n - (i + 1))).map (fun d => f (i + 1 + d)) := by
  rw [show n - i = (n - (i + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  exact congrArg (f i :: ·) (List.map_congr_left fun d _ => congrArg f (by omega))

private theorem ud_opt_of_huffmanBuild {ws : List ℕ} {T : CodeTree (Fin ws.length)}
    (hbuild : IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T)
    (h2 : 2 ≤ ws.length) :
    InformationTheory.IsUniquelyDecodable T.codewordSet ∧
    ∀ code : Fin ws.length → List Bool,
      Set.InjOn code {a | a ∈ List.finRange ws.length} →
      InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ List.finRange ws.length}) →
      T.weightedPathLength (symWeight ws) ≤
        ((List.finRange ws.length).map fun a => (code a).length * symWeight ws a).sum :=
  ⟨T.isUniquelyDecodable_codewordSet_iff.mpr
      (hbuild.leaves_perm.length_eq.symm ▸ by simpa using h2),
    fun _ hinj hud => (hbuild.weightedPathLength_le_of_isUniquelyDecodable
      (by simpa using h2) (List.nodup_finRange _) (fun _ _ => Nat.zero_le _) hinj hud).2⟩

/-! ## Register File (`Fin 23`) -/

namespace Reg

private abbrev zero : Fin 23 := 0
private abbrev one : Fin 23 := 1
private abbrev len : Fin 23 := 2
private abbrev wtBase : Fin 23 := 3
private abbrev workBase : Fin 23 := 4
private abbrev keyBase : Fin 23 := 5
private abbrev permBase : Fin 23 := 6
private abbrev bufBase : Fin 23 := 7
private abbrev finalOut : Fin 23 := 8
/-- Output register holding the base address of the length-prefixed codeword-length list. -/
abbrev out : Fin 23 := 9
private abbrev nSub1 : Fin 23 := 10
private abbrev i1 : Fin 23 := 11
private abbrev h2 : Fin 23 := 12
private abbrev step : Fin 23 := 13
private abbrev uA : Fin 23 := 14
private abbrev wA : Fin 23 := 15
private abbrev uB : Fin 23 := 16
private abbrev wB : Fin 23 := 17
private abbrev addr : Fin 23 := 18
private abbrev tmp1 : Fin 23 := 19
private abbrev tmp2 : Fin 23 := 20
private abbrev tmp3 : Fin 23 := 21

end Reg

open Reg

private def sortMap (r : Fin 18) : Fin 23 :=
  if r.val = 0 then len
  else if r.val = 1 then keyBase
  else if r.val = 2 then permBase
  else if r.val = 3 then bufBase
  else ⟨r.val + 5, by omega⟩

private theorem sortMap_injective : Function.Injective sortMap := by decide

/-! ## Two-Queue Huffman Core (`O(n)` on pre-sorted weights) -/

private def popOne : Code .standard 23 := ram[
  if i1 < len then [
    if h2 < step then [
      addr ← wtBase + i1; tmp1 ← *addr;
      addr ← workBase + h2; tmp2 ← *addr;
      if tmp2 < tmp1 then [
        uB ← len + h2; wB ← tmp2; h2 ← h2 + one
      ] else [
        uB ← i1; wB ← tmp1; i1 ← i1 + one
      ]
    ] else [
      addr ← wtBase + i1; tmp1 ← *addr;
      uB ← i1; wB ← tmp1; i1 ← i1 + one
    ]
  ] else [
    addr ← workBase + h2; tmp2 ← *addr;
    uB ← len + h2; wB ← tmp2; h2 ← h2 + one
  ] ]

private def mergeTail : Code .standard 23 := ram[
  tmp1 ← wA + wB;
  addr ← workBase + step; *addr ← tmp1;
  tmp2 ← workBase + len; addr ← tmp2 + step; *addr ← uA;
  tmp2 ← tmp2 + len; addr ← tmp2 + step; *addr ← uB;
  step ← step + one ]

private def mergePopTwo : Code .standard 23 :=
  .seq popOne (.seq (.op (.copy uA uB)) (.seq (.op (.copy wA wB)) popOne))

private def mergeBody : Code .standard 23 :=
  .seq mergePopTwo mergeTail

private def depthBody : Code .standard 23 := ram[
  tmp1 ← nSub1 - one;
  uA ← tmp1 - step;
  uB ← len + uA;
  tmp2 ← out + one;
  addr ← tmp2 + uB; tmp3 ← *addr;
  tmp3 ← tmp3 + one;
  tmp1 ← workBase + len;
  addr ← tmp1 + uA; wA ← *addr;
  tmp1 ← tmp1 + len;
  addr ← tmp1 + uA; wB ← *addr;
  addr ← tmp2 + wA; *addr ← tmp3;
  addr ← tmp2 + wB; *addr ← tmp3;
  step ← step + one ]

private def twoQueueCore : Code .standard 23 := ram[
  if zero < len then [
    nSub1 ← len - one;
    i1 ← #0;
    h2 ← #0;
    step ← #0;
    while step < nSub1 do [ ⟪mergeBody⟫ ];
    tmp1 ← len + len;
    tmp1 ← tmp1 + len;
    out ← workBase + tmp1;
    *out ← len;
    tmp2 ← out + one;
    tmp3 ← nSub1 + nSub1;
    addr ← tmp2 + tmp3;
    *addr ← zero;
    step ← #0;
    while step < nSub1 do [ ⟪depthBody⟫ ]
  ] else [
    out ← workBase;
    *out ← zero
  ] ]

private def Avail (n i₁ h₂ s u : ℕ) : Prop :=
  (i₁ ≤ u ∧ u < n) ∨ (n + h₂ ≤ u ∧ u < n + s)

private def mkQ1 {n : ℕ} (hn : 0 < n) (sws : List ℕ) (trees : List (CodeTree (Fin n))) (i₁ : ℕ) :
    List (WeightedTree (Fin n) ℕ) :=
  (List.range (n - i₁)).map fun d =>
    ⟨trees.getD (i₁ + d) (.leaf ⟨0, hn⟩), sws.getD (i₁ + d) 0⟩

private def mkQ2 {n : ℕ} (hn : 0 < n) (trees : List (CodeTree (Fin n))) (mem : ℕ → ℕ)
    (wb h₂ s : ℕ) : List (WeightedTree (Fin n) ℕ) :=
  (List.range (s - h₂)).map fun d =>
    ⟨trees.getD (n + (h₂ + d)) (.leaf ⟨0, hn⟩), mem (wb + (h₂ + d))⟩

private theorem mkQ1_eq_nil {n : ℕ} (hn : 0 < n) (sws : List ℕ)
    (trees : List (CodeTree (Fin n))) {i₁ : ℕ} (hi : n ≤ i₁) :
    mkQ1 hn sws trees i₁ = [] := by
  simp [mkQ1, Nat.sub_eq_zero_of_le hi]

private theorem mkQ1_eq_cons {n : ℕ} (hn : 0 < n) (sws : List ℕ)
    (trees : List (CodeTree (Fin n))) {i₁ : ℕ} (hi : i₁ < n) :
    mkQ1 hn sws trees i₁ =
      ⟨trees.getD i₁ (.leaf ⟨0, hn⟩), sws.getD i₁ 0⟩ :: mkQ1 hn sws trees (i₁ + 1) :=
  map_range_sub_eq_cons (α := WeightedTree (Fin n) ℕ)
    (fun k => ⟨trees.getD k (.leaf ⟨0, hn⟩), sws.getD k 0⟩) hi

private theorem mkQ2_eq_nil {n : ℕ} (hn : 0 < n) (trees : List (CodeTree (Fin n)))
    (mem : ℕ → ℕ) (wb : ℕ) {h₂ s : ℕ} (hh : s ≤ h₂) :
    mkQ2 hn trees mem wb h₂ s = [] := by
  simp [mkQ2, Nat.sub_eq_zero_of_le hh]

private theorem mkQ2_eq_cons {n : ℕ} (hn : 0 < n) (trees : List (CodeTree (Fin n)))
    (mem : ℕ → ℕ) (wb : ℕ) {h₂ s : ℕ} (hh : h₂ < s) :
    mkQ2 hn trees mem wb h₂ s =
      ⟨trees.getD (n + h₂) (.leaf ⟨0, hn⟩), mem (wb + h₂)⟩ ::
        mkQ2 hn trees mem wb (h₂ + 1) s :=
  map_range_sub_eq_cons (α := WeightedTree (Fin n) ℕ)
    (fun k => ⟨trees.getD (n + k) (.leaf ⟨0, hn⟩), mem (wb + k)⟩) hh

private theorem mkQ1_append_tree {n : ℕ} (hn : 0 < n) (sws : List ℕ)
    (trees : List (CodeTree (Fin n))) (T : CodeTree (Fin n)) (htrees : n ≤ trees.length) (i₁ : ℕ) :
    mkQ1 hn sws (trees ++ [T]) i₁ = mkQ1 hn sws trees i₁ :=
  List.map_congr_left fun d hd => by
    have := List.mem_range.mp hd
    rw [List.getD_append trees [T] _ _ (by omega)]

private theorem mkQ2_snoc {n : ℕ} (hn : 0 < n) (trees : List (CodeTree (Fin n)))
    (T : CodeTree (Fin n)) (mem mem' : ℕ → ℕ) (wb h₂ s wt : ℕ)
    (hlen_t : trees.length = n + s) (h₂_le : h₂ ≤ s)
    (hmem_old : ∀ k < s, mem' (wb + k) = mem (wb + k))
    (hmem_new : mem' (wb + s) = wt) :
    mkQ2 hn (trees ++ [T]) mem' wb h₂ (s + 1) =
      mkQ2 hn trees mem wb h₂ s ++ [⟨T, wt⟩] := by
  rw [mkQ2, show s + 1 - h₂ = (s - h₂) + 1 by omega, List.range_succ, List.map_append,
    List.map_singleton]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun d hd => by
    have := List.mem_range.mp hd
    rw [List.getD_append trees [T] _ _ (by omega), hmem_old (h₂ + d) (by omega)]) ?_
  rw [show h₂ + (s - h₂) = s by omega, ← hlen_t, List.getD_append_cons_length trees [] T, hmem_new]

private def PopOnePost {n : ℕ} (hn_pos : 0 < n) (sws : List ℕ)
    (trees : List (CodeTree (Fin n))) (wb s : ℕ) (x : Data 23)
    (q₂ : FifoQueue (WeightedTree (Fin n) ℕ)) (y : Data 23) : Prop :=
  ∃ q₂' : FifoQueue (WeightedTree (Fin n) ℕ),
    y.mem = x.mem ∧
    y.regs i1 ≤ n ∧ y.regs h2 ≤ s ∧
    (n - y.regs i1) + (s - y.regs h2) + 1 = (n - x.regs i1) + (s - x.regs h2) ∧
    y.regs uB < n + s ∧
    (∀ v, Avail n (y.regs i1) (y.regs h2) s v ↔
      Avail n (x.regs i1) (x.regs h2) s v ∧ v ≠ y.regs uB) ∧
    q₂'.WF ∧
    q₂'.toList = mkQ2 hn_pos trees x.mem wb (y.regs h2) s ∧
    popMin (mkQ1 hn_pos sws trees (x.regs i1)) q₂ =
      some (⟨trees.getD (y.regs uB) (.leaf ⟨0, hn_pos⟩), y.regs wB⟩,
        mkQ1 hn_pos sws trees (y.regs i1), q₂')

private theorem popOne_spec {w n wb wtb s : ℕ} (hn_pos : 0 < n)
    {sws : List ℕ} (hlen : sws.length = n)
    {trees : List (CodeTree (Fin n))}
    (x : Data 23)
    (ho : x.regs one = 1) (hn : x.regs len = n) (hwtb : x.regs wtBase = wtb)
    (hwb : x.regs workBase = wb) (hs : x.regs step = s)
    (hi1_le : x.regs i1 ≤ n) (hh2_le : x.regs h2 ≤ s) (hs_le : s ≤ n)
    (hne : 1 ≤ (n - x.regs i1) + (s - x.regs h2))
    (hsws : Block.HoldsList wtb sws x.mem)
    (hfit_wtb : Fits w (wtb + n)) (hfit_wb : Fits w (wb + 2 * n))
    {q₂ : FifoQueue (WeightedTree (Fin n) ℕ)} (hwf : q₂.WF)
    (hq₂ : q₂.toList = mkQ2 hn_pos trees x.mem wb (x.regs h2) s) :
    ∃ y : Data 23, ExecWithin w popOne x y 11 ∧
      PopOnePost hn_pos sws trees wb s x q₂ y := by
  have hread1 (hi : x.regs i1 < n) : x.mem (wtb + x.regs i1) = sws.getD (x.regs i1) 0 :=
    (hsws.get _ (by omega)).trans (List.getD_eq_getElem _ _ (by omega)).symm
  have hpm := popMin_spec_toList (mkQ1 hn_pos sws trees (x.regs i1)) hwf
  rw [hq₂] at hpm
  wram_exec * [popOne]
  · rename_i hi hh
    rw [mkQ1_eq_cons hn_pos sws trees hi, mkQ2_eq_cons hn_pos trees x.mem wb hh] at hpm
    obtain ⟨q₂', hpop, hwf', hto'⟩ := by
      simpa only [show ¬(sws.getD (x.regs i1) 0 ≤ x.mem (wb + x.regs h2)) by
          rw [← hread1 hi]; omega,
        ↓reduceIte] using hpm
    refine ⟨q₂', rfl, ?_, ?_, ?_, ?_, fun v => ?_, hwf', by wram_simp [hto'],
      by wram_simp [mkQ1_eq_cons hn_pos sws trees hi, hpop]⟩ <;> (wram_simp [Avail]; omega)
  · rename_i hi hh
    rw [mkQ1_eq_cons hn_pos sws trees hi, mkQ2_eq_cons hn_pos trees x.mem wb hh] at hpm
    have hpop := by
      simpa only [show sws.getD (x.regs i1) 0 ≤ x.mem (wb + x.regs h2) by rw [← hread1 hi]; omega,
        ↓reduceIte] using hpm
    refine ⟨q₂, rfl, ?_, ?_, ?_, ?_, fun v => ?_, hwf, by wram_simp [hq₂],
      by wram_simp [hread1 hi, mkQ1_eq_cons hn_pos sws trees hi, hpop]⟩ <;>
        (wram_simp [Avail]; omega)
  · rename_i hi
    rw [mkQ1_eq_cons hn_pos sws trees hi, mkQ2_eq_nil hn_pos trees x.mem wb (by omega)] at hpm
    refine ⟨q₂, rfl, ?_, ?_, ?_, ?_, fun v => ?_, hwf, by wram_simp [hq₂],
      by wram_simp [hread1 hi, mkQ1_eq_cons hn_pos sws trees hi, hpm]⟩ <;>
        (wram_simp [Avail]; omega)
  · have hq1_nil := mkQ1_eq_nil hn_pos sws trees (i₁ := x.regs i1) (by omega)
    rw [hq1_nil, mkQ2_eq_cons hn_pos trees x.mem wb (h₂ := x.regs h2) (by omega)] at hpm
    obtain ⟨q₂', hpop, hwf', hto'⟩ := hpm
    refine ⟨q₂', rfl, ?_, ?_, ?_, ?_, fun v => ?_, hwf', by wram_simp [hto'],
      by wram_simp [hq1_nil, hpop]⟩ <;> (wram_simp [Avail]; omega)

private structure MergeInv (sws : List ℕ) (hn_pos : 0 < sws.length)
    (wb : ℕ) (x_mem : ℕ → ℕ) (s : ℕ) (y : Data 23) : Prop where
  i1_le : y.regs i1 ≤ sws.length
  h2_le : y.regs h2 ≤ s
  pool_sz : (sws.length - y.regs i1) + (s - y.regs h2) = sws.length - s
  mod : Modifies (Block.mk wb (3 * sws.length)).footprint x_mem y.mem
  state :
    ∃ (trees : List (CodeTree (Fin sws.length))) (active : ℕ → ℕ → Prop)
      (q₂ : FifoQueue (WeightedTree (Fin sws.length) ℕ)),
      trees.length = sws.length + s ∧
      (∀ (i : ℕ) (hi : i < sws.length),
        trees.getD i (.leaf ⟨0, hn_pos⟩) = .leaf ⟨i, hi⟩) ∧
      (∀ u, active 0 u ↔ u < sws.length) ∧
      (∀ u, active s u ↔ Avail sws.length (y.regs i1) (y.regs h2) s u) ∧
      (∀ k < s,
        let u_l := y.mem (wb + sws.length + k)
        let u_r := y.mem (wb + 2 * sws.length + k)
        u_l < sws.length + k ∧ u_r < sws.length + k ∧
          trees.getD (sws.length + k) (.leaf ⟨0, hn_pos⟩) =
            .branch (trees.getD u_l (.leaf ⟨0, hn_pos⟩)) (trees.getD u_r (.leaf ⟨0, hn_pos⟩)) ∧
          (∀ v, active (k + 1) v ↔ (active k v ∧ v ≠ u_l ∧ v ≠ u_r) ∨ v = sws.length + k)) ∧
      q₂.WF ∧
      q₂.toList = mkQ2 hn_pos trees y.mem wb (y.regs h2) s ∧
      (((mkQ1 hn_pos sws trees (y.regs i1) ++ q₂.toList).map WeightedTree.wt).sum = sws.sum) ∧
      twoQueueLoop (mkQ1 hn_pos sws trees (y.regs i1)) q₂ =
        huffmanFromSorted (symWeight sws) (List.finRange sws.length)

private structure DepthInv (sws : List ℕ) (hn_pos : 0 < sws.length)
    (wb : ℕ) (x_mem yM_mem : ℕ → ℕ)
    (trees : List (CodeTree (Fin sws.length))) (active : ℕ → ℕ → Prop)
    (T_root : CodeTree (Fin sws.length)) (j : ℕ) (y : Data 23) : Prop where
  mem_out : y.mem (wb + 3 * sws.length) = sws.length
  mem_child : ∀ a, wb + sws.length ≤ a → a < wb + 3 * sws.length → y.mem a = yM_mem a
  mod : Modifies (Block.mk wb (5 * sws.length + 1)).footprint x_mem y.mem
  depths :
    ∀ u, active (sws.length - 1 - j) u →
      y.mem (wb + 3 * sws.length + 1 + u) ≤ j ∧
      (T_root.leaves.Nodup →
        (trees.getD u (.leaf ⟨0, hn_pos⟩)).leaves.Nodup ∧
        ∀ (a : Fin sws.length) (c : List Bool),
          (trees.getD u (.leaf ⟨0, hn_pos⟩)).encodeSym a = some c →
          ∃ cr, T_root.encodeSym a = some cr ∧
            cr.length = y.mem (wb + 3 * sws.length + 1 + u) + c.length)

private theorem popMin_perm {α β : Type} [LinearOrder β]
    {l₁ l₁' : List (WeightedTree α β)}
    {qf qf' : FifoQueue (WeightedTree α β)} {e : WeightedTree α β}
    (hqwf : qf.WF) (hp : popMin l₁ qf = some (e, l₁', qf')) :
    (l₁ ++ qf.toList).Perm (e :: (l₁' ++ qf'.toList)) := by
  have hsp := popMin_spec_toList l₁ hqwf
  rcases l₁ with _ | ⟨x0, xs0⟩ <;> rcases hto : qf.toList with _ | ⟨y0, ys0⟩ <;>
    simp only [hto] at hsp
  · simp [hsp] at hp
  · rcases hsp with ⟨_, hp', _, hto'⟩
    cases hp.symm.trans hp'
    simp [hto']
  · cases hp.symm.trans hsp
    simp [hto]
  · split_ifs at hsp
    · cases hp.symm.trans hsp
      simp [hto]
    · rcases hsp with ⟨_, hp', _, hto'⟩
      cases hp.symm.trans hp'
      exact hto' ▸ List.perm_middle

private theorem popTwo_exec {w wtb wb s : ℕ}
    (sws : List ℕ) (hn_pos : 0 < sws.length)
    (trees : List (CodeTree (Fin sws.length)))
    (y : Data 23)
    (hyo : y.regs one = 1) (hyn : y.regs len = sws.length)
    (hywtb : y.regs wtBase = wtb) (hywb : y.regs workBase = wb)
    (hys : y.regs step = s)
    (hyi1 : y.regs i1 ≤ sws.length) (hyh2 : y.regs h2 ≤ s)
    (hlt : s < sws.length - 1)
    (hpool_sz : (sws.length - y.regs i1) + (s - y.regs h2) = sws.length - s)
    (hy_sws : Block.HoldsList wtb sws y.mem)
    (hfit_wtb : Fits w (wtb + sws.length)) (hfit_wb2 : Fits w (wb + 2 * sws.length))
    {q₂ : FifoQueue (WeightedTree (Fin sws.length) ℕ)} (hwf : q₂.WF)
    (hq₂ : q₂.toList = mkQ2 hn_pos trees y.mem wb (y.regs h2) s) :
    ∃ y₂ : Data 23, ExecWithin w mergePopTwo y y₂ 24 ∧
      ∃ (i1_mid : ℕ) (q₂' q₂'' : FifoQueue (WeightedTree (Fin sws.length) ℕ)),
        y₂.mem = y.mem ∧
        y₂.regs i1 ≤ sws.length ∧ y₂.regs h2 ≤ s ∧
        (sws.length - y₂.regs i1) + (s + 1 - y₂.regs h2) = sws.length - (s + 1) ∧
        y₂.regs uA < sws.length + s ∧ y₂.regs uB < sws.length + s ∧
        (∀ v, Avail sws.length (y₂.regs i1) (y₂.regs h2) s v ↔
          Avail sws.length (y.regs i1) (y.regs h2) s v ∧
            v ≠ y₂.regs uA ∧ v ≠ y₂.regs uB) ∧
        q₂'.WF ∧ q₂''.WF ∧
        q₂''.toList = mkQ2 hn_pos trees y.mem wb (y₂.regs h2) s ∧
        popMin (mkQ1 hn_pos sws trees (y.regs i1)) q₂ =
          some (⟨trees.getD (y₂.regs uA) (.leaf ⟨0, hn_pos⟩), y₂.regs wA⟩,
            mkQ1 hn_pos sws trees i1_mid, q₂') ∧
        popMin (mkQ1 hn_pos sws trees i1_mid) q₂' =
          some (⟨trees.getD (y₂.regs uB) (.leaf ⟨0, hn_pos⟩), y₂.regs wB⟩,
            mkQ1 hn_pos sws trees (y₂.regs i1), q₂'') := by
  refine WP.exists_execWithin ?_
  unfold mergePopTwo
  wram_call (popOne_spec hn_pos rfl y hyo hyn hywtb hywb hys hyi1 hyh2 (by omega) (by omega)
      hy_sws hfit_wtb hfit_wb2 hwf hq₂) framed [PopOnePost] with v₁ m₁
    ⟨q₂', hm₁, hi1_1, hh2_1, hsz1, hua_lt, hav1, hwf1, hq2_1, hpop1⟩
  wram_exec *
  wram_call (popOne_spec (wtb := wtb) (wb := wb) (s := s) (trees := trees) hn_pos rfl ..) framed
      [PopOnePost, hyo, hyn, hywtb, hywb, hys, hi1_1, hh2_1, hm₁, hy_sws, hq2_1] with v₂ m₂
    ⟨q₂'', hm₂, hi1_2, hh2_2, hsz2, hub_lt, hav2, hwf2, hq2_2, hpop2⟩
  exact ⟨v₁ i1, q₂', q₂'', hm₂, hi1_2, hh2_2, by omega, hua_lt, hub_lt,
    fun v => by rw [hav2, hav1]; tauto, hwf1, hwf2, hq2_2, hpop1, hpop2⟩

private theorem mergeBody_exec {w wtb wb s : ℕ}
    (sws : List ℕ) (hn_pos : 0 < sws.length) (x_mem : ℕ → ℕ)
    (hsws : Block.HoldsList wtb sws x_mem)
    (hdisj : wtb + sws.length ≤ wb)
    (hfit_mem : Fits w (wb + 5 * sws.length + 1))
    (hfit_sum : Fits w sws.sum)
    (y : Data 23)
    (hyo : y.regs one = 1) (hyn : y.regs len = sws.length)
    (hywtb : y.regs wtBase = wtb) (hywb : y.regs workBase = wb)
    (hstep : y.regs step = s)
    (hy : MergeInv sws hn_pos wb x_mem s y)
    (hlt : s < sws.length - 1) :
    WP w mergeBody y fun z t =>
      t ≤ 35 ∧ z.regs step = s + 1 ∧ MergeInv sws hn_pos wb x_mem (s + 1) z := by
  obtain ⟨hyi1, hyh2, hpool_sz, hmod, trees, active, q₂, hlen_t, htrees_leaf, hact_0, hact_s,
    hhist, hwf, hq₂, hsum_eq, hloop_eq⟩ := hy
  unfold mergeBody
  wram_call (popTwo_exec sws hn_pos trees y hyo hyn hywtb hywb hstep
      hyi1 hyh2 hlt hpool_sz (by ram_keep hsws using hmod) (by fits) (by fits)
      hwf hq₂) framed with v₂ m₂
    ⟨i1_mid, q₂', q₂'', hm₂, hi1_2, hh2_2, hpool_next, hua_lt, hub_lt, hav_both,
      hwf1, hwf2, hq2_2, hpop1, hpop2⟩
  have hsum_ab :=
    (((popMin_perm hwf hpop1).trans ((popMin_perm hwf1 hpop2).cons _)).map WeightedTree.wt).sum_eq
  simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append] at hsum_ab hsum_eq
  wram_exec * (disch := first | fits | omega) [mergeTail]
  let T_new : CodeTree (Fin sws.length) :=
    .branch (trees.getD (v₂ uA) (.leaf ⟨0, hn_pos⟩)) (trees.getD (v₂ uB) (.leaf ⟨0, hn_pos⟩))
  have hget {j : ℕ} (hj : j < sws.length + s) : (trees ++ [T_new]).getD j (.leaf ⟨0, hn_pos⟩) =
      trees.getD j (.leaf ⟨0, hn_pos⟩) := List.getD_append trees [T_new] _ _ (by omega)
  refine ⟨by wram_simp, by wram_simp [hi1_2], by wram_simp [Nat.le_succ_of_le hh2_2],
    by wram_simp [hpool_next], by mem_frame, trees ++ [T_new],
    (fun k u => if k = s + 1 then Avail sws.length (v₂ i1) (v₂ h2) (s + 1) u else active k u),
    q₂''.enqueue ⟨T_new, v₂ wA + v₂ wB⟩,
    by simp only [List.length_append, List.length_singleton, hlen_t, Nat.add_assoc],
    fun i hi => (hget (by omega)).trans (htrees_leaf i hi),
    fun u => by simp [hact_0], fun u => by wram_simp, ?_, FifoQueue.wf_enqueue _ _, ?_, ?_, ?_⟩
  · intro k hk
    wram_simp [Data.write_mem, hm₂]
    set zM := Function.update (Function.update (Function.update y.mem (wb + s) (v₂ wA + v₂ wB))
      (wb + sws.length + s) (v₂ uA)) (wb + sws.length + sws.length + s) (v₂ uB)
    by_cases hks : k < s
    · have hlc : zM (wb + sws.length + k) = y.mem (wb + sws.length + k) := by mem_frame
      have hrc : zM (wb + 2 * sws.length + k) = y.mem (wb + 2 * sws.length + k) := by mem_frame
      rcases hhist k hks with ⟨hl, hr, hbr, hav_step⟩
      exact ⟨hlc.trans_lt hl, hrc.trans_lt hr,
        by simp only [hlc, hrc, hget (by omega : sws.length + k < sws.length + s),
          hget (by omega : y.mem (wb + sws.length + k) < sws.length + s),
          hget (by omega : y.mem (wb + 2 * sws.length + k) < sws.length + s), hbr],
        fun v => by simpa [show k ≠ s + 1 by omega, hks.ne, hlc, hrc] using hav_step v⟩
    · obtain rfl : k = s := by omega
      have hlc : zM (wb + sws.length + k) = v₂ uA := by update_simp [zM]
      have hrc : zM (wb + 2 * sws.length + k) = v₂ uB := by update_simp [zM]
      exact ⟨hlc.trans_lt hua_lt, hrc.trans_lt hub_lt,
        by simp only [hlc, hrc, show sws.length + k = trees.length from hlen_t.symm,
          List.getD_append_cons_length trees [] T_new, hget hua_lt, hget hub_lt, T_new],
        fun v => by
          have h1 := hav_both v
          simp only [↓reduceIte, show ¬(k = k + 1) by omega, hlc, hrc, hact_s v, Avail] at h1 ⊢
          omega⟩
  · wram_simp [Data.write_mem, hm₂, FifoQueue.toList_enqueue, hq2_2]
    exact (mkQ2_snoc hn_pos trees T_new y.mem _ wb (v₂ h2) s (v₂ wA + v₂ wB) hlen_t hh2_2
      (fun k hk => by mem_frame) (by update_simp)).symm
  · wram_simp [mkQ1_append_tree hn_pos sws trees T_new (by omega), FifoQueue.toList_enqueue,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]; omega
  · wram_simp [mkQ1_append_tree hn_pos sws trees T_new (by omega)]
    rw [← hloop_eq]
    conv_rhs => rw [twoQueueLoop_step]
    simp [hpop1, hpop2, T_new]

private theorem depthBody_exec {w wb j : ℕ}
    (sws : List ℕ) (hn_pos : 0 < sws.length) (x_mem yM_mem : ℕ → ℕ)
    (trees : List (CodeTree (Fin sws.length))) (active : ℕ → ℕ → Prop)
    (T_root : CodeTree (Fin sws.length))
    (hfit_mem : Fits w (wb + 5 * sws.length + 1))
    (hhist : ∀ k < sws.length - 1,
      let u_l := yM_mem (wb + sws.length + k)
      let u_r := yM_mem (wb + 2 * sws.length + k)
      u_l < sws.length + k ∧ u_r < sws.length + k ∧
        trees.getD (sws.length + k) (.leaf ⟨0, hn_pos⟩) =
          .branch (trees.getD u_l (.leaf ⟨0, hn_pos⟩)) (trees.getD u_r (.leaf ⟨0, hn_pos⟩)) ∧
        (∀ v, active (k + 1) v ↔ (active k v ∧ v ≠ u_l ∧ v ≠ u_r) ∨ v = sws.length + k))
    (y : Data 23)
    (hyo : y.regs one = 1) (hyn : y.regs len = sws.length)
    (hywb : y.regs workBase = wb) (hyns : y.regs nSub1 = sws.length - 1)
    (hyout : y.regs out = wb + 3 * sws.length) (hstep : y.regs step = j)
    (hy : DepthInv sws hn_pos wb x_mem yM_mem trees active T_root j y)
    (hlt : j < sws.length - 1) :
    WP w depthBody y fun z t =>
      t ≤ 18 ∧ z.regs step = j + 1 ∧
        DepthInv sws hn_pos wb x_mem yM_mem trees active T_root (j + 1) z := by
  let dfltTree : CodeTree (Fin sws.length) := .leaf ⟨0, hn_pos⟩
  obtain ⟨hym_out, hym_child, hmodD, hdepth_inv⟩ := hy
  let k := sws.length - 2 - j
  rcases hhist k (by omega) with ⟨hl_lt, hr_lt, hbr_k, hav_step⟩
  let u_l := yM_mem (wb + sws.length + k)
  let u_r := yM_mem (wb + 2 * sws.length + k)
  obtain ⟨hd_le, hparent_enc⟩ := hdepth_inv (sws.length + k)
    ((show sws.length - 1 - j = k + 1 by omega).symm ▸ (hav_step (sws.length + k)).mpr (Or.inr rfl))
  let d_val := y.mem (wb + 3 * sws.length + 1 + (sws.length + k))
  have hy_dp :
      y.mem (wb + 3 * sws.length + 1 + (sws.length + (sws.length - 1 - 1 - j))) = d_val := rfl
  have hy_lc' : y.mem (wb + sws.length + (sws.length - 1 - 1 - j)) = u_l :=
    hym_child _ (by omega) (by omega)
  have hy_rc' : y.mem (wb + sws.length + sws.length + (sws.length - 1 - 1 - j)) = u_r :=
    (show wb + sws.length + sws.length + (sws.length - 1 - 1 - j) =
      wb + 2 * sws.length + k by omega) ▸ hym_child _ (by omega) (by omega)
  wram_exec * [depthBody, hy_dp, hy_lc', hy_rc']
  refine ⟨by wram_simp, by mem_frame, fun a ha1 ha2 => by mem_frame, by mem_frame, fun u hu => ?_⟩
  rw [show sws.length - 1 - (j + 1) = k by omega] at hu
  wram_simp [Data.write_mem]
  set m' := Function.update (Function.update y.mem (wb + 3 * sws.length + 1 + u_l) (d_val + 1))
    (wb + 3 * sws.length + 1 + u_r) (d_val + 1)
  have hchild (b : Bool) (hcu : u = cond b u_r u_l) :
      m' (wb + 3 * sws.length + 1 + u) ≤ j + 1 ∧
      (T_root.leaves.Nodup → (trees.getD u dfltTree).leaves.Nodup ∧
        ∀ (a : Fin sws.length) (c : List Bool), (trees.getD u dfltTree).encodeSym a = some c →
          ∃ cr, T_root.encodeSym a = some cr ∧
            cr.length = m' (wb + 3 * sws.length + 1 + u) + c.length) := by
    subst hcu
    rw [show m' (wb + 3 * sws.length + 1 + cond b u_r u_l) = d_val + 1 by
      cases b <;> simp only [m', cond, Function.update_apply] <;> split_ifs <;> rfl]
    refine ⟨by omega, fun hnd => ?_⟩
    obtain ⟨hnd_p, henc_p⟩ := hparent_enc hnd
    have hnd_lr := List.nodup_append.mp (by rwa [hbr_k, CodeTree.leaves_branch] at hnd_p)
    refine ⟨by cases b; exacts [hnd_lr.1, hnd_lr.2.1], fun a c hc => ?_⟩
    obtain ⟨cr, hcr, hlen_cr⟩ := henc_p a (b :: c)
      ((CodeTree.encodeSym_eq_some_iff_mem_codewords hnd_p).mpr (by
        rw [hbr_k, CodeTree.codewords]
        cases b <;> [refine List.mem_append_left _ ?_; refine List.mem_append_right _ ?_] <;>
          exact List.mem_map.mpr ⟨(a, c), CodeTree.mem_codewords_of_encodeSym hc, rfl⟩))
    exact ⟨cr, hcr, by simp only [List.length_cons] at hlen_cr; omega⟩
  if hul : u = u_l then exact hchild false hul
  else if hur : u = u_r then exact hchild true hur
  else
    obtain ⟨hud_le, hu_enc⟩ := hdepth_inv u
      ((show sws.length - 1 - j = k + 1 by omega).symm ▸ (hav_step u).mpr (Or.inl ⟨hu, hul, hur⟩))
    exact ⟨by update_simp [m']; omega,
      (show m' (wb + 3 * sws.length + 1 + u) =
        y.mem (wb + 3 * sws.length + 1 + u) by update_simp [m']) ▸ hu_enc⟩

private theorem twoQueueLoop_singleton {α β : Type} [Add β] [LinearOrder β]
    {q₁ : List (WeightedTree α β)} {q₂ : FifoQueue (WeightedTree α β)}
    {t : CodeTree α} (hwf : q₂.WF)
    (h1 : ∃ wt, q₁ ++ q₂.toList = [⟨t, wt⟩]) :
    twoQueueLoop q₁ q₂ = some t := by
  obtain ⟨wt, h1⟩ := h1
  rw [twoQueueLoop_step]
  rcases List.append_eq_singleton_iff.mp h1 with ⟨rfl, hq2⟩ | ⟨rfl, hq2⟩
  · have hpm1 := popMin_spec_toList ([] : List (WeightedTree α β)) hwf
    rw [hq2] at hpm1
    dsimp only at hpm1
    obtain ⟨q₂', hp1, hwf_empty, hto_empty⟩ := hpm1
    have hpm2 := popMin_spec_toList ([] : List (WeightedTree α β)) hwf_empty
    rw [hto_empty] at hpm2
    dsimp only at hpm2
    simp [hp1, hpm2]
  · have hpm1 := popMin_spec_toList [⟨t, wt⟩] hwf
    have hpm2 := popMin_spec_toList ([] : List (WeightedTree α β)) hwf
    rw [hq2] at hpm1 hpm2
    dsimp only at hpm1 hpm2
    simp [hpm1, hpm2]

private theorem twoQueueCore_exec {w wtb wb : ℕ} (sws : List ℕ) (x : Data 23)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hn : x.regs len = sws.length)
    (hwtb : x.regs wtBase = wtb) (hwb : x.regs workBase = wb)
    (hsws : Block.HoldsList wtb sws x.mem)
    (hdisj : wtb + sws.length ≤ wb)
    (hfit_mem : Fits w (wb + 5 * sws.length + 1))
    (hfit_sum : Fits w sws.sum) :
    ∃ y : Data 23, ExecWithin w twoQueueCore x y (57 * sws.length + 18) ∧
      ∃ lens : List ℕ,
        Modifies (Block.mk wb (5 * sws.length + 1)).footprint x.mem y.mem ∧
        y.regs out = (if sws = [] then wb else wb + 3 * sws.length) ∧
        outputList y.mem (y.regs out) = lens ∧
        lens.length = sws.length ∧
        (sws = [] → lens = []) ∧
        (sws ≠ [] → sws.Pairwise (· ≤ ·) →
          ∃ T : CodeTree (Fin sws.length),
            huffmanFromSorted (symWeight sws) (List.finRange sws.length) = some T ∧
            IsHuffmanBuild (symWeight sws) ((List.finRange sws.length).map .leaf) T ∧
            T.leaves.Perm (List.finRange sws.length) ∧
            ∀ i : Fin sws.length, ∃ c, T.encodeSym i = some c ∧ c.length = lens.getD i.val 0) := by
  by_cases h0 : sws.length = 0
  · obtain rfl : sws = [] := List.length_eq_zero_iff.mp h0
    wram_exec * [twoQueueCore, h0]
    exact ⟨[], by mem_frame, by wram_simp,
      by wram_simp [outputList_eq_iff, Block.holdsList_nil, Function.update_self, List.length_nil],
      rfl, fun _ => rfl, fun h => absurd rfl h⟩
  · have hn_pos : 0 < sws.length := Nat.pos_of_ne_zero h0
    have hne_sws : sws ≠ [] := List.ne_nil_of_length_pos hn_pos
    wram_exec * [twoQueueCore, hn_pos]
    wram_loop_count (MergeInv sws hn_pos wb x.mem) limit (sws.length - 1) cost 35 [Nat.zero_le]
    · let trees₀ : List (CodeTree (Fin sws.length)) := (List.finRange sws.length).map .leaf
      have hleaf (i : ℕ) (hi : i < sws.length) :
          trees₀.getD i (.leaf ⟨0, hn_pos⟩) = .leaf ⟨i, hi⟩ := by
        rw [List.getD_eq_getElem _ _ (by simpa [trees₀] using hi)]
        simp [trees₀]
      have hq1_0 : mkQ1 hn_pos sws trees₀ 0 =
          (List.finRange sws.length).map fun i => ⟨.leaf i, symWeight sws i⟩ :=
        List.ext_getElem (by simp [mkQ1]) fun i hi _ => by
          have hi' : i < sws.length := by simpa [mkQ1] using hi
          simp only [mkQ1, List.getElem_map, List.getElem_range, Nat.zero_add, hleaf i hi',
            List.getD_eq_getElem _ _ hi', List.getElem_finRange, symWeight, Fin.getElem_fin,
            Fin.cast_mk, Fin.val_mk]
      exact ⟨by wram_simp; omega, by wram_simp, by wram_simp, Modifies.refl _ _,
        trees₀, (fun _ u => u < sws.length), FifoQueue.empty, by simp [trees₀], hleaf,
        fun _ => Iff.rfl, fun u => by wram_simp [Avail]; omega, fun k hk => by wram_simp at hk,
        FifoQueue.wf_empty, (mkQ2_eq_nil hn_pos trees₀ x.mem wb (by wram_simp)).symm,
        by wram_simp [hq1_0, FifoQueue.toList_empty, List.map_map, Function.comp_def, symWeight]
           exact congrArg List.sum (List.ext_getElem (by simp) fun _ _ _ => by simp),
        by wram_simp [hq1_0, huffmanFromSorted]⟩
    · exact fun k hk _ _ hstep hinv =>
        mergeBody_exec sws hn_pos x.mem hsws hdisj hfit_mem hfit_sum _
          (by wram_simp [ho]) (by wram_simp [hn]) (by wram_simp [hwtb]) (by wram_simp [hwb])
          (by wram_simp [hstep]) hinv hk
    · intro vM mM _ ⟨hyMi1, hyMh2, hpoolM_sz, hmodM,
        trees, active, q₂M, _, htrees_leaf, hact_0, hact_end, hhist, hwfM, hq2M, _, hloopM_eq⟩
      wram_simp [Data.havoc_mem] at hyMi1 hyMh2 hpoolM_sz hmodM hact_end hhist hq2M hloopM_eq
      let rootIdx := 2 * sws.length - 2
      have hroot_av : Avail sws.length (vM i1) (vM h2) (sws.length - 1) rootIdx :=
        (Nat.eq_or_lt_of_le hn_pos).elim (fun h1 => by simp only [Avail, rootIdx, ← h1]; omega)
          fun _ => (hact_end rootIdx).mp ((show sws.length - 2 + 1 = sws.length - 1 by omega) ▸
            ((hhist (sws.length - 2) (by omega)).2.2.2 rootIdx).mpr (Or.inr (by omega)))
      have hsole_av (v : ℕ) : Avail sws.length (vM i1) (vM h2) (sws.length - 1) v ↔ v = rootIdx :=
        ⟨fun hv => by simp only [Avail] at hv hroot_av; omega, fun hv => hv ▸ hroot_av⟩
      let T_root : CodeTree (Fin sws.length) := trees.getD rootIdx (.leaf ⟨0, hn_pos⟩)
      have hhuff_eq :
          huffmanFromSorted (symWeight sws) (List.finRange sws.length) = some T_root := by
        refine hloopM_eq.symm.trans (twoQueueLoop_singleton hwfM ?_)
        by_cases hi_end : vM i1 < sws.length
        · rw [hq2M, mkQ1_eq_cons hn_pos sws trees hi_end, mkQ1_eq_nil hn_pos sws trees (by omega),
            mkQ2_eq_nil hn_pos trees mM wb (by omega)]
          exact ⟨sws.getD (vM i1) 0, by simp [T_root, (hsole_av _).mp (Or.inl ⟨le_rfl, hi_end⟩)]⟩
        · rw [hq2M, mkQ1_eq_nil hn_pos sws trees (i₁ := vM i1) (by omega),
            mkQ2_eq_cons hn_pos trees mM wb (h₂ := vM h2) (by omega : vM h2 < sws.length - 1),
            mkQ2_eq_nil hn_pos trees mM wb (h₂ := vM h2 + 1) (s := sws.length - 1) (by omega)]
          exact ⟨mM (wb + vM h2),
            by simp [T_root, (hsole_av (sws.length + vM h2)).mp (Or.inr ⟨le_rfl, by omega⟩)]⟩
      wram_exec *
      wram_loop_count (DepthInv sws hn_pos wb x.mem mM trees active T_root)
        limit (sws.length - 1) cost 18 [Nat.zero_le]
      · refine ⟨by mem_frame, fun a ha1 ha2 => by mem_frame, by mem_frame, fun u hu => ?_⟩
        wram_simp [Data.write_mem] at hu ⊢
        obtain rfl : u = rootIdx := (hsole_av u).mp ((hact_end u).mp hu)
        rw [show wb + 3 * sws.length + 1 + rootIdx = wb + (sws.length + sws.length + sws.length) +
            1 + (sws.length - 1 + (sws.length - 1)) by omega, Function.update_self]
        exact ⟨le_rfl, fun hnd => ⟨hnd, fun a c hc => ⟨c, hc, by omega⟩⟩⟩
      · exact fun k hk _ _ hstep hinv =>
          depthBody_exec sws hn_pos x.mem mM trees active T_root hfit_mem hhist _
            (by wram_simp *) (by wram_simp *) (by wram_simp *) (by wram_simp *)
            (by wram_simp *; omega) (by wram_simp [hstep]) hinv hk
      · intro vF mF _ ⟨hyFm_out, _, hmodF, hdepthF⟩
        wram_simp [Data.havoc_mem] at hyFm_out hmodF hdepthF ⊢
        refine ⟨by omega, outputList mF (wb + 3 * sws.length), hmodF,
          by simp only [hne_sws, ↓reduceIte]; omega, congrArg (outputList mF) (by omega),
          by simp [hyFm_out], fun hnil => absurd hnil hne_sws, fun _ hsorted => ?_⟩
        obtain ⟨T₀, hT₀_eq, hT₀_build, hT₀_perm⟩ := huffmanFromSorted_spec (w := symWeight sws)
          (syms := List.finRange sws.length) (by simp [hn_pos.ne'])
          (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
            simpa [symWeight] using List.pairwise_iff_getElem.mp hsorted i j
              (by simpa using hi) (by simpa using hj) hij)
          (fun _ _ => Nat.zero_le _)
        obtain rfl : T_root = T₀ := Option.some.inj (hhuff_eq.symm.trans hT₀_eq)
        exact ⟨T_root, hhuff_eq, hT₀_build, hT₀_perm, fun i =>
          let ⟨cr, hcr, hlen_cr⟩ := ((hdepthF i.val ((hact_0 i.val).mpr i.isLt)).2
            ((List.nodup_finRange _).perm hT₀_perm.symm)).2 i [] (by
              rw [htrees_leaf i.val i.isLt]
              simp [CodeTree.encodeSym])
          ⟨cr, hcr, by
            rw [List.getD_eq_getElem _ _ (by simp [hyFm_out])]
            simpa [getElem_outputList] using hlen_cr⟩⟩

/-! ## End-to-End `O(n)` Word-RAM Huffman on Pre-Sorted Weights -/

private def fromSortedSetup : Code .standard 23 := ram[
  zero ← #0;
  one ← #1;
  len ← *zero;
  wtBase ← #1;
  workBase ← len + one ]

/-- Structured `O(n)` Word-RAM Huffman builder from standard input `State.init ws`. -/
def fromSortedCode : Code .standard 23 := .seq fromSortedSetup twoQueueCore

/-- Compiled `O(n)` Word-RAM Huffman program returning the codeword-length list via
`ExecutesList`. -/
def fromSortedProgram : Program .standard 23 := fromSortedCode.program Reg.out

/-- Structured `ExecWithin` specification of `fromSortedCode`: halts within `57 * n + 23`
instructions, preserves the input weight slice `Block.HoldsList 1 ws y.mem`, and writes the
Huffman codeword-length list at `y.regs Reg.out`. For `ws ≠ []` this yields a tree `T` certified by
`IsHuffmanBuild` (on the degenerate `n = 1` input, `lens = [0]` and `T = CodeTree.leaf 0`, whose
codebook `{[]}` is `IsPrefixFree` in Mathlib but not `IsUniquelyDecodable`); for `2 ≤ ws.length`,
`T.codewordSet` is `InformationTheory.IsUniquelyDecodable` and optimal over all injective
`InformationTheory.IsUniquelyDecodable` binary codes. -/
theorem fromSortedCode_exec {w : ℕ} (ws : List ℕ)
    (hfit_mem : Fits w (6 * ws.length + 2))
    (hfit_sum : Fits w ws.sum) :
    ∃ (y : Data 23) (lens : List ℕ),
      ExecWithin w fromSortedCode (Data.init ws) y (57 * ws.length + 23) ∧
      Block.HoldsList 1 ws y.mem ∧
      y.regs Reg.out = (if ws = [] then 1 else 4 * ws.length + 1) ∧
      outputList y.mem (y.regs Reg.out) = lens ∧
      lens.length = ws.length ∧
      (ws = [] → lens = []) ∧
      (ws ≠ [] → ws.Pairwise (· ≤ ·) →
        ∃ T : CodeTree (Fin ws.length),
          huffmanFromSorted (symWeight ws) (List.finRange ws.length) = some T ∧
          IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
          T.leaves.Perm (List.finRange ws.length) ∧
          (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = lens.getD i.val 0) ∧
          (2 ≤ ws.length →
            InformationTheory.IsUniquelyDecodable T.codewordSet ∧
            ∀ code : Fin ws.length → List Bool,
              Set.InjOn code {a | a ∈ List.finRange ws.length} →
              InformationTheory.IsUniquelyDecodable
                (code '' {a | a ∈ List.finRange ws.length}) →
              T.weightedPathLength (symWeight ws) ≤
                ((List.finRange ws.length).map
                  fun a => (code a).length * symWeight ws a).sum)) := by
  simp_rw [exists_and_left]
  wram_exec * [fromSortedCode, fromSortedSetup, Data.init_regs, Data.init_mem_zero]
  wram_call (twoQueueCore_exec (wtb := 1) (wb := ws.length + 1) ws ..) framed
      [Block.holdsList_init (r := 23) ws, hfit_sum] with v m
    ⟨lens, hmod_tq, hout_addr, hout_eq, hlens_len, hnil, hpos⟩
  exact ⟨by omega, by ram_keep Block.holdsList_init (r := 23) ws using hmod_tq,
    by rw [hout_addr]; split_ifs with h <;> [simp [h]; omega],
    lens, hout_eq, hlens_len, hnil, fun hne hs =>
      let ⟨T, hT_eq, hT_build, hT_perm, hT_enc⟩ := hpos hne hs
      ⟨T, hT_eq, hT_build, hT_perm, hT_enc, ud_opt_of_huffmanBuild hT_build⟩⟩

/-- **Linear-Time `O(n)` Word-RAM Huffman Construction from Pre-Sorted Weights**
([VanLeeuwen1976]): on any list `ws : List ℕ` of `n = ws.length` nondecreasing symbol weights in
`State.init ws` at word width `w` satisfying `Fits w (6 * n + 2)` and `Fits w ws.sum`,
`fromSortedProgram` halts within `57 * n + 24` instructions outputting a codeword-length list `lens`
(`lens.length = n`) via `ExecutesList` such that (when `ws ≠ []`) there is a tree `T` produced by
`huffmanFromSorted` certified by `IsHuffmanBuild` whose codeword for each symbol `i : Fin n` has
length `lens.getD i 0` (optimal over all full binary code trees and injective `IsPrefixFree` binary
codes; on the degenerate `n = 1` input, `lens = [0]` and `T = CodeTree.leaf 0`, whose codebook
`{[]}` is `IsPrefixFree` in Mathlib but not `IsUniquelyDecodable`). Whenever `2 ≤ n`,
`T.codewordSet` is `InformationTheory.IsUniquelyDecodable` and minimizes weighted codeword length
over all injective `InformationTheory.IsUniquelyDecodable` binary codes. -/
theorem fromSortedProgram_spec {w : ℕ} (ws : List ℕ)
    (hfit_mem : Fits w (6 * ws.length + 2))
    (hfit_sum : Fits w ws.sum) :
    ∃ (lens : List ℕ) (steps : ℕ),
      ExecutesList w fromSortedProgram (.init ws) lens steps ∧
      steps ≤ 57 * ws.length + 24 ∧
      lens.length = ws.length ∧
      (ws = [] → lens = []) ∧
      (ws ≠ [] → ws.Pairwise (· ≤ ·) →
        ∃ T : CodeTree (Fin ws.length),
          huffmanFromSorted (symWeight ws) (List.finRange ws.length) = some T ∧
          IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
          T.leaves.Perm (List.finRange ws.length) ∧
          (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = lens.getD i.val 0) ∧
          (2 ≤ ws.length →
            InformationTheory.IsUniquelyDecodable T.codewordSet ∧
            ∀ code : Fin ws.length → List Bool,
              Set.InjOn code {a | a ∈ List.finRange ws.length} →
              InformationTheory.IsUniquelyDecodable
                (code '' {a | a ∈ List.finRange ws.length}) →
              T.weightedPathLength (symWeight ws) ≤
                ((List.finRange ws.length).map
                  fun a => (code a).length * symWeight ws a).sum)) := by
  obtain ⟨y, lens, ⟨t_exact, ht_le, hex_code⟩, _, hout_addr, hout_eq, hlens_len, hnil, hpos⟩ :=
    fromSortedCode_exec ws hfit_mem hfit_sum
  exact ⟨lens, t_exact + 1, hout_eq ▸ hex_code.executesList Reg.out (by
      rw [hout_eq, hlens_len, hout_addr]
      split_ifs with h <;> (try simp only [h, List.length_nil, add_zero]) <;> fits),
    by omega, hlens_len, hnil, hpos⟩

/-! ## End-to-End `O(n log n)` Word-RAM Huffman on Unsorted Weights -/

private def huffmanSetup : Code .standard 23 := ram[
  zero ← #0;
  one ← #1;
  len ← *zero;
  keyBase ← #1;
  permBase ← len + one;
  bufBase ← permBase + len;
  wtBase ← bufBase + len;
  workBase ← wtBase + len;
  tmp1 ← len + len;
  tmp1 ← tmp1 + tmp1;
  tmp1 ← tmp1 + len;
  tmp1 ← tmp1 + one;
  finalOut ← workBase + tmp1 ]

private def gatherBody : Code .standard 23 := ram[
  addr ← permBase + step;
  tmp1 ← *addr;
  addr ← keyBase + tmp1;
  tmp2 ← *addr;
  addr ← wtBase + step;
  *addr ← tmp2;
  step ← step + one ]

private def scatterBody : Code .standard 23 := ram[
  addr ← permBase + step;
  tmp1 ← *addr;
  tmp2 ← out + one;
  addr ← tmp2 + step;
  tmp3 ← *addr;
  tmp2 ← finalOut + one;
  addr ← tmp2 + tmp1;
  *addr ← tmp3;
  step ← step + one ]

private def huffmanPostSort : Code .standard 23 :=
  .seq (ram[ step ← #0; while step < len do [ ⟪gatherBody⟫ ] ])
    (.seq twoQueueCore
      (ram[ *finalOut ← len; step ← #0; while step < len do [ ⟪scatterBody⟫ ]; out ← finalOut ]))

/-- Structured `O(n log n)` Word-RAM Huffman builder from arbitrary unsorted input
`State.init ws`. -/
def huffmanCode : Code .standard 23 :=
  .seq huffmanSetup (.seq (MergeSort.mergeSortPerm.rename sortMap) huffmanPostSort)

private theorem gather_exec {w kb pb wtb : ℕ} (ws perm sws : List ℕ) (yS : Data 23)
    (hySo : yS.regs one = 1) (hySn : yS.regs len = ws.length)
    (hySkb : yS.regs keyBase = kb) (hySpb : yS.regs permBase = pb)
    (hySwtb : yS.regs wtBase = wtb)
    (hsws_def : sws = perm.map (ws.getD · 0))
    (hperm_len : perm.length = ws.length)
    (hperm_bound : ∀ v ∈ perm, v < ws.length)
    (hperm_hold : Block.HoldsList pb perm yS.mem)
    (hyS_ws : Block.HoldsList kb ws yS.mem)
    (hdisj_kb : kb + ws.length ≤ wtb)
    (hdisj_pb : pb + ws.length ≤ wtb)
    (hfit : Fits w (wtb + ws.length)) :
    ∃ yG : Data 23,
      ExecWithin w (ram[ step ← #0; while step < len do [ ⟪gatherBody⟫ ] ]) yS yG
        (9 * ws.length + 3) ∧
      Modifies (Block.mk wtb ws.length).footprint yS.mem yG.mem ∧
      Block.HoldsList wtb sws yG.mem := by
  let Inv (s : ℕ) (v : Data 23) : Prop :=
    Modifies (Block.mk wtb ws.length).footprint yS.mem v.mem ∧
      ∀ j, j < s → (hj' : j < sws.length) → v.mem (wtb + j) = sws[j]
  wram_exec *
  wram_loop_count Inv limit ws.length cost 7 [Nat.zero_le, Modifies.refl]
  · intro k hk v m hstep ⟨hmodG, hpreG⟩
    have hm_perm : Block.HoldsList pb perm m := by ram_keep hperm_hold using hmodG
    have hm_ws : Block.HoldsList kb ws m := by ram_keep hyS_ws using hmodG
    have hp_lt_n : perm[k]'(by omega) < ws.length := hperm_bound _ (List.getElem_mem (by omega))
    have hread_w : m (kb + perm[k]'(by omega)) = ws.getD (perm[k]'(by omega)) 0 :=
      (hm_ws.get _ hp_lt_n).trans (List.getD_eq_getElem _ _ hp_lt_n).symm
    wram_exec * [gatherBody, hstep, hm_perm.get k (by omega), hread_w]
    refine ⟨by wram_simp, by mem_frame, fun j hj hj' => ?_⟩
    by_cases hjeq : j = k
    · exact hjeq ▸ by simp [hsws_def, Function.update_self]
    · update_simp using hpreG j (by omega) hj'
  · intro v m _ ⟨hmodG, hdone⟩
    exact ⟨by omega, hmodG,
      fun i => hdone i.val (by simpa [hsws_def, hperm_len] using i.isLt) i.isLt⟩

private theorem scatter_exec {w pb tqOut fo : ℕ} (ws perm sortedLens : List ℕ) (yQ : Data 23)
    (hyQo : yQ.regs one = 1) (hyQn : yQ.regs len = ws.length)
    (hyQpb : yQ.regs permBase = pb) (hyQout : yQ.regs out = tqOut)
    (hyQfo : yQ.regs finalOut = fo)
    (hperm_len : perm.length = ws.length)
    (hperm_bound : ∀ v ∈ perm, v < ws.length)
    (hperm_nodup : perm.Nodup)
    (hyQ_perm : Block.HoldsList pb perm yQ.mem)
    (hsorted_out : outputList yQ.mem tqOut = sortedLens)
    (hsorted_len : sortedLens.length = ws.length)
    (hpb_lt : pb + ws.length ≤ fo)
    (htqOut_lt : tqOut + ws.length < fo)
    (hfit : Fits w (fo + 1 + ws.length)) :
    ∃ yF : Data 23,
      ExecWithin w
        (ram[ *finalOut ← len; step ← #0;
              while step < len do [ ⟪scatterBody⟫ ]; out ← finalOut ])
        yQ yF (11 * ws.length + 5) ∧
      Modifies (Block.mk fo (ws.length + 1)).footprint yQ.mem yF.mem ∧
      yF.regs out = fo ∧ yF.mem fo = ws.length ∧
      (∀ j : ℕ, (hjp : j < perm.length) →
        yF.mem (fo + 1 + perm[j]) = sortedLens.getD j 0) := by
  let Inv (s : ℕ) (v : Data 23) : Prop :=
    v.mem fo = ws.length ∧
      Modifies (Block.mk fo (ws.length + 1)).footprint yQ.mem v.mem ∧
      ∀ j : ℕ, j < s → (hjp : j < perm.length) →
        v.mem (fo + 1 + perm[j]) = sortedLens.getD j 0
  wram_exec *
  wram_loop_count Inv limit ws.length cost 9 [Nat.zero_le]
  · exact Modifies.write_of_owns (base := fo) (n := ws.length + 1) ⟨le_rfl, by omega⟩ ws.length
  · intro k hk v m hstep ⟨hv_mfo, hmodSc, hpreSc⟩
    have hm_perm : Block.HoldsList pb perm m := by ram_keep hyQ_perm using hmodSc
    have hp_lt_n : perm[k]'(by omega) < ws.length := hperm_bound _ (List.getElem_mem (by omega))
    have hread_d : m (tqOut + 1 + k) = sortedLens.getD k 0 := by
      rw [show m (tqOut + 1 + k) = yQ.mem (tqOut + 1 + k) by mem_frame, ← hsorted_out,
        List.getD_eq_getElem _ _ (by rw [hsorted_out]; omega)]
      simp [getElem_outputList]
    wram_exec * [scatterBody, hstep, hm_perm.get k (by omega), hread_d]
    refine ⟨by wram_simp, by mem_frame, by mem_frame, fun j hj hjp => ?_⟩
    by_cases hjeq : j = k
    · subst hjeq
      update_simp
    · have hne_idx : perm[j] ≠ perm[k]'(by omega) := fun heq =>
        hjeq ((hperm_nodup.getElem_inj_iff (i := j) (j := k)).mp heq)
      update_simp using hpreSc j (by omega) hjp
  · intro v m _ ⟨hyF_mfo, hmodSc_end, hscat_done⟩
    wram_exec *
    exact ⟨by update_simp using hmodSc_end, by wram_simp, by update_simp using hyF_mfo,
      fun j hjp => by update_simp using hscat_done j (by omega) hjp⟩

private theorem transport_unsorted_huffman (ws perm sws sortedLens finalLens : List ℕ)
    (hperm_range : perm.Perm (List.range ws.length))
    (hsws_def : sws = perm.map (ws.getD · 0))
    (hfl_perm : ∀ j : ℕ, (hjp : j < perm.length) →
      finalLens.getD perm[j] 0 = sortedLens.getD j 0)
    (T_s : CodeTree (Fin sws.length))
    (hTs_build : IsHuffmanBuild (symWeight sws) ((List.finRange sws.length).map .leaf) T_s)
    (hTs_enc : ∀ j : Fin sws.length,
      ∃ c, T_s.encodeSym j = some c ∧ c.length = sortedLens.getD j.val 0) :
    ∃ T : CodeTree (Fin ws.length),
      IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
      T.leaves.Perm (List.finRange ws.length) ∧
      (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = finalLens.getD i.val 0) ∧
      (2 ≤ ws.length →
        InformationTheory.IsUniquelyDecodable T.codewordSet ∧
        ∀ code : Fin ws.length → List Bool,
          Set.InjOn code {a | a ∈ List.finRange ws.length} →
          InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ List.finRange ws.length}) →
          T.weightedPathLength (symWeight ws) ≤
            ((List.finRange ws.length).map fun a => (code a).length * symWeight ws a).sum) := by
  have hperm_len : perm.length = ws.length := by simpa using hperm_range.length_eq
  have hperm_bound : ∀ v ∈ perm, v < ws.length :=
    fun v hv => List.mem_range.mp (hperm_range.subset hv)
  have hsws_len : sws.length = ws.length := by simp [hsws_def, hperm_len]
  let permFn : Fin sws.length → Fin ws.length := fun j =>
    ⟨perm[j.val]'(by omega), hperm_bound _ (List.getElem_mem (by omega))⟩
  have hpermFn_inj : Function.Injective permFn := fun a b hab =>
    Fin.ext ((hperm_range.nodup_iff.mpr List.nodup_range).getElem_inj_iff.mp (congrArg Fin.val hab))
  have hmap_fin_perm : ((List.finRange sws.length).map permFn).Perm (List.finRange ws.length) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map hpermFn_inj)
      (List.nodup_finRange _)).mpr fun i =>
        let ⟨j, hj, hpj⟩ := List.mem_iff_getElem.mp
          (hperm_range.symm.subset (List.mem_range.mpr i.isLt))
        by simpa only [List.mem_finRange, iff_true, List.mem_map] using
          ⟨⟨j, by omega⟩, trivial, Fin.ext hpj⟩
  have hT_build :
      IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) (T_s.map permFn) :=
    IsHuffmanBuild.of_perm
      (by simpa [List.map_map, Function.comp_def, CodeTree.map] using
        hmap_fin_perm.symm.map CodeTree.leaf)
      (hTs_build.map fun j => by
        simp [symWeight, permFn, hsws_def, List.getElem?_eq_getElem
          (hperm_bound _ (List.getElem_mem (by omega : j.val < perm.length)))])
  refine ⟨T_s.map permFn, hT_build, hT_build.leaves_perm, fun i => ?_,
    ud_opt_of_huffmanBuild hT_build⟩
  rcases List.mem_map.mp (hmap_fin_perm.symm.subset (List.mem_finRange i)) with ⟨j, _, rfl⟩
  let ⟨c, hc_enc, hc_len⟩ := hTs_enc j
  exact ⟨c, (CodeTree.encodeSym_map_of_injective hpermFn_inj T_s j).trans hc_enc,
    hc_len.trans (hfl_perm j.val (by omega)).symm⟩

/-- Structured `ExecWithin` specification of `huffmanCode`: halts within
`52 * n * Nat.clog 2 n + 82 * n + 46` instructions, preserves the input weight slice
`Block.HoldsList 1 ws yF.mem`, and writes the Huffman codeword-length list at `yF.regs Reg.out`.
For `ws ≠ []` this yields a tree `T` certified by `IsHuffmanBuild` (on the degenerate `n = 1`
input, `finalLens = [0]` and `T = CodeTree.leaf 0`, whose codebook `{[]}` is `IsPrefixFree` in
Mathlib but not `IsUniquelyDecodable`); for `2 ≤ ws.length`, `T.codewordSet` is
`InformationTheory.IsUniquelyDecodable` and optimal over all injective
`InformationTheory.IsUniquelyDecodable` binary codes. -/
theorem huffmanCode_exec {w : ℕ} (ws : List ℕ)
    (hfit_mem : Fits w (10 * ws.length + 3))
    (hfit_sum : Fits w ws.sum) :
    ∃ (yF : Data 23) (finalLens : List ℕ),
      ExecWithin w huffmanCode (Data.init ws) yF
        (52 * ws.length * Nat.clog 2 ws.length + 82 * ws.length + 46) ∧
      Block.HoldsList 1 ws yF.mem ∧
      yF.regs Reg.out = 9 * ws.length + 2 ∧
      outputList yF.mem (yF.regs Reg.out) = finalLens ∧
      finalLens.length = ws.length ∧
      (ws = [] → finalLens = []) ∧
      (ws ≠ [] →
        ∃ T : CodeTree (Fin ws.length),
          IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
          T.leaves.Perm (List.finRange ws.length) ∧
          (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = finalLens.getD i.val 0) ∧
          (2 ≤ ws.length →
            InformationTheory.IsUniquelyDecodable T.codewordSet ∧
            ∀ code : Fin ws.length → List Bool,
              Set.InjOn code {a | a ∈ List.finRange ws.length} →
              InformationTheory.IsUniquelyDecodable
                (code '' {a | a ∈ List.finRange ws.length}) →
              T.weightedPathLength (symWeight ws) ≤
                ((List.finRange ws.length).map
                  fun a => (code a).length * symWeight ws a).sum)) := by
  simp_rw [exists_and_left]
  wram_exec * [huffmanCode, huffmanSetup, Data.init_regs, Data.init_mem_zero]
  wram_call (MergeSort.mergeSortPerm_exec (kb := 1) (pb := ws.length + 1)
      (bb := 2 * ws.length + 1) ws ..) renamed sortMap_injective
      [sortMap, Block.holdsList_init (r := 23) ws]
    with yS ⟨⟨perm, hmodS, hperm_hold, hperm_range, _, hperm_sorted,
      (hyS_n : yS.regs len = ws.length), (hyS_kb : yS.regs keyBase = 1),
      (hyS_pb : yS.regs permBase = ws.length + 1), _⟩, hout_sort⟩
  have hperm_len : perm.length = ws.length := by simpa using hperm_range.length_eq
  have hperm_bound : ∀ v ∈ perm, v < ws.length :=
    fun v hv => List.mem_range.mp (hperm_range.subset hv)
  have hyS_ws : Block.HoldsList 1 ws yS.mem :=
    (Block.holdsList_init (r := 23) ws).frame fun _ _ _ => by mem_frame
  let sws : List ℕ := perm.map (ws.getD · 0)
  have hsws_len : sws.length = ws.length := by simp [sws, hperm_len]
  have hsws_sum : sws.sum = ws.sum := ((hperm_range.map (ws.getD · 0)).trans (List.Perm.of_eq
    (List.ext_getElem (by simp) fun _ _ hj => by simp [List.getElem?_eq_getElem hj]))).sum_eq
  have hyS_z : yS.regs zero = 0 := by regs_frame
  have hyS_o : yS.regs one = 1 := by regs_frame
  have hyS_wtb : yS.regs wtBase = ws.length + 1 + ws.length + ws.length := by regs_frame
  have hyS_wb : yS.regs workBase =
      ws.length + 1 + ws.length + ws.length + ws.length := by regs_frame
  have hyS_fo : yS.regs finalOut = 9 * ws.length + 2 := by
    have : yS.regs finalOut = ws.length + 1 + ws.length + ws.length + ws.length +
        (ws.length + ws.length + (ws.length + ws.length) + ws.length + 1) := by regs_frame
    omega
  unfold huffmanPostSort
  wram_call (gather_exec (kb := 1) (pb := ws.length + 1)
      (wtb := ws.length + 1 + ws.length + ws.length) (hsws_def := rfl) ws perm sws ..)
      framed [sortMap, hyS_o, hyS_n, hyS_kb, hyS_pb, hyS_wtb,
        hperm_len, hperm_bound, hperm_hold, hyS_ws]
    with vG mG ⟨hmodG, hyG_sws⟩
  have hyG_ws : Block.HoldsList 1 ws mG := by ram_keep hyS_ws using hmodG
  have hyG_perm : Block.HoldsList (ws.length + 1) perm mG := by ram_keep hperm_hold using hmodG
  wram_call (twoQueueCore_exec (wtb := ws.length + 1 + ws.length + ws.length)
      (wb := ws.length + 1 + ws.length + ws.length + ws.length) sws ..) framed
      [sortMap, hyS_z, hyS_o, hyS_n, hyS_wtb, hyS_wb, hsws_len, hyG_sws, hsws_sum, hfit_sum]
    with vQ mQ ⟨sortedLens, hmodQ, hyQout, hsorted_out, hsorted_len, _, hQ_pos⟩
  have hyQ_ws : Block.HoldsList 1 ws mQ := by ram_keep hyG_ws using hmodQ
  have hyQ_perm : Block.HoldsList (ws.length + 1) perm mQ := by ram_keep hyG_perm using hmodQ
  wram_call (scatter_exec (pb := ws.length + 1) (tqOut := vQ out) (fo := 9 * ws.length + 2)
      (htqOut_lt := by rw [hyQout]; split_ifs <;> omega)
      ws perm sortedLens ..) framed
      [sortMap, hyS_o, hyS_n, hyS_pb, hyS_fo, hperm_len, hperm_bound,
        hperm_range.nodup_iff.mpr List.nodup_range, hyQ_perm, hsorted_out, hsorted_len]
    with vF mF ⟨hmodSc, hyF_out, hyF_mfo, hscat_done⟩
  let finalLens := outputList mF (9 * ws.length + 2)
  have hfl_len : finalLens.length = ws.length := by simp [finalLens, hyF_mfo]
  refine ⟨by omega, by ram_keep hyQ_ws using hmodSc, hyF_out, finalLens, by rw [hyF_out],
    hfl_len, fun hnil => List.length_eq_zero_iff.mp (by simpa [hnil] using hfl_len), fun hne => ?_⟩
  obtain ⟨T_s, _, hTs_build, _, hTs_enc⟩ := hQ_pos
    (List.ne_nil_of_length_pos (hsws_len ▸ List.length_pos_iff.mpr hne))
    (List.Pairwise.map _ (fun _ _ h => h) hperm_sorted)
  exact transport_unsorted_huffman ws perm sws sortedLens finalLens hperm_range rfl
    (fun j hjp => by
      rw [List.getD_eq_getElem _ _ (hfl_len ▸ hperm_bound _ (List.getElem_mem hjp))]
      simpa only [finalLens, getElem_outputList] using hscat_done j (hperm_len ▸ hjp))
    T_s hTs_build hTs_enc

/-- Compiled `O(n log n)` Word-RAM Huffman program returning the codeword-length list via
`ExecutesList`. -/
def huffmanProgram : Program .standard 23 := huffmanCode.program Reg.out

/-- **`O(n log n)` Word-RAM Huffman Construction from Unsorted Weights**
([Huffman1952]; [VanLeeuwen1976]; [CLRS2009], Section 16.3): on any list `ws : List ℕ` of
`n = ws.length` nonnegative symbol weights in `State.init ws` at word width `w` satisfying
`Fits w (10 * n + 3)` and `Fits w ws.sum`, `huffmanProgram` halts within
`52 * n * Nat.clog 2 n + 82 * n + 47` instructions outputting a codeword-length list `lens`
(`lens.length = n`) via `ExecutesList` certified by `IsHuffmanBuild` (optimal over all full binary
code trees and injective `IsPrefixFree` binary codes; on the degenerate `n = 1` input, `lens = [0]`
and `T = CodeTree.leaf 0`, whose codebook `{[]}` is `IsPrefixFree` in Mathlib but not
`IsUniquelyDecodable`). Whenever `2 ≤ n`, `T.codewordSet` is
`InformationTheory.IsUniquelyDecodable` and minimizes weighted codeword length over all injective
`InformationTheory.IsUniquelyDecodable` binary codes. -/
theorem huffmanProgram_spec {w : ℕ} (ws : List ℕ)
    (hfit_mem : Fits w (10 * ws.length + 3))
    (hfit_sum : Fits w ws.sum) :
    ∃ (lens : List ℕ) (steps : ℕ),
      ExecutesList w huffmanProgram (.init ws) lens steps ∧
      steps ≤ 52 * ws.length * Nat.clog 2 ws.length + 82 * ws.length + 47 ∧
      lens.length = ws.length ∧
      (ws = [] → lens = []) ∧
      (ws ≠ [] →
        ∃ T : CodeTree (Fin ws.length),
          IsHuffmanBuild (symWeight ws) ((List.finRange ws.length).map .leaf) T ∧
          T.leaves.Perm (List.finRange ws.length) ∧
          (∀ i : Fin ws.length, ∃ c, T.encodeSym i = some c ∧ c.length = lens.getD i.val 0) ∧
          (2 ≤ ws.length →
            InformationTheory.IsUniquelyDecodable T.codewordSet ∧
            ∀ code : Fin ws.length → List Bool,
              Set.InjOn code {a | a ∈ List.finRange ws.length} →
              InformationTheory.IsUniquelyDecodable
                (code '' {a | a ∈ List.finRange ws.length}) →
              T.weightedPathLength (symWeight ws) ≤
                ((List.finRange ws.length).map
                  fun a => (code a).length * symWeight ws a).sum)) :=
  let ⟨_, finalLens, ⟨t_exact, ht_le, hex_code⟩, _, hyF_out, hout_eq, hfl_len, hnil, hpos⟩ :=
    huffmanCode_exec ws hfit_mem hfit_sum
  ⟨finalLens, t_exact + 1,
    hout_eq ▸ hex_code.executesList Reg.out (by rw [hout_eq, hyF_out, hfl_len]; fits),
    by omega, hfl_len, hnil, hpos⟩

end Cslib.Algorithms.WordRAM.Huffman
