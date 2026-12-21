/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Foundations.Data.Nat.InverseAckermann

import CslibFrontier.Algorithms.WordRAM.MergeSort
import CslibFrontier.Computability.WordRAM.InputArray
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.DataStructure.DisjointSet.WordRAM.Tarjan
import CslibFrontier.Tactic.UpdateSimp

/-!
# Kruskal's Minimum Spanning Forest Algorithm on the Word RAM

This module implements Kruskal's greedy minimum spanning forest and minimum spanning tree algorithm
([Kruskal1956]; [CLRS2009], Section 23.2, `MST-KRUSKAL`) as a deterministic program on
`Cslib.WordRAM.Basis.standard`, charging every memory load, store, address calculation, edge-weight
comparison, two-pass path-compressing `find`, union-by-rank `link`, loop test, and final `halt`.

Given a weighted undirected multigraph `es : List (WeightedEdge n ℕ)` (`m = es.length`) encoded in
standard Word-RAM input layout `State.init (encode es)` (`[n, m, u₀, v₀, w₀, …]`):

1. **Stable edge sort.** The program copies the `m` edge weights into a key array and runs the
   stable key-indexed merge sort `Cslib.Algorithms.WordRAM.MergeSort.mergeSortPerm`, producing an
   index permutation `perm` with `perm.filterMap (es[·]?) = sortEdges es`
   (`Cslib.Algorithms.WordRAM.MergeSort.filterMap_getElem?_eq_mergeSort`). The edge triples are not
   moved: the scan reads edge `perm[s]` at step `s`.
2. **Union-by-rank + two-pass path-compression disjoint-set forest.** The program embeds the
   canonical `Basis.exact` disjoint-set programs `DisjointSet.WordRAM.initSetupCode` and
   `DisjointSet.WordRAM.opCode` via `Code.mapSimulates .exactStandard` and `Code.rename` on the
   `2 * n + 1` zero-initialized words `[3 + 6 * m, 4 + 6 * m + 2 * n)`. Each scanned edge invokes
   `Op.union e.u e.v` and emits `(e.u, e.v, e.weight)` whenever two distinct components merge.
   Threading Tarjan's rank-shifted potential (`UnionFind.tarjanAmortized` for `m < n`,
   `UnionFind.tarjanAmortizedAt` at `d = m / n + 1` for `n ≤ m`) through the scan loop yields the
   `O(m α(m, n))` amortized disjoint-set bound (`Nat.inverseAckermannTwo m n`, which uses the
   `d = m / n + 1` shift in the [CLRS2009] recurrence, matching [Tarjan1975]'s `O(m α(m, n))` up to
   constant shifts and factors).

Consequently `kruskalProgram` outputs `encodeEdges (kruskalEdges es)` via
`Cslib.WordRAM.ExecutesList` within
`52 * m * Nat.clog 2 m + 75 * m * Nat.inverseAckermannTwo m n + 90 * m + 5 * n + 38` instructions
at any word width `w` satisfying `Fits w (9 * m + 2 * n + 4)` and `∀ e ∈ es, Fits w e.weight`
(which together ensure `InputFits w (encode es)` via `inputFits_encode` and hence word-bounded
execution via `Runs.bounded_init`), so the pure spanning-forest, minimum-spanning-tree, and
`SimpleGraph` theorems of `CslibFrontier.Algorithms.Lean.Kruskal.Basic` and
`CslibFrontier.Algorithms.Lean.Kruskal.SimpleGraph` apply to its output.

## Main definitions

* `Cslib.Algorithms.WordRAM.Kruskal.encodeEdges`: flat stride-3 `[u₀, v₀, w₀, …]` encoding of an
  edge list `List (WeightedEdge n ℕ)`.
* `Cslib.Algorithms.WordRAM.Kruskal.encode`: Word-RAM input encoding
  `n :: es.length :: encodeEdges es`.
* `Cslib.Algorithms.WordRAM.Kruskal.Reg.out`: output register of the 26-register program.
* `Cslib.Algorithms.WordRAM.Kruskal.kruskalCode`, `Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram`:
  structured and compiled Word-RAM Kruskal programs.

## Main results

* `Cslib.Algorithms.WordRAM.Kruskal.encodeEdges_injective`: `encodeEdges` is injective for every
  `n`.
* `Cslib.Algorithms.WordRAM.Kruskal.inputFits_encode`: sufficient word-width condition for
  `InputFits w (encode es)`.
* `Cslib.Algorithms.WordRAM.Kruskal.kruskalCode_exec`: structured specification, certifying
  `yF.Bounded w` (`Data.Bounded w`) and preservation of the input words.
* `Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram_spec`: Word-RAM `ExecutesList` specification and
  `O(m log m + m α(m, n) + n)` instruction bound computing `encodeEdges (kruskalEdges es)`, a
  minimum-weight spanning forest.
* `Cslib.Algorithms.WordRAM.Kruskal.kruskalProgram_graphEdges_spec`: `SimpleGraph (Fin n)`
  specialization computing `encodeEdges (kruskalGraph G wt)` in terms of `|E| = G.edgeFinset.card`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Chapters 21 and 23][CLRS2009]
* [J. B. Kruskal, Jr., *On the Shortest Spanning Subtree of a Graph and the Traveling Salesman
  Problem*][Kruskal1956]
* [R. E. Tarjan, *Efficiency of a Good But Not Linear Set Union Algorithm*, JACM 22(2),
  pp. 215–225, 1975][Tarjan1975]
-/

public section

namespace Cslib.Algorithms.WordRAM.Kruskal

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.DisjointSet
open Cslib.Algorithms.Lean.Kruskal

/-! ## Edge-List Encoding and Injectivity -/

/-- Flat stride-3 word encoding `[u₀, v₀, w₀, …]` of a weighted edge list on `Fin n`. -/
@[expose] def encodeEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) : List ℕ :=
  es.flatMap fun e => [e.u.val, e.v.val, e.weight]

/-- Word-RAM input encoding `[n, es.length, u₀, v₀, w₀, …]` of a weighted multigraph on `Fin n`. -/
@[expose] def encode {n : ℕ} (es : List (WeightedEdge n ℕ)) : List ℕ :=
  n :: es.length :: encodeEdges es

@[simp]
theorem encodeEdges_nil {n : ℕ} : encodeEdges ([] : List (WeightedEdge n ℕ)) = [] := rfl

@[simp]
theorem encodeEdges_cons {n : ℕ} (e : WeightedEdge n ℕ) (es : List (WeightedEdge n ℕ)) :
    encodeEdges (e :: es) = e.u.val :: e.v.val :: e.weight :: encodeEdges es := rfl

@[simp]
theorem encodeEdges_append {n : ℕ} (es₁ es₂ : List (WeightedEdge n ℕ)) :
    encodeEdges (es₁ ++ es₂) = encodeEdges es₁ ++ encodeEdges es₂ := by
  simp [encodeEdges, List.flatMap_append]

@[simp]
theorem length_encodeEdges {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    (encodeEdges es).length = 3 * es.length := by
  simp [encodeEdges, List.length_flatMap, List.map_const', Nat.mul_comm]

@[simp]
theorem length_encode {n : ℕ} (es : List (WeightedEdge n ℕ)) :
    (encode es).length = 3 * es.length + 2 := by
  simp only [encode, List.length_cons, length_encodeEdges]

/-- `encodeEdges` is injective for every vertex count `n`. -/
theorem encodeEdges_injective (n : ℕ) : Function.Injective (encodeEdges (n := n)) := by
  intro es₁ es₂ h
  induction es₁ generalizing es₂ with
  | nil => cases es₂ <;> simp_all
  | cons e₁ tl₁ ih =>
    rcases e₁ with ⟨_, _, _⟩
    rcases es₂ with _ | ⟨⟨_, _, _⟩, tl₂⟩ <;> simp only [encodeEdges_cons, encodeEdges_nil,
      List.cons.injEq, Fin.val_inj, reduceCtorEq] at h
    exact congrArg₂ _ (by simp [h]) (ih h.2.2.2)

/-- Word-width admissibility for `encode es`: when workspace addresses and edge weights fit in `w`
bits, every word of `encode es` (and its total length) fits in `w` bits. -/
theorem inputFits_encode {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hmem : Fits w (9 * es.length + 2 * n + 4))
    (hw : ∀ e ∈ es, Fits w e.weight) :
    InputFits w (encode es) := by
  refine ⟨by simp only [length_encode]; fits, fun x hx => ?_⟩
  simp only [encode, encodeEdges, List.mem_cons, List.mem_flatMap,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | ⟨e, he, rfl | rfl | rfl⟩
  all_goals first | exact hw e he | fits

/-! ## Stride-3 Edge Memory -/

/-- Memory `mem` stores `es` in stride-3 `(u, v, weight)` layout starting at `base`. -/
@[expose] def HoldsEdges {n : ℕ} (base : ℕ) (es : List (WeightedEdge n ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, (hi : i < es.length) →
    mem (base + 3 * i) = es[i].u.val ∧
    mem (base + 3 * i + 1) = es[i].v.val ∧
    mem (base + 3 * i + 2) = es[i].weight

/-- Decode a stride-3 `HoldsEdges` layout from a flat `Block.HoldsList (encodeEdges es)`
layout. -/
theorem holdsEdges_of_holdsList {n : ℕ} {base : ℕ} {es : List (WeightedEdge n ℕ)}
    {mem : ℕ → ℕ} (h : Block.HoldsList base (encodeEdges es) mem) :
    HoldsEdges base es mem := by
  induction es generalizing base with
  | nil => exact fun _ hi => absurd hi (Nat.not_lt_zero _)
  | cons e tl ih =>
    simp only [encodeEdges_cons, Block.holdsList_cons_iff] at h
    rintro (_ | k) hi
    · simpa [Nat.add_assoc] using ⟨h.1, h.2.1, h.2.2.1⟩
    · simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
        ih h.2.2.2 k (by simpa using hi)

/-- Convert a stride-3 `HoldsEdges` layout into a flat `Block.HoldsList (encodeEdges es)`
layout. -/
theorem holdsList_of_holdsEdges {n : ℕ} {base : ℕ} {es : List (WeightedEdge n ℕ)}
    {mem : ℕ → ℕ} (h : HoldsEdges base es mem) :
    Block.HoldsList base (encodeEdges es) mem := by
  induction es generalizing base with
  | nil => exact Block.holdsList_nil _ _
  | cons e tl ih =>
    have h0 := h 0 (by simp)
    simp only [encodeEdges_cons, Block.holdsList_cons_iff, Nat.add_assoc]
    refine ⟨by simpa using h0.1, by simpa using h0.2.1, by simpa using h0.2.2, ih fun k hk => ?_⟩
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      h (k + 1) (Nat.succ_lt_succ hk)

/-- Framing lemma for `HoldsEdges` over `[base, base + 3 * es.length)`. -/
theorem holdsEdges_frame {n : ℕ} {base : ℕ} {es : List (WeightedEdge n ℕ)}
    {m₀ m₁ : ℕ → ℕ} (h : HoldsEdges base es m₀)
    (heq : ∀ a, base ≤ a → a < base + 3 * es.length → m₁ a = m₀ a) :
    HoldsEdges base es m₁ := fun i hi =>
  ⟨(heq _ (by omega) (by omega)).trans (h i hi).1,
    (heq _ (by omega) (by omega)).trans (h i hi).2.1,
    (heq _ (by omega) (by omega)).trans (h i hi).2.2⟩

/-- `Data.init (encode es)` stores `es` in stride-3 `HoldsEdges` layout starting at address
`3`. -/
theorem holdsEdges_init {r n : ℕ} (es : List (WeightedEdge n ℕ)) :
    HoldsEdges 3 es (Data.init (r := r) (encode es)).mem := by
  have h := Block.holdsList_init (r := r) (encode es)
  simp only [encode, Block.holdsList_cons_iff] at h
  exact holdsEdges_of_holdsList h.2.2

private theorem holdsEdges_append_singleton {n : ℕ} {base : ℕ} {es : List (WeightedEdge n ℕ)}
    {e : WeightedEdge n ℕ} {m : ℕ → ℕ} (h : HoldsEdges base es m)
    (hu : m (base + 3 * es.length) = e.u.val)
    (hv : m (base + 3 * es.length + 1) = e.v.val)
    (hw : m (base + 3 * es.length + 2) = e.weight) :
    HoldsEdges base (es ++ [e]) m := fun j hj => by
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by simpa using hj)) with hj_lt | rfl
  · simpa [List.getElem_append_left hj_lt] using h j hj_lt
  · simp [hu, hv, hw]

/-! ## Register File (`Fin 26`) and Structured Sub-Programs -/

namespace Reg

private abbrev zero : Fin 26 := 0
private abbrev one : Fin 26 := 1
private abbrev three : Fin 26 := 2
private abbrev nVerts : Fin 26 := 3
private abbrev mEdges : Fin 26 := 4
private abbrev edgeBase : Fin 26 := 5
private abbrev keyBase : Fin 26 := 6
private abbrev permBase : Fin 26 := 7
private abbrev bufBase : Fin 26 := 8
private abbrev ufBase : Fin 26 := 9
private abbrev ufTmp1 : Fin 26 := 10
/-- Output register holding the base address of the length-prefixed output edge list. -/
abbrev out : Fin 26 := 11
private abbrev ctr : Fin 26 := 12
private abbrev outWords : Fin 26 := 13
private abbrev uReg : Fin 26 := 14
private abbrev vReg : Fin 26 := 15
private abbrev wtReg : Fin 26 := 16
private abbrev ufAns : Fin 26 := 17
private abbrev ufZero : Fin 26 := 18
private abbrev ufOne : Fin 26 := 19
private abbrev addr : Fin 26 := 20
private abbrev tmp1 : Fin 26 := 21
private abbrev tmp2 : Fin 26 := 22
private abbrev ufCur : Fin 26 := 23
private abbrev ufPar : Fin 26 := 24
private abbrev ufFlag : Fin 26 := 25

end Reg

open Reg

/-- Register bank of `MergeSort.mergeSortPerm`: its four parameter registers are `mEdges`,
`keyBase`, `permBase` and `bufBase`; its scratch registers are `ctr` through `25`. -/
private def sortMap (r : Fin 18) : Fin 26 :=
  if r.val = 0 then mEdges
  else if r.val = 1 then keyBase
  else if r.val = 2 then permBase
  else if r.val = 3 then bufBase
  else ⟨r.val + 8, by omega⟩

private theorem sortMap_injective : Function.Injective sortMap := by decide

/-- Register bank of `DisjointSet.WordRAM.{initSetupCode, opCode}` inside `Fin 26`: persistent
`rBase`/`rLen` map to `ufBase`/`nVerts`, operation tags `rTag0`/`rTag1` map to `one`/`zero`
(selecting `Op.union`), operands `rArgX`/`rArgY` map to `uReg`/`vReg`, and scratch/output registers
occupy `ufTmp1` and `ufAns` through `ufFlag`. -/
private def ufMap (r : Fin 17) : Fin 26 :=
  match r.val with
  | 0 => bufBase
  | 1 => ufBase
  | 2 => nVerts
  | 3 => one
  | 4 => zero
  | 5 => uReg
  | 6 => vReg
  | 7 => ufAns
  | 8 => ufZero
  | 9 => ufOne
  | 10 => addr
  | 11 => tmp1
  | 12 => tmp2
  | 13 => ufCur
  | 14 => ufPar
  | 15 => ufFlag
  | _ => ufTmp1

private theorem ufMap_injective : Function.Injective ufMap := by decide

private def kruskalSetup : Code .standard 26 := ram[
  zero ← #0;
  one ← #1;
  three ← #3;
  nVerts ← *one;
  tmp1 ← #2;
  mEdges ← *tmp1;
  edgeBase ← #3;
  tmp1 ← mEdges + mEdges;
  tmp1 ← tmp1 + mEdges;
  keyBase ← edgeBase + tmp1;
  permBase ← keyBase + mEdges;
  bufBase ← permBase + mEdges;
  ufBase ← bufBase + mEdges;
  out ← ufBase + nVerts;
  out ← out + nVerts;
  out ← out + one ]

private def keyBody : Code .standard 26 := ram[
  tmp1 ← ctr + ctr;
  tmp1 ← tmp1 + ctr;
  addr ← edgeBase + tmp1;
  addr ← addr + one;
  addr ← addr + one;
  tmp2 ← *addr;
  addr ← keyBase + ctr;
  *addr ← tmp2;
  ctr ← ctr + one ]

private def keysCode : Code .standard 26 := ram[
  ctr ← #0;
  while ctr < mEdges do [ ⟪keyBody⟫ ] ]

private abbrev ufInitCode : Code .standard 26 :=
  (DisjointSet.WordRAM.initSetupCode.mapSimulates .exactStandard).rename ufMap

private abbrev ufUnionCode : Code .standard 26 :=
  (DisjointSet.WordRAM.opCode.mapSimulates .exactStandard).rename ufMap

private def loadScanEdge : Code .standard 26 := ram[
  addr ← permBase + ctr;
  tmp1 ← *addr;
  tmp2 ← tmp1 + tmp1;
  tmp2 ← tmp2 + tmp1;
  addr ← edgeBase + tmp2;
  uReg ← *addr;
  addr ← addr + one;
  vReg ← *addr;
  addr ← addr + one;
  wtReg ← *addr ]

private def emitIfMergedCode : Code .standard 26 := ram[
  if ufAns = one then [
    addr ← out + one;
    addr ← addr + outWords;
    *addr ← uReg;
    addr ← addr + one;
    *addr ← vReg;
    addr ← addr + one;
    *addr ← wtReg;
    outWords ← outWords + three
  ] else [
    ⟪.skip⟫
  ] ]

private def kruskalScanBody : Code .standard 26 :=
  .seq loadScanEdge
    (.seq ufUnionCode
      (.seq emitIfMergedCode (ram[ ctr ← ctr + one ])))

private def kruskalScanCode : Code .standard 26 := ram[
  outWords ← #0;
  ctr ← #0;
  while ctr < mEdges do [ ⟪kruskalScanBody⟫ ];
  *out ← outWords ]

/-- Structured deterministic Word-RAM Kruskal program over `Basis.standard`: setup, weight-key
extraction, stable index merge sort (`MergeSort.mergeSortPerm`), canonical disjoint-set
initialization (`DisjointSet.WordRAM.initSetupCode`), and the Kruskal scan invoking
`DisjointSet.WordRAM.opCode`. -/
def kruskalCode : Code .standard 26 :=
  .seq kruskalSetup
    (.seq keysCode
      (.seq (MergeSort.mergeSortPerm.rename sortMap) (.seq ufInitCode kruskalScanCode)))

/-- Compiled Word-RAM Kruskal program returning `encodeEdges (kruskalEdges es)` via
`ExecutesList`. -/
def kruskalProgram : Program .standard 26 := kruskalCode.program Reg.out

/-! ## Setup, Key Extraction, and Embedded Disjoint-Set Subroutines -/

private structure KruskalRegs (n m : ℕ) (x : Data 26) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  three_eq : x.regs three = 3
  nVerts_eq : x.regs nVerts = n
  mEdges_eq : x.regs mEdges = m
  edgeBase_eq : x.regs edgeBase = 3
  keyBase_eq : x.regs keyBase = 3 + 3 * m
  permBase_eq : x.regs permBase = 3 + 4 * m
  bufBase_eq : x.regs bufBase = 3 + 5 * m
  ufBase_eq : x.regs ufBase = 3 + 6 * m
  out_eq : x.regs out = 4 + 6 * m + 2 * n

private theorem kruskalSetup_exec {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hfit : Fits w (9 * es.length + 2 * n + 4)) :
    ∃ x₁ : Data 26, ExecWithin w kruskalSetup (Data.init (encode es)) x₁ 16 ∧
      x₁.mem = (Data.init (encode es) : Data 26).mem ∧
      KruskalRegs n es.length x₁ := by
  have hm1 : (Data.init (encode es) : Data 26).mem 1 = n := by simp [encode]
  have hm2 : (Data.init (encode es) : Data 26).mem 2 = es.length := by simp [encode]
  wram_exec [kruskalSetup, Data.init_regs, hm1, hm2]
  refine ⟨rfl, ?_⟩
  constructor <;> wram_simp <;> omega

private theorem keys_exec {w n : ℕ} (es : List (WeightedEdge n ℕ)) (x : Data 26)
    (hregs : KruskalRegs n es.length x) (hes : HoldsEdges 3 es x.mem)
    (hfit : Fits w (3 + 4 * es.length)) :
    ∃ y : Data 26, ExecWithin w keysCode x y (11 * es.length + 3) ∧
      Modifies (Block.mk (3 + 3 * es.length) es.length).footprint x.mem y.mem ∧
      Block.HoldsList (3 + 3 * es.length) (es.map WeightedEdge.weight) y.mem := by
  let I (s : ℕ) (v : Data 26) : Prop :=
    Modifies (Block.mk (3 + 3 * es.length) es.length).footprint x.mem v.mem ∧
    Block.HoldsList (3 + 3 * es.length) ((es.take s).map WeightedEdge.weight) v.mem
  wram_exec * [keysCode]
  wram_loop_count I limit es.length cost 9
  · exact ⟨Modifies.refl _ _, Block.holdsList_nil _ _⟩
  · intro s hs v m hidx ⟨hmod, hkeys⟩
    have hread : m (3 + (s + s + s) + 1 + 1) = es[s].weight := by
      rw [show 3 + (s + s + s) + 1 + 1 = 3 + 3 * s + 2 by omega]
      exact (Modifies.block_iff.mp hmod _ (by dsimp only; omega)).trans (hes s hs).2.2
    wram_exec * [keyBody, hidx, hread]
    refine ⟨by wram_simp, by mem_frame, ?_⟩
    simpa only [Data.set_mem, Data.write_mem, Data.havoc_mem, List.take_succ_eq_append_getElem hs,
      List.map_append, List.map_singleton, List.length_map, List.length_take,
      Nat.min_eq_left hs.le] using hkeys.append_one es[s].weight
  · intro v m _ ⟨hmod, hkeys⟩
    exact ⟨by omega, hmod, by simpa using hkeys⟩

private theorem ufInit_exec {w n m : ℕ} (x : Data 26)
    (hregs : KruskalRegs n m x) (hfit : Fits w (3 + 6 * m + 2 * n + 1))
    (hzero : ∀ i < n, x.mem (3 + 6 * m + 1 + n + i) = 0) :
    ∃ y : Data 26, ExecWithin w ufInitCode x y (5 * n + 6) ∧
      Modifies (Block.mk (3 + 6 * m) (2 * n + 1)).footprint x.mem y.mem ∧
      DisjointSet.WordRAM.MatchesState (3 + 6 * m) n (UnionFind.init n) y.mem := by
  obtain ⟨y, hy, _, _, hm, hmod⟩ := DisjointSet.WordRAM.initSetupCode_exec_of_zero
    (b := 3 + 6 * m) (n := n) hfit (x₁ := x.comap ufMap) hregs.ufBase_eq hregs.nVerts_eq hzero
  obtain ⟨z, hz, hzc, _⟩ := (hy.mapSimulates .exactStandard).rename_post_of_exec ufMap_injective
  exact ⟨z, hz, (congrArg Data.mem hzc).symm ▸ hmod, (congrArg Data.mem hzc).symm ▸ hm⟩

private theorem ufUnion_exec {w n m : ℕ} {p : Partition n} {st : UnionFind.State n}
    (u v : Fin n) (x : Data 26) (hfit : Fits w (3 + 6 * m + 2 * n + 1))
    (hregs : KruskalRegs n m x) (hu : x.regs uReg = u.val) (hv : x.regs vReg = v.val)
    (hm : DisjointSet.WordRAM.MatchesState (3 + 6 * m) n st x.mem)
    (hrep : UnionFind.Rep p st) :
    ∃ y : Data 26, ExecWithin w ufUnionCode x y
        (15 * (UnionFind.step st (.union u v)).trace + 21) ∧
      y.regs ufAns = (if !p.rel u v then 1 else 0) ∧
      DisjointSet.WordRAM.MatchesState (3 + 6 * m) n (UnionFind.step st (.union u v)).state y.mem ∧
      UnionFind.Rep (p.merge u v) (UnionFind.step st (.union u v)).state ∧
      Modifies (Block.mk (3 + 6 * m) (2 * n + 1)).footprint x.mem y.mem := by
  obtain ⟨y, hy, hdec, _, _, hmy, hrep', hmod⟩ := DisjointSet.WordRAM.opCode_exec_of_matches
    (b := 3 + 6 * m) (n := n) hfit (x := x.comap ufMap) (.union u v)
    hregs.ufBase_eq hregs.nVerts_eq hm hrep
    ⟨by simp [Data.comap, ufMap, hregs.zero_eq], by simp [Data.comap, ufMap, hregs.one_eq], hu, hv⟩
  obtain ⟨z, hz, hzc, _⟩ := (hy.mapSimulates .exactStandard).rename_post_of_exec ufMap_injective
  refine ⟨z, hz, ?_, (congrArg Data.mem hzc).symm ▸ hmy, hrep',
    (congrArg Data.mem hzc).symm ▸ hmod⟩
  rw [show z.regs ufAns = y.regs DisjointSet.WordRAM.Reg.rAns from
    congrFun (congrArg Data.regs hzc) DisjointSet.WordRAM.Reg.rAns]
  dsimp only [DisjointSet.WordRAM.decodeOp, spec, StateTransitionSpec.ofFn] at hdec
  split_ifs at hdec <;> simp_all

/-! ## Kruskal Scan with Amortized Inverse-Ackermann Potential -/

private structure ScanState (n : ℕ) where
  idx : ℕ
  part : Partition n
  uf : UnionFind.State n
  acc : List (WeightedEdge n ℕ)

private structure ScanInv {n : ℕ} (sorted : List (WeightedEdge n ℕ)) (m : ℕ)
    (x_mem : ℕ → ℕ) (st : ScanState n) (y : Data 26) : Prop where
  regs : KruskalRegs n m y
  ctr_eq : y.regs ctr = st.idx
  idx_le : st.idx ≤ m
  mod : Modifies (Block.mk (3 + 6 * m) (2 * n + 2 + 3 * m)).footprint x_mem y.mem
  uf_rep : UnionFind.Rep st.part st.uf
  uf_mem : DisjointSet.WordRAM.MatchesState (3 + 6 * m) n st.uf y.mem
  acc_mem : HoldsEdges (4 + 6 * m + 2 * n + 1) st.acc y.mem
  outWords_eq : y.regs outWords = 3 * st.acc.length
  acc_le : st.acc.length ≤ st.idx
  scan_eq : st.acc ++ kruskalScan st.part (sorted.drop st.idx) =
    kruskalScan (Partition.discrete n) sorted

private theorem kruskalScanBody_exec {w n : ℕ}
    (es sorted : List (WeightedEdge n ℕ)) (perm : List ℕ) (x_mem : ℕ → ℕ)
    (hsorted_len : sorted.length = es.length)
    (hperm_len : perm.length = es.length)
    (hperm_bound : ∀ i ∈ perm, i < es.length)
    (hsorted_eq : perm.filterMap (es[·]?) = sorted)
    (hes_mem : HoldsEdges 3 es x_mem)
    (hperm_mem : Block.HoldsList (3 + 4 * es.length) perm x_mem)
    (hfit : Fits w (9 * es.length + 2 * n + 4))
    (st : ScanState n) (y : Data 26) (hlt : st.idx < es.length)
    (hy : ScanInv sorted es.length x_mem st y) :
    let e := sorted[st.idx]'(by omega)
    let st' : ScanState n :=
      ⟨st.idx + 1, st.part.merge e.u e.v, (UnionFind.step st.uf (.union e.u e.v)).state,
        if !st.part.rel e.u e.v then st.acc ++ [e] else st.acc⟩
    ∃ z : Data 26, ExecWithin w kruskalScanBody y z
        (15 * (UnionFind.step st.uf (.union e.u e.v)).trace + 42) ∧
      ScanInv sorted es.length x_mem st' z := by
  intro e st'
  have hs_p : st.idx < perm.length := by omega
  have hi_lt : perm[st.idx] < es.length := hperm_bound _ (List.getElem_mem hs_p)
  have hpmap : sorted = perm.attach.map fun i => es[i.val]'(hperm_bound i.val i.property) := by
    rw [← hsorted_eq, ← List.filterMap_some (l := perm.attach.map _), List.filterMap_map]
    conv_lhs => rw [← List.attach_map_subtype_val (l := perm), List.filterMap_map]
    exact congrArg (List.filterMap · perm.attach) <|
      funext fun i => List.getElem?_eq_getElem (hperm_bound i.val i.property)
  have he_eq : e = es[perm[st.idx]] := by simp [e, hpmap]
  have hread_i : y.mem (3 + 4 * es.length + st.idx) = perm[st.idx] :=
    (Modifies.block_iff.mp hy.mod _ (by dsimp only; omega)).trans (hperm_mem.get st.idx hs_p)
  obtain ⟨heu, hev, hew⟩ := holdsEdges_frame hes_mem
    (fun a _ _ => Modifies.block_iff.mp hy.mod a (by dsimp only; omega)) _ hi_lt
  rw [← he_eq] at heu hev hew
  wram_exec * [kruskalScanBody, loadScanEdge, hy.ctr_eq, hy.regs.permBase_eq, hy.regs.edgeBase_eq,
    hy.regs.one_eq, hread_i, show perm[st.idx] + perm[st.idx] + perm[st.idx] = 3 * perm[st.idx] by
      omega,
    show 3 + 3 * perm[st.idx] + 1 + 1 = 3 + 3 * perm[st.idx] + 2 by omega, heu, hev, hew]
  wram_call (ufUnion_exec (m := es.length) e.u e.v _ (by fits) (by regs_frame)
      (by wram_simp) (by wram_simp) hy.uf_mem hy.uf_rep) framed
    with v₁ m₁ ⟨hans₁, huf₁, hrep₁, hmod₁⟩
  have hacc₁ : HoldsEdges (4 + 6 * es.length + 2 * n + 1) st.acc m₁ :=
    holdsEdges_frame hy.acc_mem fun a _ _ => by mem_frame
  have hscan := hy.scan_eq
  rw [List.drop_eq_getElem_cons (by omega : st.idx < sorted.length), kruskalScan_cons] at hscan
  have hout := hy.outWords_eq
  have hacc_le := hy.acc_le
  cases hrel : st.part.rel e.u e.v <;>
    (simp only [hrel, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hans₁
     wram_exec * [emitIfMergedCode, hans₁, hy.regs.one_eq, hy.regs.out_eq, hy.regs.three_eq,
       hout, hy.ctr_eq])
  all_goals
    refine ⟨by regs_frame, by wram_simp [st'], Nat.succ_le_of_lt hlt, by mem_frame, hrep₁,
      ⟨by mem_frame [huf₁.numComp_eq], fun i hi => by mem_frame [huf₁.parent_eq i hi],
        fun i hi => by mem_frame [huf₁.rank_eq i hi]⟩,
      ?_, by wram_simp [st', hrel, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_singleton]; omega,
      by simp [st', hrel]; omega, ?_⟩
  · simpa [st', hrel] using holdsEdges_append_singleton
      (holdsEdges_frame hacc₁ fun a _ _ => by mem_frame)
      (by mem_frame) (by mem_frame) (by mem_frame)
  · simpa [st', e, hrel, List.append_assoc] using hscan
  · simpa [st', hrel, Data.set_mem, Data.havoc_mem] using hacc₁
  · simpa [st', e, hrel, Partition.merge_of_rel hrel] using hscan

private theorem kruskalScan_exec {w n : ℕ}
    (es sorted : List (WeightedEdge n ℕ)) (perm : List ℕ) (yU : Data 26)
    (hsorted_len : sorted.length = es.length)
    (hperm_len : perm.length = es.length)
    (hperm_bound : ∀ i ∈ perm, i < es.length)
    (hsorted_eq : perm.filterMap (es[·]?) = sorted)
    (hfit : Fits w (9 * es.length + 2 * n + 4))
    (hregs : KruskalRegs n es.length yU)
    (hes_mem : HoldsEdges 3 es yU.mem)
    (hperm_mem : Block.HoldsList (3 + 4 * es.length) perm yU.mem)
    (huf_init : DisjointSet.WordRAM.MatchesState (3 + 6 * es.length) n (UnionFind.init n) yU.mem) :
    ∃ yF : Data 26,
      ExecWithin w kruskalScanCode yU yF
        (75 * es.length * Nat.inverseAckermannTwo es.length n + 74 * es.length + 5) ∧
      Modifies (Block.mk (3 + 6 * es.length) (2 * n + 2 + 3 * es.length)).footprint yU.mem yF.mem ∧
      outputList yF.mem (yF.regs out) =
        encodeEdges (kruskalScan (Partition.discrete n) sorted) := by
  let d := es.length / n + 1
  let pot (st : UnionFind.State n) : ℕ :=
    if es.length < n then UnionFind.tarjanPotential n (Partition.discrete n) st
    else UnionFind.tarjanPotentialAt d n (Partition.discrete n) st
  let C : ℕ :=
    if es.length < n then 5 * Nat.inverseAckermann n + 2
    else 3 * Nat.inverseAckermannAt d n + 2
  have hbudget : es.length * (15 * C + 44) + 15 * pot (UnionFind.init n) ≤
      75 * es.length * Nat.inverseAckermannTwo es.length n + 74 * es.length := by
    dsimp only [pot, C]
    split_ifs with hlt
    · rw [UnionFind.tarjanPotential_init, ← Nat.inverseAckermannTwo_of_lt hlt]
      exact le_of_eq (by ring)
    · rw [UnionFind.tarjanPotentialAt_init]
      exact (le_of_eq (by dsimp only [d, Nat.inverseAckermannTwo]; ring)).trans
        ((DisjointSet.WordRAM.tarjan_two_param_combine es.length n 23 (by omega)).trans
          (le_of_eq (by ring)))
  wram_exec * [kruskalScanCode]
  let st₀ : ScanState n := ⟨0, Partition.discrete n, UnionFind.init n, []⟩
  refine WP.of_loop_potential_state (ScanInv sorted es.length yU.mem)
    (fun st => (es.length - st.idx) * (15 * C + 44) + 15 * pot st.uf)
    (fun st y hy hc => ?_) (s := st₀)
    ⟨by regs_frame, by wram_simp [st₀], Nat.zero_le _, Modifies.refl _ _,
      UnionFind.rep_init n, huf_init, fun _ hi => absurd hi (Nat.not_lt_zero _),
      by wram_simp [st₀, List.length_nil], Nat.zero_le _, by simp [st₀]⟩
    fun st y hy hstop => ?_
  · have hlt : st.idx < es.length := by
      simpa only [Cond.holds_lt, hy.ctr_eq, hy.regs.mEdges_eq] using hc
    obtain ⟨z, hz, hinv'⟩ := kruskalScanBody_exec es sorted perm yU.mem hsorted_len hperm_len
      hperm_bound hsorted_eq hes_mem hperm_mem hfit st y hlt hy
    refine ⟨_, z, _, hz, hinv', ?_⟩
    dsimp only
    set op : Op n := .union (sorted[st.idx]'(by omega)).u (sorted[st.idx]'(by omega)).v
    have hpot :
        (UnionFind.step st.uf op).trace + pot (UnionFind.step st.uf op).state ≤ C + pot st.uf := by
      dsimp only [pot, C]
      split_ifs
      · exact DisjointSet.WordRAM.tarjan_step_ineq n st.part st.uf _ hy.uf_rep
      · exact DisjointSet.WordRAM.tarjanAt_step_ineq d n st.part st.uf _ hy.uf_rep
    rw [show es.length - st.idx = (es.length - (st.idx + 1)) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega
  · have hend : st.idx = es.length := Nat.le_antisymm hy.idx_le
      (Nat.le_of_not_lt (by simpa only [Cond.holds_lt, hy.ctr_eq, hy.regs.mEdges_eq] using hstop))
    have hscan_end : st.acc = kruskalScan (Partition.discrete n) sorted := by
      simpa [hend, ← hsorted_len] using hy.scan_eq
    have hacc_le : st.acc.length ≤ es.length := hend ▸ hy.acc_le
    wram_exec * [hy.regs.out_eq, hy.outWords_eq]
    refine ⟨by simp only [st₀, Nat.sub_zero]; omega, by mem_frame [hy.mod], ?_⟩
    wram_simp [Data.write_mem, hy.regs.out_eq, outputList_eq_iff, ← hscan_end, length_encodeEdges]
    exact ⟨by update_simp,
      (holdsList_of_holdsEdges hy.acc_mem).frame fun a _ _ => by update_simp⟩

/-! ## End-to-End `kruskalProgram_spec` and `SimpleGraph` Specialization -/

/-- Structured `ExecWithin` specification of `kruskalCode`: at any word width `w` satisfying
`Fits w (9 * m + 2 * n + 4)` and `∀ e ∈ es, Fits w e.weight`, halts within
`52 * m * Nat.clog 2 m + 75 * m * Nat.inverseAckermannTwo m n + 90 * m + 5 * n + 37` instructions
in a `w`-bounded state `yF`, preserves the input words `Block.HoldsList 1 (encode es) yF.mem`, and
writes `encodeEdges (kruskalEdges es)` as a length-prefixed list at `yF.regs Reg.out`. -/
theorem kruskalCode_exec {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hfit : Fits w (9 * es.length + 2 * n + 4))
    (hweights : ∀ e ∈ es, Fits w e.weight) :
    ∃ yF : Data 26,
      ExecWithin w kruskalCode (Data.init (encode es)) yF
        (52 * es.length * Nat.clog 2 es.length +
          75 * es.length * Nat.inverseAckermannTwo es.length n +
          90 * es.length + 5 * n + 37) ∧
      yF.Bounded w ∧
      Block.HoldsList 1 (encode es) yF.mem ∧
      yF.regs Reg.out = 4 + 6 * es.length + 2 * n ∧
      outputList yF.mem (yF.regs Reg.out) = encodeEdges (kruskalEdges es) := by
  refine WP.exists_execWithin
    (WP.bounded (Data.Bounded.init (inputFits_encode es hfit hweights)) ?_)
  unfold kruskalCode
  wram_call (kruskalSetup_exec es hfit) framed with v₁ m₁ ⟨hm₁, hregs₁⟩
  have hes₁ : HoldsEdges 3 es m₁ := hm₁ ▸ holdsEdges_init es
  wram_call (keys_exec es _ hregs₁ ..) framed [hes₁] with vK mK ⟨hmodK, hkeys⟩
  wram_call (MergeSort.mergeSortPerm_exec (kb := 3 + 3 * es.length) (pb := 3 + 4 * es.length)
      (bb := 3 + 5 * es.length) (es.map WeightedEdge.weight)) renamed sortMap_injective
      [List.length_map] with yS ⟨⟨perm, hmodS, hperm_mem, hperm_range, hperm_stable, _,
        hySm, hySkb, hySpb, hySbb⟩, hout_sort⟩
  case hn => exact (List.length_map _).symm ▸ by regs_frame
  simp only [List.length_map] at hmodS hperm_range hySm
  have hzeroS (i : ℕ) (hi : i < n) : yS.mem (3 + 6 * es.length + 1 + n + i) = 0 :=
    (show yS.mem _ = m₁ _ by mem_frame).trans <|
      hm₁ ▸ Data.init_mem_of_length_lt (by simp only [length_encode]; omega)
  wram_call (ufInit_exec yS (by regs_frame) (by fits) hzeroS) framed with vU mU ⟨hmodU, huf_init⟩
  have hperm_len : perm.length = es.length := by simpa using hperm_range.length_eq
  wram_call (kruskalScan_exec es (sortEdges es) perm _ (sortEdges_length es) hperm_len
      (fun i hi => List.mem_range.mp (hperm_range.subset hi))
      (MergeSort.filterMap_getElem?_eq_mergeSort es WeightedEdge.weight hperm_range hperm_stable)
      hfit (by regs_frame)
      (holdsEdges_frame hes₁ fun a _ _ => by mem_frame)
      (hperm_mem.frame fun a _ _ => by mem_frame)
      (by simpa only [Data.havoc_mem] using huf_init)) framed
    with vF mF ⟨hmodF, houtF⟩
  intro hbound
  have hlen := length_encode es
  exact ⟨by simp only [List.length_map]; omega, hbound,
    (Block.holdsList_init (encode es)).frame fun a _ _ => by mem_frame,
    by regs_frame, houtF⟩

/-- **`O(m log m + m α(m, n) + n)` Word-RAM Kruskal Minimum Spanning Forest Theorem**
([Kruskal1956]; [CLRS2009], Section 23.2, `MST-KRUSKAL`; [Tarjan1975]): on any weighted undirected
multigraph `es : List (WeightedEdge n ℕ)` (`m = es.length`) encoded in `State.init (encode es)` at
word width `w` satisfying `Fits w (9 * m + 2 * n + 4)` and `∀ e ∈ es, Fits w e.weight` (which
together imply `InputFits w (encode es)` via `inputFits_encode`, ensuring `Data.Bounded w`
throughout the run via `Runs.bounded_init`), `kruskalProgram` halts within
`52 * m * Nat.clog 2 m + 75 * m * Nat.inverseAckermannTwo m n + 90 * m + 5 * n + 38` instructions
and outputs `encodeEdges (kruskalEdges es)` via `ExecutesList`, where `kruskalEdges es` is a
minimum-weight spanning forest of `es` (`kruskalEdges_isMinSpanningForest`), a minimum spanning
tree when `(edgePartition es).numComponents = 1` (`kruskalEdges_isMinSpanningTree`), and
`encodeEdges` is injective (`encodeEdges_injective`). -/
theorem kruskalProgram_spec {w n : ℕ} (es : List (WeightedEdge n ℕ))
    (hfit : Fits w (9 * es.length + 2 * n + 4))
    (hweights : ∀ e ∈ es, Fits w e.weight) :
    ∃ steps : ℕ,
      ExecutesList w kruskalProgram (.init (encode es)) (encodeEdges (kruskalEdges es)) steps ∧
      steps ≤ 52 * es.length * Nat.clog 2 es.length +
        75 * es.length * Nat.inverseAckermannTwo es.length n +
        90 * es.length + 5 * n + 38 ∧
      IsMinSpanningForest es (kruskalEdges es) := by
  obtain ⟨yF, ⟨t_exact, ht_le, hex_code⟩, _, _, hyFop, houtF⟩ := kruskalCode_exec es hfit hweights
  have hlen_le : (kruskalEdges es).length ≤ es.length :=
    (kruskalScan_sublist _ _).length_le.trans (sortEdges_length es).le
  refine ⟨t_exact + 1, ?_, by omega, kruskalEdges_isMinSpanningForest es⟩
  rw [kruskalProgram, ← houtF]
  exact hex_code.executesList Reg.out (by rw [houtF, hyFop, length_encodeEdges]; fits)

/-- **`SimpleGraph (Fin n)` Specialization of Word-RAM Kruskal**: on the pre-encoded canonical
`|E|`-edge list `encode (graphEdges G wt)` (`|E| = G.edgeFinset.card`) of `G : SimpleGraph (Fin n)`
weighted by `wt : Sym2 (Fin n) → ℕ`, at word width `w` satisfying `Fits w (9 * |E| + 2 * n + 4)`
and `∀ e ∈ G.edgeFinset, Fits w (wt e)` (ensuring `InputFits w (encode (graphEdges G wt))` via
`inputFits_encode`), `kruskalProgram` halts within
`52 * |E| * Nat.clog 2 |E| + 75 * |E| * Nat.inverseAckermannTwo |E| n + 90 * |E| + 5 * n + 38`
instructions outputting `encodeEdges (kruskalGraph G wt)`, whose spanned simple graph is a minimum
spanning tree of `G` when `G.Connected`. -/
theorem kruskalProgram_graphEdges_spec {w n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (wt : Sym2 (Fin n) → ℕ)
    (hfit : Fits w (9 * G.edgeFinset.card + 2 * n + 4))
    (hweights : ∀ e ∈ G.edgeFinset, Fits w (wt e)) :
    ∃ steps : ℕ,
      ExecutesList w kruskalProgram (.init (encode (graphEdges G wt)))
        (encodeEdges (kruskalGraph G wt)) steps ∧
      steps ≤ 52 * G.edgeFinset.card * Nat.clog 2 G.edgeFinset.card +
        75 * G.edgeFinset.card * Nat.inverseAckermannTwo G.edgeFinset.card n +
        90 * G.edgeFinset.card + 5 * n + 38 ∧
      (G.Connected → G.IsMST wt (toSimpleGraph (kruskalGraph G wt))) := by
  obtain ⟨steps, hex, hst, _⟩ := kruskalProgram_spec (graphEdges G wt) (by rwa [length_graphEdges])
    fun e he => by
      obtain ⟨_, hadj, hwt⟩ := (mem_graphEdges G wt e).mp he
      exact hwt ▸ hweights s(e.u, e.v) (SimpleGraph.mem_edgeFinset.mpr hadj)
  exact ⟨steps, hex, by rwa [length_graphEdges] at hst, fun hconn => kruskalGraph_isMST hconn wt⟩

end Cslib.Algorithms.WordRAM.Kruskal
