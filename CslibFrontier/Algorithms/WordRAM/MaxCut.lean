/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxCut.Derandomized
public import CslibFrontier.Computability.WordRAM.Compile
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.UpdateSimp

/-!
# Deterministic `1/2`-approximation for weighted `MaxCut` on the word RAM

Implements the method of conditional expectations for weighted multigraph `MaxCut` on a
deterministic `Basis.standard` word RAM (`Cslib.WordRAM.Code .standard 18`).

## Memory layout and algorithm

On an `n`-vertex weighted multigraph `edges : List WeightedEdge` (`m = edges.length`) whose
endpoints satisfy `e.u < n` and `e.v < n`, `Data.init (encode n edges)` stores:

* cell `0`: total input word length `2 + 3 * m`;
* cell `1`: vertex count `n`;
* cell `2`: edge count `m`;
* `[3, 3 + 3 * m)`: flat triples `[u₀, v₀, w₀, u₁, v₁, w₁, ...]`.

The scratch array `[3 + 3 * m, 3 + 3 * m + n)` stores the chosen vertex sides `0` (`false`) or `1`
(`true`). For each vertex `z = 0, …, n - 1` in order, the inner scan walks the `m` edges and
accumulates:

* `w0`: total weight of edges between `z` and an earlier vertex `u < z` currently on side `1`
  (edges cut if `z` is placed on side `0`), and
* `w1`: total weight of edges between `z` and an earlier vertex `u < z` currently on side `0`
  (edges cut if `z` is placed on side `1`).

Self-loops (`u = v = z`) are ignored, and edges with an endpoint `> z` remain balanced between both
sides under conditional expectations. Placing `z` on the larger-gain side (`1` when `w0 ≤ w1`, `0`
when `w1 < w0`) adds `max w0 w1 ≥ (w0 + w1) / 2` to `Reg.cutWt`, maintaining that twice the cut
weight on edges inside `{0, …, z - 1}` is at least the total non-loop weight inside
`{0, …, z - 1}`.

At `z = n`, all endpoints lie below `n`, so `maxCutCode` halts within
`maxCutTime n m = n * (20 * m + 15) + 12` (`O(|V| |E| + |V|)`) instructions with `Reg.cutWt`
holding `cutWeight edges side` and `nonLoopWeight edges ≤ 2 * cutWeight edges side`, giving a
certified deterministic `1 / 2`-approximation against every cut `τ : ℕ → Bool`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MaxCut.encodeEdges`, `encode`: flat word-list encoding of `(n, edges)`.
* `Cslib.Algorithms.WordRAM.MaxCut.wordBound`: sufficient word-size bound
  `3 + 3 * edges.length + n + totalWeight edges`.
* `Cslib.Algorithms.WordRAM.MaxCut.sideAt`: cut indicator `ℕ → Bool` read from memory.
* `Cslib.Algorithms.WordRAM.MaxCut.Reg.cutWt`: output register holding the achieved cut weight.
* `Cslib.Algorithms.WordRAM.MaxCut.maxCutCode`, `maxCutProgram`: structured and compiled word-RAM
  `1 / 2`-approximation algorithm for weighted `MaxCut`.
* `Cslib.Algorithms.WordRAM.MaxCut.maxCutTime`: explicit `O(n * m + n)` instruction bound.

## Main results

* `Cslib.Algorithms.WordRAM.MaxCut.inputFits_encode`: `InputFits` certificate for `encode n edges`
  whenever all endpoints lie below `n` and `Fits w (wordBound n edges)`.
* `Cslib.Algorithms.WordRAM.MaxCut.maxCutCode_spec`: structured execution within
  `maxCutTime n edges.length` instructions computing `side` and `cutWeight edges side` with
  `nonLoopWeight edges ≤ 2 * cutWeight edges side` and
  `∀ τ, cutWeight edges τ ≤ 2 * cutWeight edges side`.
* `Cslib.Algorithms.WordRAM.MaxCut.maxCutProgram_spec`: compiled `Program .standard 18` halting
  certificate (`Executes`) within `maxCutTime n edges.length + 1` instructions returning a cut
  weight at least half of `nonLoopWeight edges` (and at least half of every cut `τ`).

## References

* [M. Mitzenmacher and E. Upfal, *Probability and Computing*][MitzenmacherUpfal2017]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*,
  Sections 5.1–5.2][WilliamsonShmoys2011]
-/

public section

namespace Cslib.Algorithms.WordRAM.MaxCut

open Cslib.Complexity.MaxCut
open Cslib.Algorithms.Lean.MaxCut (totalWeight nonLoopWeight cutWeight_le_nonLoopWeight)
open Cslib.WordRAM Cslib.WordRAM.Block

/-! ### Input encoding and memory views -/

/-- Flat `[u, v, weight]` word list for a list of weighted edges. -/
@[expose] def encodeEdges (edges : List WeightedEdge) : List ℕ :=
  edges.flatMap fun e => [e.u, e.v, e.weight]

@[simp] theorem length_encodeEdges (edges : List WeightedEdge) :
    (encodeEdges edges).length = 3 * edges.length := by
  simp [encodeEdges, List.length_flatMap, Nat.mul_comm]

theorem getElem_encodeEdges (edges : List WeightedEdge) (i : ℕ) (hi : i < edges.length) :
    have _ : 3 * i < (encodeEdges edges).length := by rw [length_encodeEdges]; omega
    have _ : 3 * i + 1 < (encodeEdges edges).length := by rw [length_encodeEdges]; omega
    have _ : 3 * i + 2 < (encodeEdges edges).length := by rw [length_encodeEdges]; omega
    (encodeEdges edges)[3 * i] = edges[i].u ∧
      (encodeEdges edges)[3 * i + 1] = edges[i].v ∧
      (encodeEdges edges)[3 * i + 2] = edges[i].weight := by
  have hget (j : ℕ) (hj : j < 3) :
      (encodeEdges edges)[3 * i + j]'(by simp only [length_encodeEdges]; omega) =
        ([edges[i].u, edges[i].v, edges[i].weight])[j] := by
    have h : (encodeEdges edges)[i * 3 + j]? = ([edges[i].u, edges[i].v, edges[i].weight])[j]? :=
      List.getElem?_flatMap_mul_add edges (fun e => [e.u, e.v, e.weight]) 3 (fun _ _ => rfl) hi hj
    rw [Nat.mul_comm i 3, List.getElem?_eq_getElem (by simp only [length_encodeEdges]; omega),
      List.getElem?_eq_getElem hj] at h
    exact Option.some.inj h
  exact ⟨hget 0 (by decide), hget 1 (by decide), hget 2 (by decide)⟩

/-- Full input word list `[n, edges.length, u₀, v₀, w₀, ...]` for `maxCutProgram`. -/
@[expose] def encode (n : ℕ) (edges : List WeightedEdge) : List ℕ :=
  n :: edges.length :: encodeEdges edges

@[simp] theorem length_encode (n : ℕ) (edges : List WeightedEdge) :
    (encode n edges).length = 2 + 3 * edges.length := by
  simp [encode]; omega

/-- Sufficient upper bound on every constant, vertex/edge counter, memory address and accumulated
cut weight computed during `maxCutProgram`. -/
@[expose, wram_arith] def wordBound (n : ℕ) (edges : List WeightedEdge) : ℕ :=
  3 + 3 * edges.length + n + totalWeight edges

/-- Every word of `encode n edges` and `(encode n edges).length` fit in width `w` whenever all
endpoints lie below `n` and `Fits w (wordBound n edges)`. -/
theorem inputFits_encode {w n : ℕ} {edges : List WeightedEdge}
    (hends : ∀ e ∈ edges, e.u < n ∧ e.v < n)
    (hw : Fits w (wordBound n edges)) :
    InputFits w (encode n edges) := by
  unfold wordBound at hw
  refine ⟨by simp only [length_encode]; fits, fun v hv => ?_⟩
  simp only [encode, encodeEdges, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | ⟨e, he, h⟩
  · fits
  · fits
  · rcases h with rfl | rfl | rfl <;>
      fits [(hends e he).1, (hends e he).2,
        show e.weight ≤ totalWeight edges from List.le_sum_of_mem (List.mem_map_of_mem he)]

/-- Cut indicator read from `n` cells starting at `base` (`true` iff `u < n` and cell `base + u`
contains `1`). -/
@[expose] def sideAt (mem : ℕ → ℕ) (base n : ℕ) (u : ℕ) : Bool :=
  decide (u < n ∧ mem (base + u) = 1)

/-! ### Prefix conditional-expectation invariants -/

private def belowVertex (z : ℕ) (e : WeightedEdge) : Bool :=
  decide (e.u < z ∧ e.v < z)

/-- Partner endpoint of `z` in `e`, defaulting to `z` when `e` is not incident to `z` (so the `< z`
guard evaluates to `false`). -/
private def otherEndpoint (z : ℕ) (e : WeightedEdge) : ℕ :=
  if e.u = z then e.v else if e.v = z then e.u else z

private def edgeGain (side : ℕ → Bool) (z : ℕ) (b : Bool) (e : WeightedEdge) : ℕ :=
  if otherEndpoint z e < z then (if side (otherEndpoint z e) != b then e.weight else 0) else 0

private def listGain (side : ℕ → Bool) (z : ℕ) (b : Bool) (edges : List WeightedEdge) : ℕ :=
  (edges.map (edgeGain side z b)).sum

private theorem listGain_take_succ (side : ℕ → Bool) (z : ℕ) (b : Bool)
    {edges : List WeightedEdge} {i : ℕ} (hi : i < edges.length) :
    listGain side z b (edges.take (i + 1)) =
      listGain side z b (edges.take i) + edgeGain side z b edges[i] := by
  rw [listGain, listGain, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton]

private theorem listGain_take_add_weight_le (side : ℕ → Bool) (z : ℕ) (b : Bool)
    {edges : List WeightedEdge} {i : ℕ} (hi : i < edges.length) :
    listGain side z b (edges.take i) + edges[i].weight ≤ totalWeight edges := by
  have h1 : listGain side z b (edges.take i) ≤ (edges.take i |>.map WeightedEdge.weight).sum :=
    List.sum_le_sum fun e _ => by dsimp only [edgeGain]; split_ifs <;> omega
  have h2 := ((List.take_sublist (i + 1) edges).map WeightedEdge.weight).sum_le_sum
    fun _ _ => Nat.zero_le _
  simp only [totalWeight, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
    List.map_singleton, List.sum_singleton] at h2 ⊢; omega

private theorem nonLoop_belowVertex_succ (side : ℕ → Bool) (z : ℕ) :
    ∀ edges : List WeightedEdge,
      nonLoopWeight (edges.filter (belowVertex (z + 1))) =
        nonLoopWeight (edges.filter (belowVertex z)) +
          listGain side z false edges + listGain side z true edges
  | [] => rfl
  | e :: es => by
    have ih := nonLoop_belowVertex_succ side z es
    simp only [List.filter_cons, List.map_cons, List.sum_cons, nonLoopWeight, listGain,
      belowVertex, edgeGain, otherEndpoint] at ih ⊢; grind

private theorem cutWeight_belowVertex_succ {side side' : ℕ → Bool} {z : ℕ} {b : Bool}
    (hprev : ∀ u < z, side' u = side u) (hz : side' z = b) :
    ∀ edges : List WeightedEdge,
      cutWeight (edges.filter (belowVertex (z + 1))) side' =
        cutWeight (edges.filter (belowVertex z)) side + listGain side z b edges
  | [] => rfl
  | e :: es => by
    have ih := cutWeight_belowVertex_succ hprev hz es
    simp only [List.filter_cons, List.map_cons, List.sum_cons, cutWeight, crosses, listGain,
      belowVertex, edgeGain, otherEndpoint] at ih ⊢; grind

/-! ### Registers and word-RAM program -/

namespace Reg

private abbrev zero : Fin 18 := 0
private abbrev one : Fin 18 := 1
private abbrev three : Fin 18 := 2
private abbrev nReg : Fin 18 := 3
private abbrev mReg : Fin 18 := 4
private abbrev sideBase : Fin 18 := 5
private abbrev vIdx : Fin 18 := 6
/-- Output register holding the accumulated cut weight. -/
abbrev cutWt : Fin 18 := 7
private abbrev w0 : Fin 18 := 8
private abbrev w1 : Fin 18 := 9
private abbrev eIdx : Fin 18 := 10
private abbrev ePtr : Fin 18 := 11
private abbrev uReg : Fin 18 := 12
private abbrev vReg : Fin 18 := 13
private abbrev wtReg : Fin 18 := 14
private abbrev addr : Fin 18 := 15
private abbrev sVal : Fin 18 := 16
private abbrev chosen : Fin 18 := 17

end Reg

open Reg

private def setupCode : Code .standard 18 := ram[
  zero ← #0;
  one ← #1;
  three ← #3;
  nReg ← *one;
  addr ← #2;
  mReg ← *addr;
  sVal ← three * mReg;
  sideBase ← three + sVal;
  vIdx ← zero;
  cutWt ← zero ]

private def selectOtherCode : Code .standard 18 := ram[
  if uReg = vIdx then [
    sVal ← vReg
  ] else [
    if vReg = vIdx then [
      sVal ← uReg
    ] else [
      sVal ← vIdx
    ]
  ] ]

private def accumOtherCode : Code .standard 18 := ram[
  if sVal < vIdx then [
    addr ← sideBase + sVal;
    sVal ← *addr;
    if sVal = one then [ w0 ← w0 + wtReg ] else [ w1 ← w1 + wtReg ]
  ] else [
    addr ← zero
  ] ]

private def edgeScanBody : Code .standard 18 := ram[
  uReg ← *ePtr;
  addr ← ePtr + one;
  vReg ← *addr;
  addr ← addr + one;
  wtReg ← *addr;
  ⟪selectOtherCode⟫;
  ⟪accumOtherCode⟫;
  ePtr ← ePtr + three;
  eIdx ← eIdx + one ]

private def edgeScanLoop : Code .standard 18 :=
  .loop (.lt eIdx mReg) edgeScanBody

private def chooseSideCode : Code .standard 18 := ram[
  if w1 < w0 then [
    chosen ← zero;
    cutWt ← cutWt + w0
  ] else [
    chosen ← one;
    cutWt ← cutWt + w1
  ] ]

private def vertexBody : Code .standard 18 := ram[
  w0 ← zero;
  w1 ← zero;
  eIdx ← zero;
  ePtr ← three;
  ⟪edgeScanLoop⟫;
  ⟪chooseSideCode⟫;
  addr ← sideBase + vIdx;
  *addr ← chosen;
  vIdx ← vIdx + one ]

private def vertexLoop : Code .standard 18 :=
  .loop (.lt vIdx nReg) vertexBody

/-- Complete structured conditional-expectations `MaxCut` program. -/
def maxCutCode : Code .standard 18 := ram[
  ⟪setupCode⟫;
  ⟪vertexLoop⟫ ]

/-- Compiled flat `Program .standard 18` halting with the achieved cut weight in `Reg.cutWt`. -/
def maxCutProgram : Program .standard 18 :=
  maxCutCode.program cutWt

/-- Instruction budget of `maxCutCode` on `n` vertices and `m` edges (`O(n * m + n)`). -/
@[expose] def maxCutTime (n m : ℕ) : ℕ :=
  n * (20 * m + 15) + 12

/-! ### Correctness and instruction-count proof -/

private structure Frame (n : ℕ) (edges : List WeightedEdge) (x : Data 18) : Prop where
  zero_eq : x.regs zero = 0
  one_eq : x.regs one = 1
  three_eq : x.regs three = 3
  nReg_eq : x.regs nReg = n
  mReg_eq : x.regs mReg = edges.length
  sideBase_eq : x.regs sideBase = 3 + 3 * edges.length
  hedges : HoldsList 3 (encodeEdges edges) x.mem

private theorem selectOtherCode_spec {w z : ℕ} (e : WeightedEdge) {y : Data 18}
    (hvIdx : y.regs vIdx = z) (hu : y.regs uReg = e.u) (hv : y.regs vReg = e.v) :
    ∃ y', ExecWithin w selectOtherCode y y' 5 ∧
      y'.mem = y.mem ∧
      y'.regs sVal = otherEndpoint z e := by
  wram_exec * [selectOtherCode] <;> exact ⟨rfl, by wram_simp *; grind [otherEndpoint]⟩

private theorem accumOtherCode_spec {w n z : ℕ} {edges : List WeightedEdge}
    (e : WeightedEdge) {y : Data 18}
    (hz : z < n)
    (hz0 : y.regs zero = 0) (ho1 : y.regs one = 1)
    (hsBase : y.regs sideBase = 3 + 3 * edges.length)
    (hvIdx : y.regs vIdx = z)
    (hwt : y.regs wtReg = e.weight)
    (hsVal : y.regs sVal = otherEndpoint z e)
    (hle0 : y.regs w0 + e.weight ≤ totalWeight edges)
    (hle1 : y.regs w1 + e.weight ≤ totalWeight edges)
    (hw : Fits w (wordBound n edges)) :
    ∃ y', ExecWithin w accumOtherCode y y' 6 ∧
      y'.mem = y.mem ∧
      y'.regs w0 = y.regs w0 + edgeGain (sideAt y.mem (3 + 3 * edges.length) n) z false e ∧
      y'.regs w1 = y.regs w1 + edgeGain (sideAt y.mem (3 + 3 * edges.length) n) z true e := by
  wram_exec * [accumOtherCode] <;>
    exact ⟨rfl, by wram_simp *; grind [edgeGain, sideAt], by wram_simp *; grind [edgeGain, sideAt]⟩

private theorem edgeScanLoop_spec {w n z : ℕ} {edges : List WeightedEdge} {x : Data 18}
    (hx : Frame n edges x) (hz : z < n) (hvIdx : x.regs vIdx = z)
    (hw0 : x.regs w0 = 0) (hw1 : x.regs w1 = 0)
    (heIdx : x.regs eIdx = 0) (hePtr : x.regs ePtr = 3)
    (hw : Fits w (wordBound n edges)) :
    ∃ y, ExecWithin w edgeScanLoop x y (20 * edges.length + 2) ∧
      y.mem = x.mem ∧
      y.regs w0 = listGain (sideAt x.mem (3 + 3 * edges.length) n) z false edges ∧
      y.regs w1 = listGain (sideAt x.mem (3 + 3 * edges.length) n) z true edges := by
  let side := sideAt x.mem (3 + 3 * edges.length) n
  let P (i : ℕ) (y : Data 18) : Prop :=
    y.mem = x.mem ∧ y.regs ePtr = 3 + 3 * i ∧
      y.regs w0 = listGain side z false (edges.take i) ∧
      y.regs w1 = listGain side z true (edges.take i)
  unfold edgeScanLoop
  wram_loop_count P limit edges.length cost 18 [hx.mReg_eq, heIdx]
  · simp [hePtr, hw0, hw1, listGain]
  · rintro i hi v _ hi_eq ⟨rfl, hePtr_y, hyw0_y, hyw1_y⟩
    have hg (k : ℕ) (hk : k < 3) : x.mem (3 + 3 * i + k) =
        (encodeEdges edges)[3 * i + k]'(by simp only [length_encodeEdges]; omega) :=
      Nat.add_assoc 3 (3 * i) k ▸ hx.hedges.get _ (by simp only [length_encodeEdges]; omega)
    obtain ⟨hu_e, hv_e, hw_e⟩ := getElem_encodeEdges edges i hi
    wram_exec * [edgeScanBody, hx.one_eq, hePtr_y, (Nat.add_zero _ ▸ hg 0 (by decide)).trans hu_e,
      (hg 1 (by decide)).trans hv_e, (hg 2 (by decide)).trans hw_e]
    wram_call (selectOtherCode_spec (w := w) (z := z) edges[i] ..) framed [hvIdx]
      with v₁ _ ⟨rfl, hy₁_sVal⟩
    wram_call (accumOtherCode_spec (edges := edges) edges[i] hz ..) framed
      [hx.zero_eq, hx.one_eq, hx.sideBase_eq, hvIdx, hy₁_sVal, hyw0_y, hyw1_y, hw,
        listGain_take_add_weight_le side z false hi, listGain_take_add_weight_le side z true hi]
      with v₂ _ ⟨rfl, hy₂_w0, hy₂_w1⟩
    wram_exec * [hePtr_y, hx.three_eq, hi_eq, hx.one_eq]
    wram_simp [hy₂_w0, hy₂_w1, listGain_take_succ side z false hi,
      listGain_take_succ side z true hi, side]; omega
  · intro v m _ ⟨hym, _, hyw0, hyw1⟩
    exact ⟨by omega, hym, by simpa [side] using hyw0, by simpa [side] using hyw1⟩

private theorem vertexLoop_spec {w n : ℕ} (edges : List WeightedEdge) {x : Data 18}
    (hx : Frame n edges x) (hv0 : x.regs vIdx = 0) (hc0 : x.regs cutWt = 0)
    (hw : Fits w (wordBound n edges)) :
    ∃ y, ExecWithin w vertexLoop x y (n * (20 * edges.length + 15) + 2) ∧
      (∀ u < n, y.mem (3 + 3 * edges.length + u) ≤ 1) ∧
      y.regs cutWt =
        cutWeight (edges.filter (belowVertex n)) (sideAt y.mem (3 + 3 * edges.length) n) ∧
      nonLoopWeight (edges.filter (belowVertex n)) ≤ 2 * y.regs cutWt := by
  have hlenE := length_encodeEdges edges
  let sBase := 3 + 3 * edges.length
  let P (z : ℕ) (y : Data 18) : Prop :=
    HoldsList 3 (encodeEdges edges) y.mem ∧ (∀ u < z, y.mem (sBase + u) ≤ 1) ∧
    y.regs cutWt = cutWeight (edges.filter (belowVertex z)) (sideAt y.mem sBase n) ∧
    nonLoopWeight (edges.filter (belowVertex z)) ≤ 2 * y.regs cutWt
  unfold vertexLoop
  wram_loop_count P limit n cost (20 * edges.length + 13) [hx.nReg_eq, hv0]
  · simp [hx.hedges, hc0, belowVertex, cutWeight, nonLoopWeight]
  · intro z hz v m hz_eq ⟨hedges_y, hyside_y, hycut_y, hynl_y⟩
    let side := sideAt m sBase n
    have hcut_step (b : Bool) : cutWeight (edges.filter (belowVertex (z + 1)))
        (sideAt (Function.update m (sBase + z) b.toNat) sBase n) =
        v cutWt + listGain side z b edges := by
      rw [hycut_y]
      exact cutWeight_belowVertex_succ (fun u hu => by simp only [sideAt]; grind)
        (by cases b <;> simp [sideAt, hz]) edges
    have hfit_step (b : Bool) : Fits w (v cutWt + listGain side z b edges) :=
      hw.of_le <| hcut_step b ▸ le_trans
        (((List.filter_sublist.trans (edges.filter_sublist (p := belowVertex (z + 1)))).map
          WeightedEdge.weight).sum_le_sum fun _ _ => Nat.zero_le _)
        (Nat.le_add_left _ _)
    have hnl_next := nonLoop_belowVertex_succ side z edges
    wram_exec * [vertexBody, hx.zero_eq, hx.three_eq]
    wram_call (edgeScanLoop_spec (w := w) (n := n) (z := z) (edges := edges) _ hz ..)
      framed [hz_eq, hw] with v₂ _ ⟨rfl, hy₂_w0, hy₂_w1⟩
    · wram_exec * [chooseSideCode, hx.zero_eq, hx.one_eq, hx.sideBase_eq, hz_eq, hy₂_w0, hy₂_w1,
        hfit_step false, hfit_step true, side, sBase] <;>
      · refine ⟨by wram_simp, ?_, fun u hu => ?_, ?_, ?_⟩
        · wram_simp
          exact hedges_y.frame fun a ha _ => by update_simp [sBase]
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hu | rfl
          · update_simp [sBase]
            exact hyside_y u hu
          · update_simp [sBase]
            omega
        · wram_simp [side, sBase]
          first | exact (hcut_step false).symm | exact (hcut_step true).symm
        · wram_simp [hnl_next, side, sBase] at hynl_y ⊢; omega
    · struct_frame hx
      wram_simp [hedges_y]
  · intro v m _ ⟨_, hyside, hycut, hynl⟩
    exact ⟨le_rfl, hyside, hycut, hynl⟩

/-- **Structured word-RAM specification of deterministic `1 / 2`-approximation `MaxCut`.**
When every endpoint in `edges` is below `n` and `Fits w (wordBound n edges)`, `maxCutCode` executes
within `maxCutTime n edges.length = n * (20 * edges.length + 15) + 12` instructions, writing a
boolean cut `side = sideAt y.mem (3 + 3 * edges.length) n` to `[3 + 3 * edges.length,
3 + 3 * edges.length + n)` and leaving `cutWeight edges side` in register `Reg.cutWt` with
`nonLoopWeight edges ≤ 2 * cutWeight edges side` and `cutWeight edges τ ≤ 2 * cutWeight edges side`
for every cut `τ : ℕ → Bool`. -/
theorem maxCutCode_spec {w n : ℕ} (edges : List WeightedEdge)
    (hends : ∀ e ∈ edges, e.u < n ∧ e.v < n)
    (hw : Fits w (wordBound n edges)) :
    ∃ y, ExecWithin w maxCutCode (Data.init (encode n edges)) y (maxCutTime n edges.length) ∧
      (∀ u < n, y.mem (3 + 3 * edges.length + u) ≤ 1) ∧
      y.regs cutWt = cutWeight edges (sideAt y.mem (3 + 3 * edges.length) n) ∧
      nonLoopWeight edges ≤ 2 * cutWeight edges (sideAt y.mem (3 + 3 * edges.length) n) ∧
      ∀ τ : ℕ → Bool,
        cutWeight edges τ ≤ 2 * cutWeight edges (sideAt y.mem (3 + 3 * edges.length) n) := by
  have hm1 : (Data.init (encode n edges) : Data 18).mem 1 = n := rfl
  have hm2 : (Data.init (encode n edges) : Data 18).mem 2 = edges.length := rfl
  have hin := (outputList_eq_iff.mp (outputList_init (r := 18) (encode n edges))).2
  simp only [encode, holdsList_cons_iff] at hin
  have hfilt : edges.filter (belowVertex n) = edges :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (hends e he)
  wram_exec * [maxCutCode, setupCode, hm1, hm2]
  wram_call (vertexLoop_spec (n := n) edges
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simpa only [Data.set_mem, encode] using hin.2.2⟩
      rfl rfl hw) with y ⟨hyside, hycut, hynl⟩
  rw [hfilt] at hycut hynl
  exact ⟨by dsimp only [maxCutTime]; omega, hyside, hycut, hycut ▸ hynl,
    fun τ => (cutWeight_le_nonLoopWeight edges τ).trans (hycut ▸ hynl)⟩

/-- **Compiled word-RAM specification of deterministic `1 / 2`-approximation `MaxCut`.**
At any word width `w` with `Fits w (wordBound n edges)`, `maxCutProgram` halts within
`maxCutTime n edges.length + 1` instructions from `State.init (encode n edges)` and outputs the
weight `cutWeight edges side` of an explicit cut `side : ℕ → Bool` achieving at least half of
`nonLoopWeight edges` and at least half of every cut `τ : ℕ → Bool`. -/
theorem maxCutProgram_spec {w n : ℕ} (edges : List WeightedEdge)
    (hends : ∀ e ∈ edges, e.u < n ∧ e.v < n)
    (hw : Fits w (wordBound n edges)) :
    ∃ (side : ℕ → Bool) (steps : ℕ),
      steps ≤ maxCutTime n edges.length + 1 ∧
      Executes w maxCutProgram (State.init (encode n edges)) (cutWeight edges side) steps ∧
      nonLoopWeight edges ≤ 2 * cutWeight edges side ∧
      ∀ τ : ℕ → Bool, cutWeight edges τ ≤ 2 * cutWeight edges side := by
  obtain ⟨y, ⟨steps, hsteps, hexec⟩, -, hycut, hynl, happrox⟩ := maxCutCode_spec edges hends hw
  exact ⟨sideAt y.mem (3 + 3 * edges.length) n, steps + 1, Nat.add_le_add_right hsteps 1,
    hycut ▸ hexec.executes cutWt, hynl, happrox⟩

end Cslib.Algorithms.WordRAM.MaxCut
