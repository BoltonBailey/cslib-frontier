/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.Perm

/-!
# Core Definitions for the Flat-Point Bentley Multidimensional Dominance Engine

Defines the flat-worklist point and pass-parameter records (`DomPoint`, `DomPassParams`) with
their `MultiTapeTM` encodings (`encDomPoint`, `encDomPassParams`), the streaming pass and leaf-tally
functions (`bentleyPass`, `countLeafSorted`), exact dominance pair counting (`domScore`,
`domPairMatch`, `domPairCount`), and the structural invariant and binomial work potential
(`BentleyInv`, `potFactor`, `groupPot`, `totalPot`) following [ImpagliazzoPaturiSchneider2013].

Shared streaming states and primitives live under `Cslib.Algorithms.BentleyDominance.Internal`
for `Correctness` and `Complexity`.

## Main definitions

* `Cslib.Algorithms.BentleyDominance.DomPoint`, `Cslib.Algorithms.BentleyDominance.encDomPoint`,
  `Cslib.Algorithms.BentleyDominance.DomPassParams`,
  `Cslib.Algorithms.BentleyDominance.encDomPassParams`: flat-worklist red/blue point and
  pass-parameter records with encodings.
* `Cslib.Algorithms.BentleyDominance.bentleyPass`: one complete radix-sort + run-length +
  median-split dominance pass on a flat worklist.
* `Cslib.Algorithms.BentleyDominance.domScore`, `Cslib.Algorithms.BentleyDominance.domPairMatch`,
  `Cslib.Algorithms.BentleyDominance.domPairCount`,
  `Cslib.Algorithms.BentleyDominance.countLeafSorted`: exact dominance pair count and 1D leaf
  tally.
* `Cslib.Algorithms.BentleyDominance.BentleyInv`, `Cslib.Algorithms.BentleyDominance.potFactor`,
  `Cslib.Algorithms.BentleyDominance.groupPot`, `Cslib.Algorithms.BentleyDominance.totalPot`:
  structural invariant and binomial work potential `2 * C(k + d + 1, d + 1) - 1`.

## Main results

* `Cslib.Algorithms.BentleyDominance.domPairCount_perm`,
  `Cslib.Algorithms.BentleyDominance.domScore_reverse_map`,
  `Cslib.Algorithms.BentleyDominance.length_le_totalPot`: permutation, forward-sum, and
  worklist-length interface lemmas.

## References

* [ImpagliazzoPaturiSchneider2013]: Russell Impagliazzo, Ramamohan Paturi, and Stefan Schneider,
  *A Satisfiability Algorithm for Sparse Depth Two Threshold Circuits*, FOCS 2013, pp. 479–488.
-/

public section

namespace Cslib.Algorithms.BentleyDominance

open Finset Cslib.BitString Turing.MultiTapeTM

/-! ### Flat-Point Records & Pass Parameters -/

/-- A point in the flat-list Bentley multidimensional dominance worklist (`subId`, color `isRed`,
remaining reverse-ordered dominance coordinates `coords`, accumulated scalar score `acc`). -/
structure DomPoint where
  /-- Binary subproblem identifier (`0` initially, mapped to `4 * subId + c` per split). -/
  subId : ℕ
  /-- `true` for left-half red points, `false` for right-half blue points. -/
  isRed : Bool
  /-- Remaining dominance coordinates (head = active split coordinate, empty at leaf). -/
  coords : List ℤ
  /-- Accumulated scalar score (red) or threshold (blue). -/
  acc : ℤ
  deriving DecidableEq

instance : Inhabited DomPoint := ⟨⟨0, false, [], 0⟩⟩

/-- Multi-tape encoding of `DomPoint`. -/
enc_structure encDomPoint : DomPoint where
  subId : encNat, isRed : encBool, coords : (encList encIntBin), acc : encIntBin

/-- Static pass parameters shared across all points during one Bentley dominance split pass. -/
structure DomPassParams where
  /-- Coordinate weights (`topWeights.getD rest.length 0` for `coords = _ :: rest`). -/
  topWeights : List ℤ
  /-- Bit width for `subId` keys in `radixSortLSB`. -/
  bSub : ℕ
  /-- Bit width for shifted coordinate keys in `radixSortLSB`. -/
  bCoord : ℕ
  /-- Offset shifting every coordinate into `[0, 2 ^ bCoord)`. -/
  coordShift : ℤ
  deriving DecidableEq

instance : Inhabited DomPassParams := ⟨⟨[], 0, 0, 0⟩⟩

/-- Multi-tape encoding of `DomPassParams` (unary bit-widths `bSub`, `bCoord`). -/
enc_structure encDomPassParams : DomPassParams where
  topWeights : (encList encIntBin), bSub : encUnary, bCoord : encUnary, coordShift : encIntBin

/-! ### Shared Internal Streaming States & Primitives -/

namespace Internal

/-- LSB-first sort key `[isRed] ++ lowBits bCoord (head + shift) ++ lowBits bSub subId` sorting
lexicographically by `(subId, headCoord, isRed)` with blue (`false`) before red (`true`). -/
@[expose] def domSortKey (par : DomPassParams) (p : DomPoint) : List Bool :=
  p.isRed :: (BitString.lowBits par.bCoord (p.coords.headD 0 + par.coordShift).toNat ++
    BitString.lowBits par.bSub p.subId)

/-- Run-length counting state `(hasCur, curId, curCnt)` for `computeRunLengths`. -/
structure RunLenState where
  /-- Whether an active run is currently open. -/
  hasCur : Bool
  /-- Subproblem identifier `subId` of the active run. -/
  curId : ℕ
  /-- Number of points seen so far in the active run. -/
  curCnt : ℕ
  deriving DecidableEq, Inhabited

/-- Next state of streaming run-length counting on `Option DomPoint` (ending with `none`). -/
@[expose] def runLenNext (st : RunLenState) (x : Option DomPoint) : RunLenState :=
  x.elim ⟨false, 0, 0⟩ fun p =>
    if st.hasCur && p.subId == st.curId then ⟨true, st.curId, st.curCnt + 1⟩
    else ⟨true, p.subId, 1⟩

/-- Emitted `(subId, len)` run-length header on transition. -/
@[expose] def runLenEmit (st : RunLenState) (x : Option DomPoint) : List (ℕ × ℕ) :=
  x.elim (if st.hasCur then [(st.curId, st.curCnt)] else []) fun p =>
    if st.hasCur && p.subId == st.curId then []
    else if st.hasCur then [(st.curId, st.curCnt)]
    else []

/-- Streaming run-length computation over `pts` (already grouped by `subId`). -/
@[expose] def computeRunLengths (pts : List DomPoint) : List (ℕ × ℕ) :=
  streamRun (fun r : RunLenState × Option DomPoint => runLenNext r.1 r.2)
    (fun r => runLenEmit r.1 r.2) ⟨false, 0, 0⟩ (pts.map some ++ [none])

/-- Median-split state `(curLen, pos)` for emitting the 4 Bentley quadrants. -/
structure SplitState where
  /-- Total size `|G|` of the current `subId` group. -/
  curLen : ℕ
  /-- Zero-based index of the next point within the current `subId` group. -/
  pos : ℕ
  deriving DecidableEq, Inhabited

/-- Next state during the median-split pass over header-merged `Sum ℕ DomPoint` stream. -/
@[expose] def splitNext (st : SplitState) (x : Sum ℕ DomPoint) : SplitState :=
  x.elim (fun len => ⟨len, 0⟩) (fun _ => ⟨st.curLen, st.pos + 1⟩)

/-- Emit child `DomPoint`s for one item of the header-merged `Sum ℕ DomPoint` stream:
leaf (`coords = []`) preserves into child `0`; singleton (`curLen ≤ 1`) drops; internal groups
split at `mid = curLen / 2` into quadrants `0..3`, adding `topW.getD rest.length 0` to right-half
red points emitted into child `2`. -/
@[expose] def splitEmit (topW : List ℤ) (st : SplitState) : Sum ℕ DomPoint → List DomPoint
  | .inl _ => []
  | .inr p =>
      match p.coords with
      | [] => [⟨4 * p.subId, p.isRed, [], p.acc⟩]
      | _ :: rest =>
          if st.curLen ≤ 1 then []
          else
            let mid := st.curLen / 2
            let wj := topW.getD rest.length 0
            if st.pos < mid then
              if p.isRed then
                [⟨4 * p.subId, true, p.coords, p.acc⟩, ⟨4 * p.subId + 3, true, rest, p.acc⟩]
              else
                [⟨4 * p.subId, false, p.coords, p.acc⟩, ⟨4 * p.subId + 2, false, rest, p.acc⟩]
            else
              if p.isRed then
                [⟨4 * p.subId + 1, true, p.coords, p.acc⟩,
                 ⟨4 * p.subId + 2, true, rest, p.acc + wj⟩]
              else
                [⟨4 * p.subId + 1, false, p.coords, p.acc⟩, ⟨4 * p.subId + 3, false, rest, p.acc⟩]

/-- Streaming median-split over a header-merged `List (Sum ℕ DomPoint)`. -/
@[expose] def runSplitStream (topW : List ℤ) (items : List (Sum ℕ DomPoint)) : List DomPoint :=
  streamRun (fun r : SplitState × Sum ℕ DomPoint => splitNext r.1 r.2)
    (fun r => splitEmit topW r.1 r.2) ⟨0, 0⟩ items

/-- Stage 1 of `bentleyPass`: sort `pts` by `(subId, headCoord, isRed)` via `radixSortLSB`. -/
@[expose] def bentleySorted (par : DomPassParams) (pts : List DomPoint) : List DomPoint :=
  (radixSortLSB (1 + par.bCoord + par.bSub) (pts.map fun p => (domSortKey par p, p))).map Prod.snd

/-- Leaf tally state `(hasCur, curId, seenRed, total)` for 1D dominance counting. -/
structure LeafTallyState where
  /-- Whether at least one point has been scanned. -/
  hasCur : Bool
  /-- Active leaf subproblem identifier `subId`. -/
  curId : ℕ
  /-- Count of red points already scanned in the current `subId` group. -/
  seenRed : ℕ
  /-- Cumulative count of dominated red-blue pairs across all groups scanned so far. -/
  total : ℕ
  deriving DecidableEq, Inhabited

/-- Single-point tally step: resets `seenRed` on `subId` change, increments `seenRed` on red points,
and adds `seenRed` to `total` on blue points. -/
@[expose] def leafTallyStep (st : LeafTallyState) (p : DomPoint) : LeafTallyState :=
  let seen := if st.hasCur && p.subId == st.curId then st.seenRed else 0
  if p.isRed then ⟨true, p.subId, seen + 1, st.total⟩
  else ⟨true, p.subId, seen, st.total + seen⟩

/-- Structural characterization of every child point emitted by `splitEmit` from a point `pt`. -/
lemma mem_splitEmit {tw : List ℤ} {st : SplitState} {pt p : DomPoint}
    (hp : p ∈ splitEmit tw st (.inr pt)) :
    4 * pt.subId ≤ p.subId ∧ p.subId < 4 * pt.subId + 4 ∧
      ((p.coords = pt.coords ∧ p.acc = pt.acc) ∨
        (p.coords = pt.coords.tail ∧ 0 < pt.coords.length ∧
          (p.acc = pt.acc ∨ p.acc = pt.acc + tw.getD (pt.coords.length - 1) 0))) := by
  dsimp only [splitEmit] at hp
  cases hc : pt.coords with
  | nil =>
    rw [hc] at hp
    grind
  | cons a rest =>
    rw [hc] at hp
    split_ifs at hp <;> grind

end Internal

open Internal

/-! ### Top-Level Pass & Leaf-Tally Algorithms -/

/-- **One complete Bentley multidimensional dominance pass**: radix-sort by `(subId, headCoord,
isRed)`, compute run lengths, stable-merge headers before each run, and stream-emit the 4
median-split children. -/
@[expose] def bentleyPass (par : DomPassParams) (pts : List DomPoint) : List DomPoint :=
  let sorted := bentleySorted par pts
  let rls := computeRunLengths sorted
  let hdrItems : List (List Bool × Sum ℕ DomPoint) :=
    rls.map fun q => (false :: BitString.lowBits par.bSub q.1, Sum.inl q.2)
  let ptItems : List (List Bool × Sum ℕ DomPoint) :=
    sorted.map fun p => (true :: BitString.lowBits par.bSub p.subId, Sum.inr p)
  let merged := (radixSortLSB (1 + par.bSub) (hdrItems ++ ptItems)).map Prod.snd
  runSplitStream par.topWeights merged

/-- Count `(r, b)` pairs with `r` red, `b` blue, same `subId`, and `r` preceding `b` in `pts`. -/
@[expose] def countLeafSorted (pts : List DomPoint) : ℕ :=
  (pts.foldl leafTallyStep ⟨false, 0, 0, 0⟩).total

/-! ### Dominance Semantics, Bilinear Pair Sums, & Work Potential -/

/-- Exact dominance score contributed by remaining reverse-ordered coordinates `csR` vs `csB`. -/
@[expose] def domScore (topW : List ℤ) : List ℤ → List ℤ → ℤ
  | [], _ => 0
  | _, [] => 0
  | a :: ra, b :: rb => (if b ≤ a then topW.getD ra.length 0 else 0) + domScore topW ra rb

/-- Whether red point `r` and blue point `b` belong to the same subproblem and satisfy leaf
predicate `P` after accounting for all remaining dominance coordinates. -/
@[expose] def domPairMatch (topW : List ℤ) (P : ℤ → ℤ → Bool) (r b : DomPoint) : Bool :=
  decide (r.subId = b.subId) && r.isRed && !b.isRed &&
    P (r.acc + domScore topW r.coords b.coords) b.acc

/-- Total number of matching `(r, b)` pairs in `pts`. -/
@[expose] def domPairCount (topW : List ℤ) (P : ℤ → ℤ → Bool) (pts : List DomPoint) : ℕ :=
  (pts.map fun r => (pts.map fun b => if domPairMatch topW P r b then 1 else 0).sum).sum

/-- `domPairCount` is invariant under list permutations. -/
lemma domPairCount_perm (topW : List ℤ) (P : ℤ → ℤ → Bool) {l₁ l₂ : List DomPoint}
    (h : l₁.Perm l₂) : domPairCount topW P l₁ = domPairCount topW P l₂ := by
  unfold domPairCount
  simp_rw [show ∀ r, (l₁.map fun b => if domPairMatch topW P r b then 1 else 0).sum =
      (l₂.map fun b => if domPairMatch topW P r b then 1 else 0).sum from fun _ => (h.map _).sum_eq]
  exact (h.map _).sum_eq

/-- `domScore` on reversed `gs.map fR` and `gs.map fB` equals the forward sum over `Fin gs.length`.
-/
lemma domScore_reverse_map {α : Type*} (topW : List ℤ) (gs : List α)
    (fR fB : α → ℤ) :
    domScore topW (gs.map fR).reverse (gs.map fB).reverse =
      ∑ r : Fin gs.length,
        if fB (gs.get r) ≤ fR (gs.get r) then topW.getD r.val 0 else 0 := by
  induction gs using List.reverseRecOn with
  | nil => simp [domScore]
  | append_singleton xs g ih =>
    simp only [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
      List.singleton_append, domScore, List.length_reverse, List.length_map, ih]
    have hlen : (xs ++ [g]).length = xs.length + 1 := by simp
    rw [← Fin.sum_congr' (fun r => if fB ((xs ++ [g]).get r) ≤ fR ((xs ++ [g]).get r) then
        topW.getD r.val 0 else 0) hlen.symm, Fin.sum_univ_castSucc, add_comm]
    simp [List.get_eq_getElem, List.getElem_append_left]

/-- Potential factor `F(k, d) = 2 * C(k + d + 1, d + 1) - 1`, satisfying
`1 + F(k - 1, d) + F(k, d - 1) = F(k, d)` by Pascal's identity. -/
@[expose] def potFactor (k d : ℕ) : ℕ :=
  2 * Nat.choose (k + d + 1) (d + 1) - 1

/-- Potential of a single uniform-dimension `subId` group `G`. -/
@[expose] def groupPot (G : List DomPoint) : ℕ :=
  G.length * potFactor (Nat.clog 2 G.length) (G.headD default).coords.length

/-- Structural invariant maintained across all `R` iterations of `bentleyPass par`. -/
structure BentleyInv (par : DomPassParams) (R A D₀ t : ℕ) (pts : List DomPoint) : Prop where
  hsub : ∀ p ∈ pts, p.subId < 4 ^ t
  hlen : ∀ p ∈ pts, p.coords.length ≤ D₀
  hcoord : ∀ p ∈ pts, ∀ c ∈ p.coords,
    0 ≤ c + par.coordShift ∧ (c + par.coordShift).toNat < 2 ^ par.bCoord
  hacc : ∀ p ∈ pts,
    p.acc.natAbs + ((par.topWeights.take p.coords.length).map Int.natAbs).sum ≤ A
  hunif : ∀ p ∈ pts, ∀ q ∈ pts, p.subId = q.subId → p.coords.length = q.coords.length
  hbud : ∀ id < 4 ^ t,
    let G := pts.filter fun p => p.subId == id
    ∀ p ∈ G, p.coords.length = 0 ∨ Nat.clog 2 G.length + p.coords.length ≤ R - t

/-- Sum of `groupPot` across all `id < M`. -/
@[expose] def totalPot (M : ℕ) (pts : List DomPoint) : ℕ :=
  ((List.range M).map fun id => groupPot (pts.filter fun p => p.subId == id)).sum

/-- Total active point count is bounded by `totalPot M pts`. -/
lemma length_le_totalPot {M : ℕ} {pts : List DomPoint}
    (hsub : ∀ p ∈ pts, p.subId < M) : pts.length ≤ totalPot M pts := by
  have hperm := List.flatMap_filter_key_perm DomPoint.subId (keys := List.range M)
    List.nodup_range fun p hp => List.mem_range.mpr (hsub p hp)
  have hpart : pts.length =
      ((List.range M).map fun id => (pts.filter fun p => p.subId == id).length).sum := by
    rw [← hperm.length_eq, List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left fun id _ =>
      congrArg List.length (List.filter_congr fun p _ => Bool.eq_iff_iff.mpr (by simp)))
  rw [hpart, totalPot]
  refine List.sum_le_sum fun id _ => ?_
  set G := pts.filter fun p => p.subId == id
  have h1 : 1 ≤ Nat.choose (Nat.clog 2 G.length + (G.headD default).coords.length + 1)
      ((G.headD default).coords.length + 1) := Nat.choose_pos (by omega)
  refine Nat.le_mul_of_pos_right _ ?_
  dsimp only [potFactor]
  omega

end Cslib.Algorithms.BentleyDominance
