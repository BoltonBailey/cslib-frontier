/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TSP.MSTTour
public import CslibFrontier.Computability.Complexity.Problems.TSP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

/-!
# A 2-approximation for metric `TSP`

The minimum-spanning-tree tour `Cslib.Algorithms.Lean.TSP.mstTour`, run on the distance matrix of
a `TSP` instance, is computable in polynomial time, visits every city exactly once, and on metric
matrices its length is at most twice the length of every tour, in particular an optimal one
([WilliamsonShmoys2011], Section 2.4).

## Model

The cities, distances and tour lengths are those of `Cslib.Complexity.TSP`: the cities are the
row indices `0, …, D.length - 1`, distances are `TSP.dist D`, and `TSP.tourLength D p` is the
length of the closed tour `p`. Distance matrices use `encList (encList encNat)` (framed rows of
binary distances) and tours use `encList encNat` (framed binary city indices), matching `encTSP`.
A matrix is metric (`TSP.IsMetric`) when the distances between cities are symmetric and satisfy
the triangle inequality. The triangle inequality is required for all triples of cities, including
those with `i = k`, so each diagonal entry is at most twice any distance from its city. Diagonal
entries need not be zero ([WilliamsonShmoys2011] assumes they are); the bound does not need that.
Entries outside the city range are irrelevant.

## Main definitions

* `Cslib.Complexity.TSP.IsMetric`: symmetric distances with the triangle inequality.
* `Cslib.Complexity.TSP.approxTour`: the minimum-spanning-tree tour of the cities.

## Main results

* `approxTour_perm`: the tour visits every city exactly once.
* `exists_map_val_eq_of_perm_range`: a permutation of the cities is a duplicate-free list of all
  of `Fin n`, which transfers bounds stated for tours over `Fin n`.
* `tourLength_approxTour_le_two_mul`: on metric matrices, the tour has length at most twice the
  length of any tour.
* `tourLength_approxTour_le_two_mul_of_mem`: if `x ∈ TSP` with `x.dist` metric, the tour has
  length at most `2 * x.bound`.
* `computableInPolyTime_approxTour`: `approxTour` is computable in polynomial time on binary
  distance matrices.

## References

* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation
  Algorithms*][WilliamsonShmoys2011], Section 2.4.
-/

public section

namespace Cslib.Complexity.TSP

open Cslib.Algorithms.Lean.TSP

/-- A distance matrix is **metric** when the distances between its cities are symmetric and satisfy
the triangle inequality. The triangle inequality covers all triples, including `i = k`, so each
diagonal entry is at most twice any distance from its city; diagonal entries need not be zero. -/
structure IsMetric (D : List (List ℕ)) : Prop where
  /-- Distances between cities are symmetric. -/
  symm : ∀ i < D.length, ∀ j < D.length, dist D i j = dist D j i
  /-- Distances between cities satisfy the triangle inequality. -/
  triangle : ∀ i < D.length, ∀ j < D.length, ∀ k < D.length, dist D i k ≤ dist D i j + dist D j k

/-- The distances between the cities of `D`, indexed by `Fin D.length`. -/
@[expose] def finDist (D : List (List ℕ)) (i j : Fin D.length) : ℕ :=
  dist D i j

/-- **The MST tour** of the cities of `D`: grow a tour from city `0` along Kruskal's minimum
spanning tree of the complete graph on the cities. -/
@[expose] def approxTour (D : List (List ℕ)) : List ℕ :=
  (mstTour (finDist D)).map Fin.val

/-- Tour lengths of city lists are closed-walk costs. -/
theorem tourLength_map_val (D : List (List ℕ)) (q : List (Fin D.length)) :
    tourLength D (q.map Fin.val) = cycleCost (finDist D) q := by
  simp only [tourLength, cycleCost, ← List.map_rotate, List.zipWith_map]
  rfl

/-- **Feasibility.** The MST tour visits every city exactly once. -/
theorem approxTour_perm (D : List (List ℕ)) : (approxTour D).Perm (List.range D.length) := by
  rw [approxTour, ← List.map_coe_finRange_eq_range]
  exact (mstTour_perm _).map Fin.val

/-- A tour given as a permutation of the cities `0, …, n - 1` lists every element of `Fin n`
exactly once. -/
theorem exists_map_val_eq_of_perm_range {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range n)) :
    ∃ q : List (Fin n), q.map Fin.val = p ∧ q.Nodup ∧ ∀ x, x ∈ q := by
  have hlt : ∀ x ∈ p, x < n := fun x hx => List.mem_range.1 (hp.subset hx)
  obtain ⟨q, rfl⟩ : ∃ q : List (Fin n), q.map Fin.val = p :=
    ⟨p.pmap Fin.mk hlt, by simp [List.map_pmap]⟩
  refine ⟨q, rfl, (hp.nodup_iff.2 List.nodup_range).of_map _, fun x => ?_⟩
  obtain ⟨y, hy, hyx⟩ := List.mem_map.1 (hp.symm.subset (List.mem_range.2 x.isLt))
  exact Fin.ext hyx ▸ hy

/-- **The 2-approximation for metric TSP** ([WilliamsonShmoys2011], Section 2.4): on a metric
matrix, the MST tour has length at most twice the length of any tour, in particular an optimal
one. -/
theorem tourLength_approxTour_le_two_mul {D : List (List ℕ)} (hD : IsMetric D) {p : List ℕ}
    (hp : p.Perm (List.range D.length)) : tourLength D (approxTour D) ≤ 2 * tourLength D p := by
  obtain ⟨q, rfl, hq, hcov⟩ := exists_map_val_eq_of_perm_range hp
  rw [approxTour, tourLength_map_val, tourLength_map_val]
  exact cycleCost_mstTour_le_two_mul (fun x y => hD.symm x x.isLt y y.isLt)
    (fun x y z => hD.triangle x x.isLt y y.isLt z z.isLt) hq hcov

/-- **The 2-approximation against the decision problem**: if a metric instance `x` belongs to
`TSP`, the MST tour has length at most `2 * x.bound`. -/
theorem tourLength_approxTour_le_two_mul_of_mem {x : TSPInstance} (hx : IsMetric x.dist)
    (h : x ∈ TSP) : tourLength x.dist (approxTour x.dist) ≤ 2 * x.bound := by
  obtain ⟨p, hp, hb⟩ := h
  exact (tourLength_approxTour_le_two_mul hx hp).trans (Nat.mul_le_mul_left 2 hb)

/-! ### Polynomial-time computability -/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime Cslib.Algorithms.Lean.Kruskal
  Cslib.DataStructure.DisjointSet

/-- A weighted edge with unary vertex indices and a binary weight. -/
private structure FlatEdge where
  /-- First endpoint index. -/
  u : ℕ
  /-- Second endpoint index. -/
  v : ℕ
  /-- Edge weight. -/
  weight : ℕ
  deriving DecidableEq

/-- Framed unary endpoints followed by a binary weight. -/
private enc_structure encFlatEdge : FlatEdge where
  u : encUnary, v : encUnary, weight : encNat

private def toFlatEdge {n : ℕ} (e : WeightedEdge n ℕ) : FlatEdge :=
  ⟨e.u.val, e.v.val, e.weight⟩

private def flatCompleteEdges (D : List (List ℕ)) : List FlatEdge :=
  (List.range D.length).flatMap fun i =>
    (List.range D.length).map fun j => ⟨i, j, dist D i j⟩

private theorem flatCompleteEdges_eq (D : List (List ℕ)) :
    flatCompleteEdges D = (completeEdges (finDist D)).map toFlatEdge := by
  simp only [flatCompleteEdges, completeEdges, finDist, toFlatEdge,
    ← List.map_coe_finRange_eq_range, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def]

private theorem computableInPolyTime_flatCompleteEdges :
    ComputableInPolyTime flatCompleteEdges (encList (encList encNat)) (encList encFlatEdge) := by
  have hrng : ComputableInPolyTime (fun D : List (List ℕ) => List.range D.length)
      (encList (encList encNat)) (encList encUnary) := by fun_prop
  refine flatMapWithInput hrng (mapWithInput (hrng.comp (fst _ _)) ?_)
  have hrow : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => p.1.1.getD p.1.2 [])
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) (encList encNat) := by
    fun_prop
  have hw : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => dist p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encList encNat)) encUnary) encUnary) encNat :=
    listGetDWithInput hrow (snd _ _) 0
  exact encFlatEdge_mk_polyTime (by fun_prop) (by fun_prop) hw

private def flatSortEdges (D : List (List ℕ)) : List FlatEdge :=
  (flatCompleteEdges D).mergeSort fun a b => decide (a.weight ≤ b.weight)

private theorem flatSortEdges_eq (D : List (List ℕ)) :
    flatSortEdges D = (sortEdges (completeEdges (finDist D))).map toFlatEdge := by
  rw [flatSortEdges, flatCompleteEdges_eq, sortEdges]
  exact (List.map_mergeSort (l := completeEdges (finDist D)) (f := toFlatEdge)
    (r := fun a b => decide (a.weight ≤ b.weight))
    (s := fun a b => decide (a.weight ≤ b.weight)) fun _ _ _ _ => rfl).symm

private theorem computableInPolyTime_flatSortEdges :
    ComputableInPolyTime flatSortEdges (encList (encList encNat)) (encList encFlatEdge) := by
  refine mergeSortWithInput (r := fun _ a b => a.weight ≤ b.weight)
    computableInPolyTime_flatCompleteEdges ?_
    (fun _ _ _ _ => le_trans) (fun _ _ _ => le_total _ _)
  exact binary_le' (by fun_prop) (by fun_prop)

/-- Component-table and accepted-forest accumulator for Kruskal's scan. -/
private structure ScanState where
  /-- Component label of each city in `0, …, n - 1`, stored in unary. -/
  comp : List ℕ
  /-- Accepted spanning-forest edges in scan order. -/
  forest : List FlatEdge

/-- Framed unary component table paired with the accepted edge list. -/
private enc_structure encScanState : ScanState where
  comp : (encList encUnary), forest : (encList encFlatEdge)

private def mergeComp (comp : List ℕ) (u v : ℕ) : List ℕ :=
  let cu := comp.getD u 0
  let cv := comp.getD v 0
  let m := min cu cv
  comp.map fun c => if c == cu || c == cv then m else c

private def scanStep (s : ScanState) (e : FlatEdge) : ScanState :=
  if s.comp.getD e.u 0 == s.comp.getD e.v 0 then
    s
  else
    ⟨mergeComp s.comp e.u e.v, s.forest ++ [e]⟩

private def flatKruskalEdges (D : List (List ℕ)) : List FlatEdge :=
  ((flatSortEdges D).foldl scanStep ⟨List.range D.length, []⟩).forest

private def RepComp {n : ℕ} (p : Partition n) (comp : List ℕ) : Prop :=
  comp.length = n ∧ ∀ a b : Fin n, (comp.getD a.val 0 == comp.getD b.val 0) = p.rel a b

private theorem repComp_range (n : ℕ) : RepComp (Partition.discrete n) (List.range n) := by
  refine ⟨List.length_range, fun a b => ?_⟩
  simp [List.getD_eq_getElem?_getD, Partition.rel_discrete, Fin.ext_iff]

private theorem getD_mergeComp {comp : List ℕ} {u v z : ℕ} (hz : z < comp.length) :
    (mergeComp comp u v).getD z 0 =
      if comp.getD z 0 == comp.getD u 0 || comp.getD z 0 == comp.getD v 0 then
        min (comp.getD u 0) (comp.getD v 0)
      else
        comp.getD z 0 := by
  simp only [mergeComp, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hz, Option.map_some, Option.getD_some]

private theorem repComp_mergeComp {n : ℕ} {p : Partition n} {comp : List ℕ}
    (h : RepComp p comp) (x y : Fin n) :
    RepComp (p.merge x y) (mergeComp comp x.val y.val) := by
  refine ⟨by simp [mergeComp, h.1], fun a b => ?_⟩
  rw [getD_mergeComp (h.1 ▸ a.isLt), getD_mergeComp (h.1 ▸ b.isLt), Partition.rel_merge,
    ← h.2 a b, ← h.2 a x, ← h.2 y b, ← h.2 a y, ← h.2 x b]
  grind

private theorem foldl_scanStep_forest {n : ℕ} {p : Partition n} {comp : List ℕ}
    (h : RepComp p comp) (acc : List FlatEdge) (es : List (WeightedEdge n ℕ)) :
    ((es.map toFlatEdge).foldl scanStep ⟨comp, acc⟩).forest =
      acc ++ (kruskalScan p es).map toFlatEdge := by
  induction es generalizing p comp acc with
  | nil => simp
  | cons e es ih =>
    have hu : (toFlatEdge e).u = e.u.val := rfl
    have hv : (toFlatEdge e).v = e.v.val := rfl
    simp only [List.map_cons, List.foldl_cons, scanStep, hu, hv, h.2 e.u e.v, kruskalScan_cons]
    cases hrel : p.rel e.u e.v
    · simpa only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.map_cons,
        List.append_assoc, List.singleton_append] using
        ih (repComp_mergeComp h e.u e.v) (acc ++ [toFlatEdge e])
    · simpa only [↓reduceIte, Bool.not_true, Bool.false_eq_true] using ih h acc

private theorem flatKruskalEdges_eq (D : List (List ℕ)) :
    flatKruskalEdges D = (kruskalEdges (completeEdges (finDist D))).map toFlatEdge := by
  rw [flatKruskalEdges, flatSortEdges_eq, kruskalEdges,
    foldl_scanStep_forest (repComp_range D.length) [] _, List.nil_append]

private theorem length_encList_unary_mergeComp_le (comp : List ℕ) (u v : ℕ) :
    (encList encUnary (mergeComp comp u v)).length ≤ (encList encUnary comp).length :=
  length_encList_map_le encUnary encUnary fun _ _ => by
    simp only [encUnary_apply, List.length_replicate]
    grind

private theorem computableInPolyTime_mergeComp :
    ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => mergeComp p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) (encList encUnary) := by
  unfold mergeComp
  have hcu : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1.getD p.1.2 0)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary := by fun_prop
  have hcv : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1.getD p.2 0)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary := by fun_prop
  have hm : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => min (p.1.1.getD p.1.2 0) (p.1.1.getD p.2 0))
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary :=
    unary_min.comp (hcu.prod hcv)
  refine mapWithInput (by fun_prop) ?_
  exact ite (by fun_prop) (hm.comp (fst _ _)) (snd _ _)

private theorem computableInPolyTime_scanStep :
    ComputableInPolyTime (fun p : ScanState × FlatEdge => scanStep p.1 p.2)
      (encPair encScanState encFlatEdge) encScanState := by
  unfold scanStep
  refine ite (by fun_prop) (fst _ _) (encScanState_mk_polyTime ?_ ?_)
  · exact computableInPolyTime_mergeComp.comp
      (g := fun p : ScanState × FlatEdge => ((p.1.comp, p.2.u), p.2.v)) (by fun_prop)
  · fun_prop

private theorem computableInPolyTime_flatKruskalEdges :
    ComputableInPolyTime flatKruskalEdges (encList (encList encNat)) (encList encFlatEdge) := by
  have hinit : ComputableInPolyTime
      (fun D : List (List ℕ) => (⟨List.range D.length, []⟩ : ScanState))
      (encList (encList encNat)) encScanState :=
    encScanState_mk_polyTime (by fun_prop) (const [])
  have hstep : ComputableInPolyTime
      (fun p : (Bool × ScanState) × FlatEdge => scanStep p.1.2 p.2)
      (encPair (encPair encBool encScanState) encFlatEdge) encScanState :=
    computableInPolyTime_scanStep.comp
      (g := fun p : (Bool × ScanState) × FlatEdge => (p.1.2, p.2)) (by fun_prop)
  have hfold : ComputableInPolyTime
      (fun D : List (List ℕ) => (flatSortEdges D).foldl scanStep ⟨List.range D.length, []⟩)
      (encList (encList encNat)) encScanState := by
    refine foldlWith_of_bounded_growth (encA := encFlatEdge) (encP := encBool)
      (par := fun _ => false) (step := fun _ s e => scanStep s e) (const false)
      computableInPolyTime_flatSortEdges hinit hstep
      (growth := fun D => 2 * (encList encFlatEdge (flatSortEdges D)).length + 1)
      (((PolyBounded.const 2).mul computableInPolyTime_flatSortEdges.polyBounded_length).add
        (PolyBounded.const 1))
      fun D s e he => ?_
    unfold scanStep
    split_ifs
    · omega
    · have hcomp := length_encList_unary_mergeComp_le s.comp e.u e.v
      have helem := SizedListEncoding.length_elem_le (encA := encFlatEdge)
        (encL := encList encFlatEdge) (flatSortEdges D) e he
      simp only [encScanState_apply, length_encPair, encList_append, encList_cons, encList_nil,
        List.append_nil, List.length_append, length_frame]
      omega
  exact (by fun_prop :
    ComputableInPolyTime ScanState.forest encScanState (encList encFlatEdge)).comp hfold

private def flatCrosses (t : List ℕ) (e : FlatEdge) : Bool :=
  decide (e.u ∈ t) != decide (e.v ∈ t)

private def flatGrowStep (t : List ℕ) (e : FlatEdge) : List ℕ :=
  if e.u ∈ t then insertAfter e.u e.v t else insertAfter e.v e.u t

private def flatGrowOnce (F : List FlatEdge) (t : List ℕ) : List ℕ :=
  (F.find? (flatCrosses t)).elim t (flatGrowStep t)

private def flatApproxTour (D : List (List ℕ)) : List ℕ :=
  if D.isEmpty then []
  else (flatGrowOnce (flatKruskalEdges D))^[D.length] [0]

private theorem map_val_insertAfter {n : ℕ} (u v : Fin n) (t : List (Fin n)) :
    (insertAfter u v t).map Fin.val = insertAfter u.val v.val (t.map Fin.val) := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    simp only [insertAfter, List.map_cons, Fin.ext_iff]
    split_ifs <;> simp [ih]

private theorem flatCrosses_toFlatEdge {n : ℕ} (t : List (Fin n)) (e : WeightedEdge n ℕ) :
    flatCrosses (t.map Fin.val) (toFlatEdge e) = crosses t e := by
  simp [flatCrosses, crosses, toFlatEdge, List.mem_map_of_injective Fin.val_injective]

private theorem flatGrowStep_toFlatEdge {n : ℕ} (t : List (Fin n)) (e : WeightedEdge n ℕ) :
    flatGrowStep (t.map Fin.val) (toFlatEdge e) = (growStep t e).map Fin.val := by
  simp only [flatGrowStep, growStep, toFlatEdge, List.mem_map_of_injective Fin.val_injective]
  split_ifs <;> exact (map_val_insertAfter _ _ t).symm

private theorem iterate_flatGrowOnce_eq {n : ℕ} (F : List (WeightedEdge n ℕ)) :
    ∀ (k : ℕ) (t : List (Fin n)),
      (flatGrowOnce (F.map toFlatEdge))^[k] (t.map Fin.val) = (growTour F k t).map Fin.val
  | 0, t => rfl
  | k + 1, t => by
    have hfind : (F.map toFlatEdge).find? (flatCrosses (t.map Fin.val)) =
        (F.find? (crosses t)).map toFlatEdge := by
      rw [List.find?_map]
      exact congrArg (Option.map toFlatEdge <| List.find? · F)
        (funext fun e => flatCrosses_toFlatEdge t e)
    have honce : flatGrowOnce (F.map toFlatEdge) (t.map Fin.val) =
        match F.find? (crosses t) with
        | none => t.map Fin.val
        | some e => (growStep t e).map Fin.val := by
      rw [flatGrowOnce, hfind]
      cases F.find? (crosses t) with
      | none => rfl
      | some e => exact flatGrowStep_toFlatEdge t e
    rw [Function.iterate_succ_apply, growTour]
    cases h : F.find? (crosses t) with
    | none =>
      have hfix : flatGrowOnce (F.map toFlatEdge) (t.map Fin.val) = t.map Fin.val := by
        simpa only [h] using honce
      rw [hfix, Function.iterate_fixed hfix]
    | some e =>
      rw [h] at honce
      rw [honce]
      exact iterate_flatGrowOnce_eq F k (growStep t e)

private theorem flatApproxTour_eq (D : List (List ℕ)) : flatApproxTour D = approxTour D := by
  unfold flatApproxTour approxTour mstTour
  cases hD : D.isEmpty with
  | true =>
    have h0 : ¬ 0 < D.length := by simp [List.isEmpty_iff.1 hD]
    simp [h0]
  | false =>
    have hpos : 0 < D.length := List.length_pos_iff.2 (List.isEmpty_eq_false_iff.1 hD)
    rw [dite_eq_left hpos, flatKruskalEdges_eq]
    exact iterate_flatGrowOnce_eq _ D.length [⟨0, hpos⟩]

private theorem insertAfter_eq_takeWhile (u v : ℕ) (t : List ℕ) :
    insertAfter u v t =
      t.takeWhile (· != u) ++ (t.dropWhile (· != u)).take 1 ++
        v :: (t.dropWhile (· != u)).tail := by
  induction t with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = u
    · subst h; simp [insertAfter]
    · have hne : (x != u) = true := bne_iff_ne.2 h
      simp [insertAfter, h, hne, ih]

private theorem length_encList_unary_insertAfter (u v : ℕ) (t : List ℕ) :
    (encList encUnary (insertAfter u v t)).length =
      2 * v + 1 + (encList encUnary t).length := by
  have h := (List.Perm.flatMap_right (Turing.MultiTapeTM.frame ∘ encUnary)
    (insertAfter_perm u v t)).length_eq
  change (encList encUnary (insertAfter u v t)).length =
    (encList encUnary (v :: t)).length at h
  simpa only [encList_cons, List.length_append, length_frame, encUnary_apply,
    List.length_replicate] using h

private theorem computableInPolyTime_insertAfter_unary :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List ℕ => insertAfter p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encUnary) := by
  have heq : (fun p : (ℕ × ℕ) × List ℕ => insertAfter p.1.1 p.1.2 p.2) = fun p =>
      p.2.takeWhile (· != p.1.1) ++ (p.2.dropWhile (· != p.1.1)).take 1 ++
        p.1.2 :: (p.2.dropWhile (· != p.1.1)).tail :=
    funext fun p => insertAfter_eq_takeWhile p.1.1 p.1.2 p.2
  rw [heq]
  have hdw : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List ℕ => p.2.dropWhile (· != p.1.1))
      (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encUnary) := by fun_prop
  exact listAppend' (listAppend' (by fun_prop) (listTakeWithInput hdw (const 1)))
    (cons' (by fun_prop) ((listTail encUnary).comp hdw))

private theorem computableInPolyTime_flatGrowOnce :
    ComputableInPolyTime (fun p : List FlatEdge × List ℕ => flatGrowOnce p.1 p.2)
      (encPair (encList encFlatEdge) (encList encUnary)) (encList encUnary) := by
  unfold flatGrowOnce
  have hfind : ComputableInPolyTime
      (fun p : List FlatEdge × List ℕ => p.1.find? (flatCrosses p.2))
      (encPair (encList encFlatEdge) (encList encUnary)) (encOption encFlatEdge) := by
    refine findWithInput (by fun_prop) ?_
    unfold flatCrosses
    fun_prop
  refine optionElimWithInput hfind (snd _ _) ?_
  unfold flatGrowStep
  refine ite_decide (by fun_prop)
    (computableInPolyTime_insertAfter_unary.comp
      (g := fun p : (List FlatEdge × List ℕ) × FlatEdge => ((p.2.u, p.2.v), p.1.2)) (by fun_prop))
    (computableInPolyTime_insertAfter_unary.comp
      (g := fun p : (List FlatEdge × List ℕ) × FlatEdge => ((p.2.v, p.2.u), p.1.2)) (by fun_prop))

private theorem length_encList_unary_flatGrowOnce_le (F : List FlatEdge) (t : List ℕ) :
    (encList encUnary (flatGrowOnce F t)).length ≤
      (encList encUnary t).length + (2 * (encList encFlatEdge F).length + 1) := by
  unfold flatGrowOnce
  cases h : F.find? (flatCrosses t) with
  | none => simp
  | some e =>
    have he := SizedListEncoding.length_elem_le (encA := encFlatEdge)
      (encL := encList encFlatEdge) F e (List.mem_of_find?_eq_some h)
    simp only [encFlatEdge_apply, length_encPair, encUnary_apply, List.length_replicate] at he
    simp only [Option.elim_some, flatGrowStep]
    split_ifs
    · rw [length_encList_unary_insertAfter]; omega
    · rw [length_encList_unary_insertAfter]; omega

/-- **Polynomial-time computability.** The MST tour `approxTour` is computable in polynomial time
from a binary-encoded distance matrix. -/
@[fun_prop]
theorem computableInPolyTime_approxTour :
    ComputableInPolyTime approxTour (encList (encList encNat)) (encList encNat) := by
  have hgrow : ComputableInPolyTime
      (fun D : List (List ℕ) => (flatGrowOnce (flatKruskalEdges D))^[D.length] [0])
      (encList (encList encNat)) (encList encUnary) :=
    iterateWith_of_bounded_growth
      computableInPolyTime_flatKruskalEdges
      (length_list (encList encNat))
      (const [0])
      computableInPolyTime_flatGrowOnce
      (((PolyBounded.const 2).mul computableInPolyTime_flatKruskalEdges.polyBounded_length).add
        (PolyBounded.const 1))
      fun D t => length_encList_unary_flatGrowOnce_le (flatKruskalEdges D) t
  have hflat : ComputableInPolyTime flatApproxTour (encList (encList encNat)) (encList encNat) :=
    ite (listIsEmpty' (encList encNat)) (const []) (hgrow.reencodeList unary_to_binary)
  exact funext flatApproxTour_eq ▸ hflat

end PolyTime

end Cslib.Complexity.TSP
