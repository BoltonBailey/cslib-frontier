/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.ChenTalWang.RandomRestrictionAlg
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.KeyedFlatMap
import CslibFrontier.Foundations.Data.List.RangeFold
import Mathlib.Tactic.Ring

/-!
# Intermediate specification step for the good-partition finder (after Chen–Tal–Wang)

This module provides an **intermediate specification step** toward `#16252`, defining
`findGoodPartition n k gs` and proving its exactness and Markov bad-column bound modeled after
[Chen, Tal, Wang, Section 4, Theorem 4.5][ChenTalWang2026]; it is an internal pipeline component
feeding `FindPartition.lean`, not a standalone registered cited endpoint. The
companion module `ChenTalWang.FindPartition` proves the native `Turing.MultiTapeTM` `linearPolyBox`
time and space certificate `computableInO_findGoodPartition_box`.

## Main definitions

* `Cslib.Circuits.Boolean.ChenTalWang.FindPartState`, `.encFindPartState`
* `Cslib.Circuits.Boolean.ChenTalWang.findPartKey`, `.findPartFoldStep`, `.findPartAllRecs`
* `Cslib.Circuits.Boolean.ChenTalWang.findGoodPartition`

## Main results

* `Cslib.Circuits.Boolean.ChenTalWang.findGoodPartition_mem_sublistsOfLen`
* `Cslib.Circuits.Boolean.ChenTalWang.totalNonForcedCount_findGoodPartition_le_min`
* `Cslib.Circuits.Boolean.ChenTalWang.totalNonForcedCount_findGoodPartition_le`
* `Cslib.Circuits.Boolean.ChenTalWang.countP_badColumns_findGoodPartition_le`

## References

* [L. Chen, A. Tal, Y. Wang, *Super-quadratic Lower Bounds for Depth-2 Linear Threshold Circuits*,
  ECCC TR26-039, Section 4, Theorem 4.5][ChenTalWang2026]
-/

public section

namespace Cslib.Circuits.Boolean.ChenTalWang

open Finset Cslib.BitString Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### 1. State, sort keys, and batched record generators -/

/-- Streaming fold state for batched split-half partition selection (`findGoodPartition`). -/
structure FindPartState where
  /-- Number of `B`-records seen in the current `(iIdx, gIdx, isMin)` block. -/
  seenB : ℕ
  /-- Accumulated `THR-#SAT` count in the current `(iIdx, gIdx, isMin)` block. -/
  curCnt : ℕ
  /-- Accumulated `totalNonForcedCount` for the current subset `iIdx`. -/
  curIScore : ℕ
  /-- Index of the best subset seen so far. -/
  bestI : ℕ
  /-- Score of the best subset seen so far. -/
  bestScore : ℕ
  /-- Whether at least one subset has been completed. -/
  hasBest : Bool
  deriving DecidableEq

/-- Binary encoding of `FindPartState`. -/
enc_structure encFindPartState : FindPartState where
  seenB : encNat, curCnt : encNat, curIScore : encNat, bestI : encNat,
  bestScore : encNat, hasBest : encBool

/-- Bit-vector sort key ordering lexicographically by `(iIdx, gIdx, isMin, valKey)`. -/
@[expose] def findPartKey (bVal bG bI valKey : ℕ) (isMin : Bool) (gIdx iIdx : ℕ) : List Bool :=
  lowBits bVal valKey ++ [isMin] ++ lowBits bG gIdx ++ lowBits bI iIdx

private theorem evalBits_findPartKey {bVal bG bI valKey gIdx iIdx : ℕ} (isMin : Bool)
    (hv : valKey < 2 ^ bVal) (hg : gIdx < 2 ^ bG) (hi : iIdx < 2 ^ bI) :
    evalBits (bVal + 1 + bG + bI) (findPartKey bVal bG bI valKey isMin gIdx iIdx) =
      valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx)) := by
  unfold findPartKey
  rw [List.append_assoc, List.append_assoc,
    show bVal + 1 + bG + bI = bVal + (1 + (bG + bI)) by omega,
    evalBits_append _ (length_lowBits bVal valKey), evalBits_lowBits bVal valKey hv,
    List.singleton_append, show 1 + (bG + bI) = (bG + bI) + 1 by omega, evalBits_cons,
    evalBits_append _ (length_lowBits bG gIdx), evalBits_lowBits bG gIdx hg,
    evalBits_lowBits bI iIdx hi]
  ring

private theorem findPartKey_beq_iff {bVal bG bI v1 v2 g1 g2 i1 i2 : ℕ} {b1 b2 : Bool}
    (hv1 : v1 < 2 ^ bVal) (hv2 : v2 < 2 ^ bVal) (hg1 : g1 < 2 ^ bG) (hg2 : g2 < 2 ^ bG)
    (hi1 : i1 < 2 ^ bI) (hi2 : i2 < 2 ^ bI) :
    (evalBits (bVal + 1 + bG + bI) (findPartKey bVal bG bI v1 b1 g1 i1) ==
      v2 + 2 ^ bVal * (b2.toNat + 2 * (g2 + 2 ^ bG * i2))) =
    (decide (v1 = v2) && decide (b1 = b2) && decide (g1 = g2) && decide (i1 = i2)) := by
  rw [evalBits_findPartKey b1 hv1 hg1 hi1, Bool.eq_iff_iff]
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hV : v1 = v2 := by
      have hm := congrArg (· % 2 ^ bVal) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at hm
      exact hm
    have hq1 : b1.toNat + 2 * (g1 + 2 ^ bG * i1) = b2.toNat + 2 * (g2 + 2 ^ bG * i2) :=
      Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos bVal) (by omega)
    have hB : b1 = b2 := by cases b1 <;> cases b2 <;> simp at hq1 ⊢ <;> omega
    have hq2 : g1 + 2 ^ bG * i1 = g2 + 2 ^ bG * i2 := by subst hB; omega
    have hG : g1 = g2 := by
      have hm := congrArg (· % 2 ^ bG) hq2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hg1, Nat.mod_eq_of_lt hg2] at hm
      exact hm
    exact ⟨⟨⟨hV, hB⟩, hG⟩, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos bG) (by omega)⟩
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl

/-- Streaming fold step for `findGoodPartition` (`tag`: 0 = B-rec, 1 = A-rec, 2 = end MAX,
3 = end MIN, 4 = end subset). -/
@[expose] def findPartFoldStep (s : FindPartState) : List Bool × (ℕ × ℕ) → FindPartState
  | (_, (tag, idx)) =>
    if tag = 0 then { s with seenB := s.seenB + 1 }
    else if tag = 1 then { s with curCnt := s.curCnt + s.seenB }
    else if tag = 2 then { s with seenB := 0, curCnt := 0, curIScore := s.curIScore + s.curCnt }
    else if tag = 3 then { s with seenB := 0, curCnt := 0, curIScore := s.curIScore - s.curCnt }
    else if tag = 4 then
      if !s.hasBest || s.curIScore < s.bestScore then
        { s with curIScore := 0, bestI := idx, bestScore := s.curIScore, hasBest := true }
      else { s with curIScore := 0 }
    else s

/-- Indexed `(subset, gate)` pairs for `findGoodPartition`. -/
@[expose] def findPartSubGate (subs : List (List ℕ)) (gs : List IntLTFCode) :
    List ((List ℕ × ℕ) × (IntLTFCode × ℕ)) :=
  (List.zipWith Prod.mk subs (List.range subs.length)).flatMap fun si =>
    (List.zipWith Prod.mk gs (List.range gs.length)).map fun gi => (si, gi)

/-- Batched `B`-records (`tag = 0`) across all `(I, g)` and upper-half masks `v`. -/
@[expose] def findPartRecsB (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  let subs := sublistsOfLen k (List.range n)
  let m := n - k
  let M := andEthrBase n gs
  let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
  ((findPartSubGate subs gs).flatMap fun sg => (allMasks (m - m / 2)).map fun v => (sg, v)).flatMap
    fun (((I, iIdx), (g, gIdx)), v) =>
      [ (findPartKey bVal bG bI (2 * thrValB m M (maxLTFOnComp n I g) v) false gIdx iIdx,
          (0, iIdx)),
        (findPartKey bVal bG bI (2 * thrValB m M (minLTFOnComp n I g) v) true gIdx iIdx,
          (0, iIdx)) ]

/-- Batched `A`-records (`tag = 1`) across all `(I, g)` and lower-half masks `u`. -/
@[expose] def findPartRecsA (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  let subs := sublistsOfLen k (List.range n)
  let m := n - k
  let M := andEthrBase n gs
  let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
  ((findPartSubGate subs gs).flatMap fun sg => (allMasks (m / 2)).map fun u => (sg, u)).flatMap
    fun (((I, iIdx), (g, gIdx)), u) =>
      [ (findPartKey bVal bG bI (2 * thrValA m M (maxLTFOnComp n I g) u + 1) false gIdx iIdx,
          (1, iIdx)),
        (findPartKey bVal bG bI (2 * thrValA m M (minLTFOnComp n I g) u + 1) true gIdx iIdx,
          (1, iIdx)) ]

/-- End-of-gate MAX/MIN sentinels (`tag = 2`, `tag = 3`) at `valKey = 4 * M + 2`. -/
@[expose] def findPartGateSent (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  let subs := sublistsOfLen k (List.range n)
  let M := andEthrBase n gs
  let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
  (findPartSubGate subs gs).flatMap fun ((_, iIdx), (_, gIdx)) =>
    [ (findPartKey bVal bG bI (4 * M + 2) false gIdx iIdx, (2, iIdx)),
      (findPartKey bVal bG bI (4 * M + 2) true gIdx iIdx, (3, iIdx)) ]

/-- End-of-subset sentinels (`tag = 4`) at `(gIdx = gs.length, isMin = false, valKey = 0)`. -/
@[expose] def findPartSubSent (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  let subs := sublistsOfLen k (List.range n)
  let M := andEthrBase n gs
  let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
  (List.zipWith Prod.mk subs (List.range subs.length)).map fun si =>
    (findPartKey bVal bG bI 0 false gs.length si.2, (4, si.2))

/-- All sentinel-tagged records emitted by `findGoodPartition n k gs`. -/
@[expose] def findPartAllRecs (n k : ℕ) (gs : List IntLTFCode) : List (List Bool × (ℕ × ℕ)) :=
  findPartRecsB n k gs ++ findPartRecsA n k gs ++ findPartGateSent n k gs ++ findPartSubSent n k gs

/-- Intermediate good-partition finder (after [ChenTalWang2026], Theorem 4.5): deterministically
finds the `k`-subset of `List.range n` minimizing `totalNonForcedCount n I gs` via one batched
LSB radix sort and one streaming fold. -/
@[expose] def findGoodPartition (n k : ℕ) (gs : List IntLTFCode) : List ℕ :=
  let subs := sublistsOfLen k (List.range n)
  let M := andEthrBase n gs
  let bTot := (4 * M + 3).size + 1 + (gs.length + 1).size + (subs.length + 1).size
  let sorted := radixSortLSB bTot (findPartAllRecs n k gs)
  let st := sorted.foldl findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
  let subsIdx := List.zipWith Prod.mk subs (List.range subs.length)
  subsIdx.foldl (fun acc si => if si.2 = st.bestI then si.1 else acc) []

/-! ### 2. Exactness of the batched radix sort and streaming fold -/

private theorem filter_zipWith_range_beq {α : Type*} (xs : List α) (idx : ℕ) :
    (List.zipWith Prod.mk xs (List.range xs.length)).filter (fun p => p.2 == idx) =
      if h : idx < xs.length then [(xs[idx], idx)] else [] := by
  have hzip : List.zipWith Prod.mk xs (List.range xs.length) = xs.zipIdx :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  rw [hzip, List.zipIdx_filter_snd_beq]

private theorem range_pow_split4 {α : Type*} (bVal bG bI : ℕ) (f : ℕ → List α) :
    (List.range (2 ^ (bVal + 1 + bG + bI))).flatMap f =
      (List.range (2 ^ bI)).flatMap fun iIdx =>
      (List.range (2 ^ bG)).flatMap fun gIdx =>
      [false, true].flatMap fun isMin =>
      (List.range (2 ^ bVal)).flatMap fun valKey =>
        f (valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))) := by
  have hmul (A B : ℕ) (h : ℕ → List α) : (List.range (B * A)).flatMap h =
      (List.range B).flatMap fun q => (List.range A).flatMap fun r => h (r + A * q) := by
    rw [← List.flatMap_range_mul B A, List.flatMap_assoc]
    exact List.flatMap_congr fun q _ => by rw [List.flatMap_map]; simp [Nat.add_comm, Nat.mul_comm]
  rw [show 2 ^ (bVal + 1 + bG + bI) = ((2 ^ bI * 2 ^ bG) * 2) * 2 ^ bVal by
      simp only [pow_add, pow_one]; ring, hmul (2 ^ bVal), hmul 2, hmul (2 ^ bG)]
  exact List.flatMap_congr fun _ _ => List.flatMap_congr fun _ _ => by
    rw [show List.range 2 = [0, 1] by decide]; rfl

private theorem findPart_size_bounds (n k : ℕ) (gs : List IntLTFCode) :
    4 * andEthrBase n gs + 3 < 2 ^ (4 * andEthrBase n gs + 3).size ∧
    gs.length + 1 < 2 ^ (gs.length + 1).size ∧
    (sublistsOfLen k (List.range n)).length + 1 <
      2 ^ ((sublistsOfLen k (List.range n)).length + 1).size :=
  ⟨Nat.lt_size_self _, Nat.lt_size_self _, Nat.lt_size_self _⟩

private theorem sum_map_eq_filter {α : Type*} (l : List α) (f : α → ℕ) (p : α → Bool)
    (hp : ∀ x ∈ l, p x = false → f x = 0) :
    (l.map f).sum = ((l.filter p).map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hpa : p a
    · simp [hp a (List.mem_cons_self ..) hpa, ih fun x hx => hp x (List.mem_cons_of_mem _ hx)]
    · simp [ih fun x hx => hp x (List.mem_cons_of_mem _ hx)]

private theorem filter_findPartKey_pair_length {bVal bG bI vMax vMin valKey g' gIdx i' iIdx : ℕ}
    {isMin : Bool} {p1 p2 : ℕ × ℕ}
    (hvMax : vMax < 2 ^ bVal) (hvMin : vMin < 2 ^ bVal) (hv : valKey < 2 ^ bVal)
    (hg' : g' < 2 ^ bG) (hg : gIdx < 2 ^ bG) (hi' : i' < 2 ^ bI) (hi : iIdx < 2 ^ bI) :
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    ([ (findPartKey bVal bG bI vMax false g' i', p1),
       (findPartKey bVal bG bI vMin true g' i', p2) ].filter
        fun r => evalBits (bVal + 1 + bG + bI) r.1 == key).length =
      if i' = iIdx ∧ g' = gIdx ∧ (if isMin then vMin else vMax) = valKey then 1 else 0 := by
  intro key
  simp only [List.filter_cons, List.filter_nil, key]
  rw [findPartKey_beq_iff hvMax hv hg' hg hi' hi, findPartKey_beq_iff hvMin hv hg' hg hi' hi]
  cases isMin <;> simp only [Bool.false_eq_true, Bool.true_eq_false, decide_false, decide_true,
    Bool.and_false, Bool.and_true, ↓reduceIte] <;> split_ifs <;> simp_all

private theorem sum_findPartRecs_indicator (subs : List (List ℕ)) (gs : List IntLTFCode)
    (masks : List (List Bool)) (f : List ℕ → IntLTFCode → List Bool → ℕ)
    (iIdx gIdx valKey rem : ℕ) (hrem : rem < 2) :
    (((findPartSubGate subs gs).flatMap fun sg => masks.map fun v => (sg, v)).map
      fun (((I', i'), (L', g')), v) =>
        if i' = iIdx ∧ g' = gIdx ∧ 2 * f I' L' v + rem = valKey then 1 else 0).sum =
      if h : iIdx < subs.length ∧ gIdx < gs.length ∧ valKey % 2 = rem then
        masks.countP fun v => decide (f subs[iIdx] gs[gIdx] v = valKey / 2)
      else 0 := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map,
    findPartSubGate, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  simp only [List.map_map, Function.comp_def]
  rw [sum_map_eq_filter (List.zipWith Prod.mk subs (List.range subs.length)) _
    (fun si => si.2 == iIdx) (fun si _ hne => List.sum_eq_zero fun _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact List.sum_eq_zero fun _ h2 => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; simp [beq_eq_false_iff_ne.mp hne]),
    filter_zipWith_range_beq]
  by_cases hi_lt : iIdx < subs.length
  · rw [dite_eq_left hi_lt]; simp only [List.map_singleton, List.sum_singleton]
    rw [sum_map_eq_filter (List.zipWith Prod.mk gs (List.range gs.length)) _
      (fun gi => gi.2 == gIdx) (fun gi _ hne => List.sum_eq_zero fun _ h => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp [beq_eq_false_iff_ne.mp hne]),
      filter_zipWith_range_beq]
    by_cases hg_lt : gIdx < gs.length
    · rw [dite_eq_left hg_lt]; simp only [List.map_singleton, List.sum_singleton, true_and]
      by_cases hpar : valKey % 2 = rem
      · rw [dite_eq_left ⟨hi_lt, hg_lt, hpar⟩]
        induction masks with
        | nil => simp
        | cons v vs ihv =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, ihv,
            show (2 * f subs[iIdx] gs[gIdx] v + rem = valKey) ↔
              (f subs[iIdx] gs[gIdx] v = valKey / 2) by omega]
          by_cases hv : f subs[iIdx] gs[gIdx] v = valKey / 2
          · simp [hv]; omega
          · simp [hv]
      · rw [dite_eq_right (fun h => hpar h.2.2)]
        exact List.sum_eq_zero fun _ h => by
          obtain ⟨v, _, rfl⟩ := List.mem_map.mp h
          simp [show 2 * f subs[iIdx] gs[gIdx] v + rem ≠ valKey by omega]
    · rw [dite_eq_right hg_lt, dite_eq_right (fun h => hg_lt h.2.1)]; rfl
  · rw [dite_eq_right hi_lt, dite_eq_right (fun h => hi_lt h.1)]; rfl

private theorem findPart_ltfAbsSum_minMax_le {n k : ℕ} {gs : List IntLTFCode}
    {I' : List ℕ} {L' : IntLTFCode}
    (hI' : I' ∈ sublistsOfLen k (List.range n)) (hL' : L' ∈ gs) :
    ltfAbsSum (n - k) (minLTFOnComp n I' L') ≤ andEthrBase n gs ∧
    ltfAbsSum (n - k) (maxLTFOnComp n I' L') ≤ andEthrBase n gs := by
  obtain ⟨hl', hnd', hlt'⟩ := sublistsOfLen_range_props hI'
  have hcm' : (compIndices n I').length = n - k := by
    rw [(length_compIndices hnd' hlt').1, hl']
  have hM' : ltfAbsSum n L' < andEthrBase n gs := by
    have := le_listMax (f := ltfAbsSum n) hL'; unfold andEthrBase; omega
  have habs := ltfAbsSum_minMaxLTFOnComp_le hnd' hlt' L'
  rw [hcm'] at habs
  exact ⟨habs.1.trans hM'.le, habs.2.trans hM'.le⟩

private theorem filter_findPartRecsBA (isA : Bool) (n k : ℕ) (gs : List IntLTFCode)
    (iIdx gIdx valKey : ℕ) (isMin : Bool)
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    let recs := if isA then findPartRecsA n k gs else findPartRecsB n k gs
    let flt := recs.filter fun r => evalBits (bVal + 1 + bG + bI) r.1 == key
    (∀ key' tag idx, (key', (tag, idx)) ∈ flt → tag = isA.toNat) ∧
    flt.length = if h : iIdx < subs.length ∧ gIdx < gs.length ∧ valKey % 2 = isA.toNat then
      let L' := if isMin then minLTFOnComp n subs[iIdx] gs[gIdx]
                else maxLTFOnComp n subs[iIdx] gs[gIdx]
      if isA then
        (allMasks ((n - k) / 2)).countP fun u => decide (thrValA (n - k) M L' u = valKey / 2)
      else
        (allMasks ((n - k) - (n - k) / 2)).countP fun v =>
          decide (thrValB (n - k) M L' v = valKey / 2)
    else 0 := by
  intro subs M bVal bG bI key recs flt
  obtain ⟨h2bV, h2bG, h2bI⟩ := findPart_size_bounds n k gs
  refine ⟨fun key' tag idx hr => ?_, ?_⟩
  · have hr' := (List.mem_filter.mp hr).1
    dsimp only [recs] at hr'
    cases isA <;>
      simp only [Bool.false_eq_true, ↓reduceIte, findPartRecsB, findPartRecsA, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hr' <;>
      obtain ⟨⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩, _, h | h⟩ := hr' <;> cases h <;> rfl
  · have hlen_branch (masks : List (List Bool)) (valFn : IntLTFCode → List Bool → ℕ)
        (hval : ∀ L' b, ltfAbsSum (n - k) L' ≤ M → valFn L' b ≤ 2 * M)
        (recs' : List (List Bool × (ℕ × ℕ)))
        (hrecs : recs' = ((findPartSubGate subs gs).flatMap fun sg =>
          masks.map fun b => (sg, b)).flatMap fun q =>
            [(findPartKey bVal bG bI
                (2 * valFn (maxLTFOnComp n q.1.1.1 q.1.2.1) q.2 + isA.toNat)
                false q.1.2.2 q.1.1.2, (isA.toNat, q.1.1.2)),
             (findPartKey bVal bG bI
                (2 * valFn (minLTFOnComp n q.1.1.1 q.1.2.1) q.2 + isA.toNat)
                true q.1.2.2 q.1.1.2, (isA.toNat, q.1.1.2))]) :
        (recs'.filter fun r => evalBits (bVal + 1 + bG + bI) r.1 == key).length =
          if h : iIdx < subs.length ∧ gIdx < gs.length ∧ valKey % 2 = isA.toNat then
            masks.countP fun b =>
              decide (valFn (if isMin then minLTFOnComp n subs[iIdx] gs[gIdx]
                else maxLTFOnComp n subs[iIdx] gs[gIdx]) b = valKey / 2)
          else 0 := by
      subst hrecs
      rw [List.filter_flatMap, List.length_flatMap, List.map_congr_left
        (g := fun (((I', i'), (L', g')), b) =>
          if i' = iIdx ∧ g' = gIdx ∧
            2 * valFn (if isMin then minLTFOnComp n I' L' else maxLTFOnComp n I' L') b +
              isA.toNat = valKey then 1 else 0) (fun q hq => by
          obtain ⟨⟨⟨I', i'⟩, ⟨L', g'⟩⟩, hsg, hq'⟩ := List.mem_flatMap.mp hq
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq'
          obtain ⟨si, hsi, hsg'⟩ := List.mem_flatMap.mp hsg
          obtain ⟨gi, hgi, hpair⟩ := List.mem_map.mp hsg'
          cases hpair
          obtain ⟨hI', hi'⟩ := Cslib.ForMathlib.List.zipWith_range_mem_lt hsi
          obtain ⟨hL', hg'⟩ := Cslib.ForMathlib.List.zipWith_range_mem_lt hgi
          obtain ⟨hminM, hmaxM⟩ := findPart_ltfAbsSum_minMax_le hI' hL'
          have hmax_v := hval _ b hmaxM; have hmin_v := hval _ b hminM
          have hisA : isA.toNat ≤ 1 := by cases isA <;> decide
          dsimp only [key, bVal, bG, bI, M, subs] at hi' hg' hmax_v hmin_v ⊢
          rw [filter_findPartKey_pair_length (by omega) (by omega) hv (by omega) hg (by omega) hi]
          cases isMin <;> rfl)]
      simpa using sum_findPartRecs_indicator subs gs masks
        (fun I' L' b => valFn (if isMin then minLTFOnComp n I' L' else maxLTFOnComp n I' L') b)
        iIdx gIdx valKey isA.toNat (by cases isA <;> decide)
    cases isA
    · exact hlen_branch (allMasks ((n - k) - (n - k) / 2)) (fun L' v => thrValB (n - k) M L' v)
        (fun _ v hL => (thrValAB_spec hL [] v).2.1) (findPartRecsB n k gs)
        (by simp only [findPartRecsB, Bool.toNat_false, add_zero]; rfl)
    · exact hlen_branch (allMasks ((n - k) / 2)) (fun L' u => thrValA (n - k) M L' u)
        (fun _ u hL => (thrValAB_spec hL u []).1) (findPartRecsA n k gs) rfl

private theorem flatMap_eq_filter_flatMap {α β : Type} (l : List α) (f : α → List β) (p : α → Bool)
    (hp : ∀ x ∈ l, p x = false → f x = []) : l.flatMap f = (l.filter p).flatMap f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases hpa : p a
    · simp [hp a (List.mem_cons_self ..) hpa, ih fun x hx => hp x (List.mem_cons_of_mem _ hx)]
    · simp [ih fun x hx => hp x (List.mem_cons_of_mem _ hx)]

private theorem filter_findPartGateSent_pair {bVal bG bI M i' g' iIdx gIdx valKey : ℕ}
    {isMin : Bool} (hM : 4 * M + 2 < 2 ^ bVal) (hv : valKey < 2 ^ bVal)
    (hg' : g' < 2 ^ bG) (hg : gIdx < 2 ^ bG) (hi' : i' < 2 ^ bI) (hi : iIdx < 2 ^ bI) :
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    ([ (findPartKey bVal bG bI (4 * M + 2) false g' i', (2, i')),
       (findPartKey bVal bG bI (4 * M + 2) true g' i', (3, i')) ].filter
      fun r => evalBits (bVal + 1 + bG + bI) r.1 == key) =
    if i' = iIdx ∧ g' = gIdx ∧ valKey = 4 * M + 2 then
      [(findPartKey bVal bG bI (4 * M + 2) isMin gIdx iIdx, (if isMin then 3 else 2, iIdx))]
    else [] := by
  intro key
  dsimp only [key]
  simp only [List.filter_cons, List.filter_nil]
  rw [findPartKey_beq_iff hM hv hg' hg hi' hi, findPartKey_beq_iff hM hv hg' hg hi' hi]
  cases isMin <;> by_cases hc : i' = iIdx ∧ g' = gIdx ∧ valKey = 4 * M + 2
  · obtain ⟨rfl, rfl, rfl⟩ := hc; simp
  · simp only [hc, Bool.true_eq_false, decide_true, decide_false, Bool.and_true,
      Bool.and_false, Bool.false_and, ↓reduceIte]
    have hne : (decide (4 * M + 2 = valKey) && decide (g' = gIdx) && decide (i' = iIdx)) =
        false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hc ⟨h.2, h.1.2, h.1.1.symm⟩
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨rfl, rfl, rfl⟩ := hc; simp
  · simp only [hc, Bool.false_eq_true, decide_true, decide_false, Bool.and_true,
      Bool.and_false, Bool.false_and, ↓reduceIte]
    have hne : (decide (4 * M + 2 = valKey) && decide (g' = gIdx) && decide (i' = iIdx)) =
        false := by
      rw [Bool.eq_false_iff]; intro h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hc ⟨h.2, h.1.2, h.1.1.symm⟩
    simp only [hne, Bool.false_eq_true, ↓reduceIte]

private theorem filter_findPartGateSent (n k : ℕ) (gs : List IntLTFCode)
    (iIdx gIdx valKey : ℕ) (isMin : Bool)
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    (findPartGateSent n k gs).filter (fun r => evalBits (bVal + 1 + bG + bI) r.1 == key) =
      if iIdx < subs.length ∧ gIdx < gs.length ∧ valKey = 4 * M + 2 then
        [(findPartKey bVal bG bI (4 * M + 2) isMin gIdx iIdx, (if isMin then 3 else 2, iIdx))]
      else [] := by
  intro subs M bVal bG bI key
  obtain ⟨h2bV, h2bG, h2bI⟩ := findPart_size_bounds n k gs
  dsimp only [findPartGateSent, findPartSubGate]
  rw [List.filter_flatMap, List.flatMap_assoc]
  have hcongr : List.flatMap (fun si => List.flatMap (fun x =>
      List.filter (fun r => evalBits (bVal + 1 + bG + bI) r.1 == key)
        (match x with
        | ((_, i'), (_, g')) =>
          [(findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
              ((sublistsOfLen k (List.range n)).length + 1).size (4 * andEthrBase n gs + 2)
              false g' i', (2, i')),
           (findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
              ((sublistsOfLen k (List.range n)).length + 1).size (4 * andEthrBase n gs + 2)
              true g' i', (3, i'))]))
      (List.map (fun gi => (si, gi)) (List.zipWith Prod.mk gs (List.range gs.length))))
      (List.zipWith Prod.mk subs (List.range subs.length)) =
    List.flatMap (fun si => List.flatMap (fun gi =>
      if si.2 = iIdx ∧ gi.2 = gIdx ∧ valKey = 4 * M + 2 then
        [(findPartKey bVal bG bI (4 * M + 2) isMin gIdx iIdx, (if isMin then 3 else 2, iIdx))]
      else []) (List.zipWith Prod.mk gs (List.range gs.length)))
      (List.zipWith Prod.mk subs (List.range subs.length)) :=
    List.flatMap_congr fun si hsi => by
      rw [List.flatMap_map]
      exact List.flatMap_congr fun gi hgi => by
        rcases si with ⟨_, i'⟩; rcases gi with ⟨_, g'⟩
        have hi' := (Cslib.ForMathlib.List.zipWith_range_mem_lt hsi).2
        have hg' := (Cslib.ForMathlib.List.zipWith_range_mem_lt hgi).2
        dsimp only [subs, M, bVal, bG, bI] at hi' hg' ⊢
        exact filter_findPartGateSent_pair (by omega) hv (by omega) hg (by omega) hi
  rw [hcongr, flatMap_eq_filter_flatMap (List.zipWith Prod.mk subs (List.range subs.length)) _
    (fun si => si.2 == iIdx) (fun si _ hne => by
      rw [List.flatMap_eq_nil_iff]; intro gi _; simp [beq_eq_false_iff_ne.mp hne]),
    filter_zipWith_range_beq]
  by_cases hi_lt : iIdx < subs.length
  · rw [dite_eq_left hi_lt]; simp only [List.flatMap_singleton]
    rw [flatMap_eq_filter_flatMap (List.zipWith Prod.mk gs (List.range gs.length)) _
      (fun gi => gi.2 == gIdx) (fun gi _ hne => by simp [beq_eq_false_iff_ne.mp hne]),
      filter_zipWith_range_beq]
    by_cases hg_lt : gIdx < gs.length
    · rw [dite_eq_left hg_lt]; simp only [List.flatMap_singleton, hi_lt, hg_lt, true_and]
    · rw [dite_eq_right hg_lt]
      simp only [List.flatMap_nil, hg_lt, false_and, and_false, ↓reduceIte]
  · rw [dite_eq_right hi_lt]; simp only [List.flatMap_nil, hi_lt, false_and, ↓reduceIte]

private theorem filter_findPartSubSent (n k : ℕ) (gs : List IntLTFCode)
    (iIdx gIdx valKey : ℕ) (isMin : Bool)
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let key := valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))
    (findPartSubSent n k gs).filter (fun r => evalBits (bVal + 1 + bG + bI) r.1 == key) =
      if iIdx < subs.length ∧ gIdx = gs.length ∧ isMin = false ∧ valKey = 0 then
        [(findPartKey bVal bG bI 0 false gs.length iIdx, (4, iIdx))]
      else [] := by
  intro subs M bVal bG bI key
  obtain ⟨h2bV, h2bG, h2bI⟩ := findPart_size_bounds n k gs
  dsimp only [findPartSubSent]
  rw [List.filter_map]
  have hcongr : ((List.zipWith Prod.mk subs (List.range subs.length)).filter fun si =>
      evalBits (bVal + 1 + bG + bI) (findPartKey bVal bG bI 0 false gs.length si.2) == key) =
      if gIdx = gs.length ∧ isMin = false ∧ valKey = 0 then
        (List.zipWith Prod.mk subs (List.range subs.length)).filter fun si => si.2 == iIdx
      else [] := by
    by_cases hcond : gIdx = gs.length ∧ isMin = false ∧ valKey = 0
    · rw [ite_eq_left hcond]
      refine List.filter_congr fun si hsi => ?_
      have hi' := (Cslib.ForMathlib.List.zipWith_range_mem_lt hsi).2
      dsimp only [key, bVal, bG, bI, M, subs] at hi' ⊢
      rw [findPartKey_beq_iff (by omega) hv (by omega) hg (by omega) hi]
      obtain ⟨rfl, rfl, rfl⟩ := hcond; rw [Bool.eq_iff_iff]; simp
    · rw [ite_eq_right hcond, List.filter_eq_nil_iff]
      intro si hsi
      have hi' := (Cslib.ForMathlib.List.zipWith_range_mem_lt hsi).2
      dsimp only [key, bVal, bG, bI, M, subs] at hi' ⊢
      rw [findPartKey_beq_iff (by omega) hv (by omega) hg (by omega) hi]
      cases isMin <;> simp only [Bool.false_eq_true, decide_false, decide_true, Bool.and_false,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] <;> tauto
  change ((List.zipWith Prod.mk subs (List.range subs.length)).filter fun si =>
      evalBits (bVal + 1 + bG + bI)
        (findPartKey bVal bG bI 0 false gs.length si.2) == key).map _ = _
  rw [hcongr]
  by_cases hcond : gIdx = gs.length ∧ isMin = false ∧ valKey = 0
  · rw [ite_eq_left hcond, filter_zipWith_range_beq]
    by_cases hi_lt : iIdx < subs.length
    · rw [dite_eq_left hi_lt, ite_eq_left ⟨hi_lt, hcond⟩]
      dsimp only [bVal, bG, bI, M, subs]; rfl
    · rw [dite_eq_right hi_lt, ite_eq_right (fun h => hi_lt h.1)]; rfl
  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond h.2)]; rfl

private theorem foldl_findPart_constTag (tag : ℕ) (htag : tag = 0 ∨ tag = 1)
    (l : List (List Bool × (ℕ × ℕ)))
    (hl : ∀ key' tag' idx, (key', (tag', idx)) ∈ l → tag' = tag) (s : FindPartState) :
    l.foldl findPartFoldStep s =
      if tag = 0 then { s with seenB := s.seenB + l.length }
      else { s with curCnt := s.curCnt + l.length * s.seenB } := by
  induction l generalizing s with
  | nil => rcases htag with rfl | rfl <;> simp
  | cons r rs ih =>
    rcases r with ⟨key', tag', idx⟩
    have hr := hl key' tag' idx (List.mem_cons_self ..)
    have hrs : ∀ k' t' i', (k', (t', i')) ∈ rs → t' = tag :=
      fun k' t' i' hx => hl k' t' i' (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons, List.length_cons]
    rcases htag with rfl | rfl
    · simp only [findPartFoldStep, hr, ↓reduceIte]
      rw [ih hrs]; simp; omega
    · simp only [findPartFoldStep, hr, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      rw [ih hrs]; simp; ring

private theorem filter_findPartRecsBA_eq_nil_of_ge (isA : Bool) (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx valKey : ℕ} (isMin : Bool)
    (hi : iIdx < (sublistsOfLen k (List.range n)).length) (hg : gIdx < gs.length)
    (hvk1 : 4 * andEthrBase n gs + 2 ≤ valKey)
    (hvk2 : valKey < 2 ^ (4 * andEthrBase n gs + 3).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    ((if isA then findPartRecsA n k gs else findPartRecsB n k gs).filter fun r =>
      evalBits (bVal + 1 + bG + bI) r.1 ==
        valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))) = [] := by
  intro subs M bVal bG bI
  obtain ⟨_, h2bG, h2bI⟩ := findPart_size_bounds n k gs
  have habs := findPart_ltfAbsSum_minMax_le (List.getElem_mem hi) (List.getElem_mem hg)
  have hML' : ltfAbsSum (n - k) (if isMin then minLTFOnComp n subs[iIdx] gs[gIdx]
      else maxLTFOnComp n subs[iIdx] gs[gIdx]) ≤ M := by
    cases isMin
    · exact habs.2
    · exact habs.1
  have hlen := (filter_findPartRecsBA isA n k gs iIdx gIdx valKey isMin hvk2
    (by omega) (by omega)).2
  dsimp only at hlen
  refine List.length_eq_zero_iff.mp ?_
  rw [hlen]
  by_cases hc : iIdx < subs.length ∧ gIdx < gs.length ∧ valKey % 2 = isA.toNat
  · rw [dite_eq_left hc]
    cases isA
    · simp only [Bool.false_eq_true, ↓reduceIte, List.countP_eq_zero]
      intro v _
      have hv := (thrValAB_spec hML' [] v).2.1
      dsimp only [M, subs] at hv
      simp only [decide_eq_true_eq]
      omega
    · simp only [↓reduceIte, List.countP_eq_zero]
      intro u _
      have hu := (thrValAB_spec hML' u []).1
      dsimp only [M, subs] at hu
      simp only [decide_eq_true_eq]
      omega
  · rw [dite_eq_right hc]

private theorem filter_findPartAllRecs_valKey_ge (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx valKey : ℕ} (isMin : Bool)
    (hi : iIdx < (sublistsOfLen k (List.range n)).length) (hg : gIdx < gs.length)
    (hvk1 : 4 * andEthrBase n gs + 3 ≤ valKey)
    (hvk2 : valKey < 2 ^ (4 * andEthrBase n gs + 3).size) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    ((findPartAllRecs n k gs).filter fun r =>
      evalBits (bVal + 1 + bG + bI) r.1 ==
        valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))) = [] := by
  intro subs M bVal bG bI
  obtain ⟨_, h2bG, h2bI⟩ := findPart_size_bounds n k gs
  have hB0 := filter_findPartRecsBA_eq_nil_of_ge false n k gs isMin hi hg (by omega) hvk2
  have hA0 := filter_findPartRecsBA_eq_nil_of_ge true n k gs isMin hi hg (by omega) hvk2
  have hG := filter_findPartGateSent n k gs iIdx gIdx valKey isMin hvk2 (by omega) (by omega)
  have hS := filter_findPartSubSent n k gs iIdx gIdx valKey isMin hvk2 (by omega) (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hB0 hA0
  dsimp only [subs, M, bVal, bG, bI] at hB0 hA0 hG hS ⊢
  simp only [findPartAllRecs, List.filter_append, hB0, hA0, hG, hS,
    show valKey ≠ 4 * andEthrBase n gs + 2 by omega, show valKey ≠ 0 by omega,
    and_false, ↓reduceIte, List.nil_append]

private theorem foldl_findPart_halfGate_scan (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx : ℕ} (hi : iIdx < (sublistsOfLen k (List.range n)).length) (hg : gIdx < gs.length)
    (isMin : Bool) (s0 : FindPartState) (hsB : s0.seenB = 0) (hsC : s0.curCnt = 0)
    (T : ℕ) (hT : T ≤ 2 * andEthrBase n gs + 1) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let L' := if isMin then minLTFOnComp n subs[iIdx] gs[gIdx]
              else maxLTFOnComp n subs[iIdx] gs[gIdx]
    let p := (List.range T).foldl (fun (st : ℕ × ℕ) (t : ℕ) =>
      let sb := st.1 + ((allMasks ((n - k) - (n - k) / 2)).countP fun v =>
        decide (thrValB (n - k) M L' v = t))
      (sb, st.2 + ((allMasks ((n - k) / 2)).countP fun u =>
        decide (thrValA (n - k) M L' u = t)) * sb)) (0, 0)
    ((List.range T).foldl (fun s t =>
      (((findPartAllRecs n k gs).filter fun r =>
          evalBits (bVal + 1 + bG + bI) r.1 ==
            2 * t + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))) ++
       ((findPartAllRecs n k gs).filter fun r =>
          evalBits (bVal + 1 + bG + bI) r.1 ==
            (2 * t + 1) + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx)))).foldl
        findPartFoldStep s) s0) = { s0 with seenB := p.1, curCnt := p.2 } := by
  intro subs M bVal bG bI L' p
  obtain ⟨h2bV, h2bG, h2bI⟩ := findPart_size_bounds n k gs
  dsimp only [p]
  induction T with
  | zero => cases s0; dsimp only at hsB hsC; simp [hsB, hsC]
  | succ T ih =>
    have hih := ih (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hih,
      List.foldl_append]
    dsimp only [subs, M, bVal, bG, bI, L'] at *
    have hBe := filter_findPartRecsBA false n k gs iIdx gIdx (2 * T) isMin
      (by omega) (by omega) (by omega)
    have hAe := filter_findPartRecsBA true n k gs iIdx gIdx (2 * T) isMin
      (by omega) (by omega) (by omega)
    have hGe := filter_findPartGateSent n k gs iIdx gIdx (2 * T) isMin
      (by omega) (by omega) (by omega)
    have hSe := filter_findPartSubSent n k gs iIdx gIdx (2 * T) isMin
      (by omega) (by omega) (by omega)
    have hBo := filter_findPartRecsBA false n k gs iIdx gIdx (2 * T + 1) isMin
      (by omega) (by omega) (by omega)
    have hAo := filter_findPartRecsBA true n k gs iIdx gIdx (2 * T + 1) isMin
      (by omega) (by omega) (by omega)
    have hGo := filter_findPartGateSent n k gs iIdx gIdx (2 * T + 1) isMin
      (by omega) (by omega) (by omega)
    have hSo := filter_findPartSubSent n k gs iIdx gIdx (2 * T + 1) isMin
      (by omega) (by omega) (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true]
      at hBe hAe hGe hSe hBo hAo hGo hSo
    have hAe0 : (findPartRecsA n k gs).filter _ = [] :=
      List.length_eq_zero_iff.mp (by rw [hAe.2]; simp)
    have hBo0 : (findPartRecsB n k gs).filter _ = [] :=
      List.length_eq_zero_iff.mp (by rw [hBo.2]; simp)
    simp only [findPartAllRecs, List.filter_append, hAe0, hBo0, hGe, hSe, hGo, hSo,
      show 2 * T ≠ 4 * andEthrBase n gs + 2 by omega,
      show 2 * T + 1 ≠ 4 * andEthrBase n gs + 2 by omega,
      show gIdx ≠ gs.length by omega, show 2 * T + 1 ≠ 0 by omega,
      false_and, and_false, ↓reduceIte, List.append_nil, List.nil_append]
    rw [foldl_findPart_constTag 0 (Or.inl rfl) _ hBe.1,
      foldl_findPart_constTag 1 (Or.inr rfl) _ hAo.1]
    simp only [↓reduceIte, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide, hBe.2, hAo.2, hi, hg,
      true_and, Nat.mul_mod_right, Nat.mul_add_mod,
      Nat.mul_div_right _ (by decide : 0 < 2), show (2 * T + 1) / 2 = T by omega,
      List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem foldl_findPart_halfGate (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx : ℕ} (hi : iIdx < (sublistsOfLen k (List.range n)).length) (hg : gIdx < gs.length)
    (isMin : Bool) (s0 : FindPartState) (hsB : s0.seenB = 0) (hsC : s0.curCnt = 0) :
    let subs := sublistsOfLen k (List.range n)
    let M := andEthrBase n gs
    let bVal := (4 * M + 3).size; let bG := (gs.length + 1).size; let bI := (subs.length + 1).size
    let L' := if isMin then minLTFOnComp n subs[iIdx] gs[gIdx]
              else maxLTFOnComp n subs[iIdx] gs[gIdx]
    ((List.range (2 ^ bVal)).flatMap fun valKey =>
      (findPartAllRecs n k gs).filter fun r =>
        evalBits (bVal + 1 + bG + bI) r.1 ==
          valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))).foldl
      findPartFoldStep s0 =
    { s0 with
      curIScore := if isMin then s0.curIScore - thrCount (n - k) L'
                   else s0.curIScore + thrCount (n - k) L' } := by
  intro subs M bVal bG bI L'
  obtain ⟨h2bV, h2bG, h2bI⟩ := findPart_size_bounds n k gs
  have habs := findPart_ltfAbsSum_minMax_le (List.getElem_mem hi) (List.getElem_mem hg)
  have hML' : ltfAbsSum (n - k) L' ≤ M := by
    dsimp only [L']
    cases isMin
    · exact habs.2
    · exact habs.1
  rw [flatMap_range_drop_tail (N := 4 * M + 3) (by omega) _
      (fun vk h1 h2 => filter_findPartAllRecs_valKey_ge n k gs isMin hi hg h1 h2),
    show List.range (4 * M + 3) = List.range (2 * (2 * M + 1) + 1) by congr 1; omega,
    List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
    Cslib.ForMathlib.List.foldl_range_two_mul]
  have hdata := foldl_findPart_halfGate_scan n k gs hi hg isMin s0 hsB hsC (2 * M + 1) le_rfl
  dsimp only at hdata
  rw [foldl_bucket_scan (n - k) M L' (2 * M + 1)] at hdata
  have hcnt : ((allMasks ((n - k) / 2)).map fun u =>
      if thrValA (n - k) M L' u < 2 * M + 1 then
        (allMasks ((n - k) - (n - k) / 2)).countP fun v =>
          decide (thrValB (n - k) M L' v ≤ thrValA (n - k) M L' u)
      else 0).sum = thrCount (n - k) L' := by
    rw [thrCount_eq_sum_masks hML']
    congr 1
    refine List.map_congr_left fun u _ => ?_
    have hu := (thrValAB_spec hML' u []).1
    simp [show thrValA (n - k) M L' u < 2 * M + 1 by omega]
  dsimp only [subs, M, bVal, bG, bI, L'] at hdata hcnt ⊢
  rw [hdata, hcnt]
  have hBs0 := filter_findPartRecsBA_eq_nil_of_ge false n k gs isMin hi hg le_rfl (by omega)
  have hAs0 := filter_findPartRecsBA_eq_nil_of_ge true n k gs isMin hi hg le_rfl (by omega)
  have hGs := filter_findPartGateSent n k gs iIdx gIdx (4 * andEthrBase n gs + 2) isMin
    (by omega) (by omega) (by omega)
  have hSs := filter_findPartSubSent n k gs iIdx gIdx (4 * andEthrBase n gs + 2) isMin
    (by omega) (by omega) (by omega)
  simp only [Bool.false_eq_true, ↓reduceIte] at hBs0 hAs0
  dsimp only at hBs0 hAs0 hGs hSs
  rw [show 2 * (2 * andEthrBase n gs + 1) = 4 * andEthrBase n gs + 2 by omega]
  simp only [findPartAllRecs, List.filter_append, hBs0, hAs0, hGs, hSs, hi, hg, true_and,
    show 4 * andEthrBase n gs + 2 ≠ 0 by omega, and_false, ↓reduceIte, List.nil_append,
    List.append_nil, List.foldl_cons, List.foldl_nil, findPartFoldStep]
  cases isMin <;> cases s0 <;> (dsimp only at hsB hsC; simp [hsB, hsC])

private def findPartBucket (n k : ℕ) (gs : List IntLTFCode) (iIdx gIdx : ℕ) (isMin : Bool)
    (valKey : ℕ) : List (List Bool × (ℕ × ℕ)) :=
  let subs := sublistsOfLen k (List.range n)
  let bVal := (4 * andEthrBase n gs + 3).size
  let bG := (gs.length + 1).size
  let bI := (subs.length + 1).size
  (findPartAllRecs n k gs).filter fun r =>
    evalBits (bVal + 1 + bG + bI) r.1 ==
      valKey + 2 ^ bVal * (isMin.toNat + 2 * (gIdx + 2 ^ bG * iIdx))

private def findPartGateRecs (n k : ℕ) (gs : List IntLTFCode) (iIdx gIdx : ℕ) :
    List (List Bool × (ℕ × ℕ)) :=
  [false, true].flatMap fun isMin =>
    (List.range (2 ^ (4 * andEthrBase n gs + 3).size)).flatMap fun valKey =>
      findPartBucket n k gs iIdx gIdx isMin valKey

private def findPartSubsetRecs (n k : ℕ) (gs : List IntLTFCode) (iIdx : ℕ) :
    List (List Bool × (ℕ × ℕ)) :=
  (List.range (2 ^ (gs.length + 1).size)).flatMap fun gIdx =>
    findPartGateRecs n k gs iIdx gIdx

private theorem foldl_findPart_gatePair (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx : ℕ} (hi : iIdx < (sublistsOfLen k (List.range n)).length) (hg : gIdx < gs.length)
    (s0 : FindPartState) (hsB : s0.seenB = 0) (hsC : s0.curCnt = 0) :
    (findPartGateRecs n k gs iIdx gIdx).foldl findPartFoldStep s0 =
    { s0 with curIScore := s0.curIScore +
        nonForcedCount n (sublistsOfLen k (List.range n))[iIdx] gs[gIdx] } := by
  obtain ⟨hlI, hndI, hltI⟩ := sublistsOfLen_range_props (List.getElem_mem hi)
  have hcm : (compIndices n (sublistsOfLen k (List.range n))[iIdx]).length = n - k :=
    ((length_compIndices hndI hltI).1).trans (by rw [hlI])
  have hF := foldl_findPart_halfGate n k gs hi hg false s0 hsB hsC
  have hT := foldl_findPart_halfGate n k gs hi hg true
    { s0 with curIScore := s0.curIScore +
        thrCount (n - k) (maxLTFOnComp n (sublistsOfLen k (List.range n))[iIdx] gs[gIdx]) } hsB hsC
  simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
  have hle := hcm ▸ thrCount_minLTFOnComp_le_max n (sublistsOfLen k (List.range n))[iIdx] gs[gIdx]
  rw [findPartGateRecs, List.flatMap_cons, List.flatMap_singleton, List.foldl_append]
  cases s0; simp only [findPartBucket, hF, hT, nonForcedCount, hcm, FindPartState.mk.injEq,
    true_and, and_true]; omega

private theorem findPartBucket_of_not_in_gates (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx valKey : ℕ} {isMin : Bool}
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size)
    (hno : ¬ (iIdx < (sublistsOfLen k (List.range n)).length ∧ gIdx < gs.length)) :
    findPartBucket n k gs iIdx gIdx isMin valKey =
      if iIdx < (sublistsOfLen k (List.range n)).length ∧ gIdx = gs.length ∧
          isMin = false ∧ valKey = 0 then
        [(findPartKey (4 * andEthrBase n gs + 3).size (gs.length + 1).size
            ((sublistsOfLen k (List.range n)).length + 1).size 0 false gs.length iIdx,
          (4, iIdx))]
      else [] := by
  unfold findPartBucket
  dsimp only [findPartAllRecs]
  rw [List.filter_append, List.filter_append, List.filter_append]
  have hB := (filter_findPartRecsBA false n k gs iIdx gIdx valKey isMin hv hg hi).2
  have hA := (filter_findPartRecsBA true n k gs iIdx gIdx valKey isMin hv hg hi).2
  have hG := filter_findPartGateSent n k gs iIdx gIdx valKey isMin hv hg hi
  have hS := filter_findPartSubSent n k gs iIdx gIdx valKey isMin hv hg hi
  simp only [Bool.false_eq_true, ↓reduceIte] at hB hA
  dsimp only at hB hA hG hS
  have hB0 : (findPartRecsB n k gs).filter _ = [] :=
    List.length_eq_zero_iff.mp (by rw [hB, dite_eq_right fun h => hno ⟨h.1, h.2.1⟩])
  have hA0 : (findPartRecsA n k gs).filter _ = [] :=
    List.length_eq_zero_iff.mp (by rw [hA, dite_eq_right fun h => hno ⟨h.1, h.2.1⟩])
  rw [hB0, hA0, hG, hS, ite_eq_right (fun h => hno ⟨h.1, h.2.1⟩)]
  simp only [List.nil_append]

private theorem filter_findPartAllRecs_eq_nil (n k : ℕ) (gs : List IntLTFCode)
    {iIdx gIdx valKey : ℕ} {isMin : Bool}
    (hv : valKey < 2 ^ (4 * andEthrBase n gs + 3).size)
    (hg : gIdx < 2 ^ (gs.length + 1).size)
    (hi : iIdx < 2 ^ ((sublistsOfLen k (List.range n)).length + 1).size)
    (hbad : (sublistsOfLen k (List.range n)).length ≤ iIdx ∨ gs.length < gIdx ∨
      (gIdx = gs.length ∧ (isMin = true ∨ valKey ≠ 0))) :
    findPartBucket n k gs iIdx gIdx isMin valKey = [] := by
  rw [findPartBucket_of_not_in_gates n k gs hv hg hi (by omega), ite_eq_right]
  rintro ⟨h1, h2, h3, h4⟩
  rcases hbad with hbad | hbad | ⟨_, rfl | hne⟩ <;> [omega; omega; cases h3; exact hne h4]

private theorem foldl_findPart_subset (n k : ℕ) (gs : List IntLTFCode)
    {iIdx : ℕ} (hi : iIdx < (sublistsOfLen k (List.range n)).length)
    (s0 : FindPartState) (hsB : s0.seenB = 0) (hsC : s0.curCnt = 0) (hsI : s0.curIScore = 0) :
    let score := totalNonForcedCount n (sublistsOfLen k (List.range n))[iIdx] gs
    (findPartSubsetRecs n k gs iIdx).foldl findPartFoldStep s0 =
    if !s0.hasBest || score < s0.bestScore then
      ⟨0, 0, 0, iIdx, score, true⟩
    else ⟨0, 0, 0, s0.bestI, s0.bestScore, s0.hasBest⟩ := by
  intro score
  obtain ⟨h2bV, h2bG, h2bI⟩ := findPart_size_bounds n k gs
  have hgates : ∀ G ≤ gs.length,
      ((List.range G).flatMap (findPartGateRecs n k gs iIdx)).foldl findPartFoldStep s0 =
      { s0 with curIScore := ((gs.take G).map fun L =>
          nonForcedCount n (sublistsOfLen k (List.range n))[iIdx] L).sum } := fun G => by
    induction G with
    | zero => intro _; cases s0; dsimp only at hsI; simp [hsI]
    | succ G ih =>
      intro hG; rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
        ih (by omega), foldl_findPart_gatePair n k gs hi (gIdx := G) (by omega)
          { s0 with curIScore := ((gs.take G).map fun L =>
              nonForcedCount n (sublistsOfLen k (List.range n))[iIdx] L).sum } hsB hsC,
        List.take_succ_eq_append_getElem (by omega), List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton]
  unfold findPartSubsetRecs
  rw [flatMap_range_drop_tail (N := gs.length + 1) (by omega) (findPartGateRecs n k gs iIdx)
      (fun _ _ hg2 => List.flatMap_eq_nil_iff.mpr fun _ _ =>
        List.flatMap_eq_nil_iff.mpr fun _ hvk => filter_findPartAllRecs_eq_nil n k gs
          (List.mem_range.mp hvk) hg2 (by omega) (Or.inr (Or.inl (by omega)))),
    List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
    hgates gs.length le_rfl, List.take_length, findPartGateRecs, List.flatMap_cons,
    List.flatMap_singleton, List.flatMap_eq_nil_iff.mpr fun _ hvk => filter_findPartAllRecs_eq_nil
      n k gs (List.mem_range.mp hvk) (by omega) (by omega) (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)),
    List.append_nil, flatMap_range_drop_tail (N := 1) (by omega) _ fun _ _ h2 =>
      filter_findPartAllRecs_eq_nil n k gs h2 (by omega) (by omega)
        (Or.inr (Or.inr ⟨rfl, Or.inr (by omega)⟩)),
    List.range_one, List.flatMap_singleton,
    findPartBucket_of_not_in_gates n k gs (by omega) (by omega) (by omega) (by omega),
    ite_eq_left ⟨hi, rfl, rfl, rfl⟩, List.foldl_cons, List.foldl_nil, findPartFoldStep]
  cases s0; dsimp only [score, totalNonForcedCount] at hsB hsC ⊢
  simp only [hsB, hsC, show (4 : ℕ) ≠ 0 ∧ (4 : ℕ) ≠ 1 ∧ (4 : ℕ) ≠ 2 ∧ (4 : ℕ) ≠ 3 by decide,
    ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true']
  exact if_congr (or_congr_right decide_eq_true_iff.symm) rfl rfl

private theorem findGoodPartition_foldl_inv (n k : ℕ) (gs : List IntLTFCode)
    (T : ℕ) (hT : T ≤ (sublistsOfLen k (List.range n)).length) :
    let subs := sublistsOfLen k (List.range n)
    let st := ((List.range T).flatMap (findPartSubsetRecs n k gs)).foldl
      findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
    st.seenB = 0 ∧ st.curCnt = 0 ∧ st.curIScore = 0 ∧ (T = 0 → st.hasBest = false) ∧
    (0 < T → st.hasBest = true ∧ ∃ hbi : st.bestI < T,
      st.bestScore = totalNonForcedCount n subs[st.bestI] gs ∧
      ∀ (j : ℕ) (hj : j < T), st.bestScore ≤ totalNonForcedCount n subs[j] gs) := by
  intro subs; change T ≤ subs.length at hT
  induction T with
  | zero => simp
  | succ T ih =>
    obtain ⟨hB, hC, hI, h0, hpos⟩ := ih (by omega)
    set stT := ((List.range T).flatMap (findPartSubsetRecs n k gs)).foldl
      findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩
    have hstep : ((List.range (T + 1)).flatMap (findPartSubsetRecs n k gs)).foldl
        findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩ =
        if !stT.hasBest || decide (totalNonForcedCount n subs[T] gs < stT.bestScore) then
          ⟨0, 0, 0, T, totalNonForcedCount n subs[T] gs, true⟩
        else ⟨0, 0, 0, stT.bestI, stT.bestScore, stT.hasBest⟩ := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.foldl_append,
        foldl_findPart_subset n k gs (by omega : T < subs.length) stT hB hC hI]
    dsimp only; simp only [hstep]
    by_cases hup :
        (!stT.hasBest || decide (totalNonForcedCount n subs[T] gs < stT.bestScore)) = true
    · simp only [hup, ↓reduceIte, true_and, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        false_implies, Nat.zero_lt_succ, forall_const]
      refine ⟨Nat.lt_succ_self T, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjlt
      · exact le_rfl
      · obtain ⟨hHB, _, _, hMin⟩ := hpos (by omega)
        change stT.hasBest = true at hHB
        exact (by
            simp only [hHB, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hup; exact hup :
            totalNonForcedCount n subs[T] gs < stT.bestScore).le.trans (hMin j hjlt)
    · simp only [hup, Bool.false_eq_true, ↓reduceIte, true_and, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, false_implies, Nat.zero_lt_succ, forall_const]
      obtain ⟨hHB, hBI, hBS, hMin⟩ := hpos (Nat.pos_of_ne_zero fun h => by simp [h0 h] at hup)
      refine ⟨hHB, Nat.lt_succ_of_lt hBI, hBS, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjlt
      · simp_all
      · exact hMin j hjlt

private theorem findGoodPartition_spec {n k : ℕ} (hk : k ≤ n) (gs : List IntLTFCode) :
    findGoodPartition n k gs ∈ sublistsOfLen k (List.range n) ∧
    ∀ I ∈ sublistsOfLen k (List.range n),
      totalNonForcedCount n (findGoodPartition n k gs) gs ≤ totalNonForcedCount n I gs := by
  let subs := sublistsOfLen k (List.range n)
  have hsort : radixSortLSB
      ((4 * andEthrBase n gs + 3).size + 1 + (gs.length + 1).size + (subs.length + 1).size)
      (findPartAllRecs n k gs) = (List.range subs.length).flatMap (findPartSubsetRecs n k gs) := by
    rw [radixSortLSB_eq, range_pow_split4]
    exact flatMap_range_drop_tail (N := subs.length)
      (by have := Nat.lt_size_self (subs.length + 1); omega) _ fun _ hi1 hi2 =>
      List.flatMap_eq_nil_iff.mpr fun _ hg => List.flatMap_eq_nil_iff.mpr fun _ _ =>
        List.flatMap_eq_nil_iff.mpr fun _ hvk => filter_findPartAllRecs_eq_nil n k gs
          (List.mem_range.mp hvk) (List.mem_range.mp hg) hi2 (Or.inl hi1)
  obtain ⟨_, _, _, _, hpos⟩ := findGoodPartition_foldl_inv n k gs subs.length le_rfl
  obtain ⟨_, hBI, hBS, hMin⟩ := hpos (by
    rw [length_sublistsOfLen, List.length_range]; exact Nat.choose_pos hk)
  have hfgp : findGoodPartition n k gs = subs[(((List.range subs.length).flatMap
      (findPartSubsetRecs n k gs)).foldl findPartFoldStep ⟨0, 0, 0, 0, 0, false⟩).bestI] := by
    unfold findGoodPartition
    change (List.zipWith Prod.mk subs (List.range subs.length)).foldl _ [] = _
    rw [hsort, Cslib.ForMathlib.List.foldl_pickIndexed_eq subs [] hBI]
  rw [hfgp]
  exact ⟨List.getElem_mem hBI, fun I hI => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hI; exact hBS ▸ hMin j hj⟩

/-- `findGoodPartition n k gs` belongs to `sublistsOfLen k (List.range n)` whenever `k ≤ n`. -/
theorem findGoodPartition_mem_sublistsOfLen {n k : ℕ} (hk : k ≤ n) (gs : List IntLTFCode) :
    findGoodPartition n k gs ∈ sublistsOfLen k (List.range n) :=
  (findGoodPartition_spec hk gs).1

/-- `findGoodPartition n k gs` achieves the exact minimum of `totalNonForcedCount` over all
`k`-subsets of `List.range n`. -/
theorem totalNonForcedCount_findGoodPartition_le_min {n k : ℕ} (hk : k ≤ n)
    (gs : List IntLTFCode) {I : List ℕ} (hI : I ∈ sublistsOfLen k (List.range n)) :
    totalNonForcedCount n (findGoodPartition n k gs) gs ≤ totalNonForcedCount n I gs :=
  (findGoodPartition_spec hk gs).2 I hI

/-- Non-forcing bound for `findGoodPartition` (a step of Theorem 4.5): combining argmin exactness
with the `k`-subset restriction bound gives
`totalNonForcedCount n (findGoodPartition n k gs) gs ≤ 2 ^ (n - k) · |gs| · (4 k / √n)`. -/
theorem totalNonForcedCount_findGoodPartition_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (gs : List IntLTFCode) :
    (totalNonForcedCount n (findGoodPartition n k gs) gs : ℝ) ≤
      (2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  obtain ⟨I, hI, hle⟩ := exists_good_kSubset_totalNonForced_le hn hk gs
  exact (Nat.cast_le.mpr (totalNonForcedCount_findGoodPartition_le_min hk gs hI)).trans hle

/-- Markov bad-column bound for `findGoodPartition` (a step of Theorem 4.5): the number of columns
with strictly more than `T` free bottom gates times `(T + 1)` is at most
`2 ^ (n - k) · |gs| · (4 k / √n)`. -/
theorem countP_badColumns_findGoodPartition_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (gs : List IntLTFCode) (T : ℕ) :
    (((classifyAllColumns n (findGoodPartition n k gs) gs).countP fun ρ =>
        decide (T < #(PartialAssignment.ofOptionList (m := gs.length) ρ).free)) : ℝ) *
        ((T + 1 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (n - k) * (gs.length : ℝ) * (4 * ((k : ℝ) / (n : ℝ)) * Real.sqrt n) := by
  obtain ⟨_, hnd, hlt⟩ := sublistsOfLen_range_props (findGoodPartition_mem_sublistsOfLen hk gs)
  have hmk : (((classifyAllColumns n (findGoodPartition n k gs) gs).countP fun ρ =>
      decide (T < #(PartialAssignment.ofOptionList (m := gs.length) ρ).free)) : ℝ) *
      ((T + 1 : ℕ) : ℝ) ≤
      (totalNonForcedCount n (findGoodPartition n k gs) gs : ℝ) := by
    exact_mod_cast countP_badColumns_le hnd hlt gs T
  exact hmk.trans (totalNonForcedCount_findGoodPartition_le hn hk gs)

end Cslib.Circuits.Boolean.ChenTalWang
