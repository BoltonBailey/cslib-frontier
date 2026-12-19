/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.RelayStations
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Order.SuccPred.Int

/-!
# Routing from the last relay column to the variable stations

The final lane order groups occurrences by signed variable. An upward shift proportional to
the signed variable index leaves room for stations whose group is empty. The higher ports
shift first, so the connecting paths are disjoint even when the shifts span many lanes. The layout
uses the signed-variable bucket order of [Uljaj2026RollingDie,
the fan-order proof]. The coordinates and spacing are original.
See [the checked fan order](https://github.com/luljaj/rolling-die-np/blob/e66bec0db4b21567cfb6b5411a1b718ccc0cec54/DiceReduction/PlesnikFanOrder.lean#L21-L29).
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal

variable {n : ℕ}

/-- Rank of a signed variable in the bottom-to-top order, with positive before negative. -/
@[expose] def bucketRank (key : Fin n × Bool) : ℕ :=
  2 * key.1.val + if key.2 then 0 else 1

/-- The signed bucket rank of a real variable is below both spare stations. -/
theorem bucketRank_lt (key : Fin n × Bool) : bucketRank key < 2 * n := by
  have h := key.1.isLt
  unfold bucketRank
  split <;> omega

/-- Station ranks distinguish signed variables. -/
theorem bucketRank_injective : Function.Injective (@bucketRank n) := by
  rintro ⟨a, u⟩ ⟨b, v⟩ hab
  change 2 * a.val + (if u then 0 else 1) = 2 * b.val + (if v then 0 else 1) at hab
  cases u <;> cases v <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hab
  all_goals
    first
    | omega
    | have heq : a.val = b.val := by omega
      exact Prod.ext (Fin.ext heq) rfl

private theorem buckets_rank (n : ℕ) :
    (buckets n).Pairwise (fun a b => bucketRank a < bucketRank b) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun x _ => by simp [bucketRank], ?_⟩
  have horder : (List.finRange n).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    simp
  apply horder.imp
  intro x y hxy a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [bucketRank] <;> omega

private theorem grouped_rank (F : Formula n) :
    (grouped F).Pairwise (fun a b => bucketRank (target F a) ≤ bucketRank (target F b)) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro key _
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    have hit (k) (hk : k < ((occurrences F).filter
        (fun o => decide (target F o = key))).length) :
        target F ((occurrences F).filter (fun o => decide (target F o = key)))[k] = key :=
      of_decide_eq_true ((List.mem_filter.mp (List.getElem_mem hk)).2)
    rw [hit i hi, hit j hj]
  · apply (buckets_rank n).imp
    intro a b hab x hx y hy
    rw [of_decide_eq_true (List.mem_filter.mp hx).2,
      of_decide_eq_true (List.mem_filter.mp hy).2]
    exact hab.le

/-- Occurrences of one signed variable are consecutive in the grouped lane order. -/
theorem grouped_target_eq_between (F : Formula n) {a b c : Fin (grouped F).length}
    (hab : a < b) (hbc : b < c)
    (same : target F (grouped F)[a.val] = target F (grouped F)[c.val]) :
    target F (grouped F)[a.val] = target F (grouped F)[b.val] := by
  have order := List.pairwise_iff_getElem.mp (grouped_rank F)
  apply bucketRank_injective
  have lower := order _ _ a.isLt b.isLt hab
  have upper := order _ _ b.isLt c.isLt hbc
  rw [← same] at upper
  exact le_antisymm lower upper

private def fanLeft (F : Formula n) : ℤ := (relayPoint (lastCol F).val 0 false).1

private def fanRight (F : Formula n) : ℤ := fanLeft F + 2 * (grouped F).length + 1

private def fanBend (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool) : ℤ :=
  fanLeft F + 2 * ((grouped F).length - (lane.val : ℤ)) - if upper then 1 else 0

/-- The height of a port after making room for all the variable stations below it. -/
@[expose] def fanHeight (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool) : ℕ :=
  laneHeight lane.val upper + 21 + 20 * bucketRank (target F (grouped F)[lane.val])

private def jog (left bend right low high : ℤ) : Route :=
  [(left, low), (bend, low), (bend, high), (right, high)]

/-- Connect a final relay port to its height in the variable grouping. -/
def fanRoute (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool) : Route :=
  jog (fanLeft F) (fanBend F lane upper) (fanRight F)
    (laneHeight lane.val upper) (fanHeight F lane upper)

/-- The fan path starts at the chosen vertex of its occurrence's final relay station. -/
theorem fanRoute_head (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool) :
    (fanRoute F lane upper).head? =
      some (relayStationPoint F (relayId F (lastCol F) (grouped F)[lane.val]) (!upper)) := by
  rw [relayStationPoint_final]
  cases upper <;> rfl

private theorem fanBend_between (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) : fanLeft F < fanBend F lane upper ∧ fanBend F lane upper < fanRight F := by
  have h := lane.isLt
  cases upper <;> simp only [fanBend, fanRight, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem laneHeight_lt_fanHeight (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) : laneHeight lane.val upper < fanHeight F lane upper := by
  unfold fanHeight
  omega

private theorem jog_valid {left bend right low high : ℤ}
    (hb : left < bend) (hr : bend < right) (hh : low < high) :
    IsOrthogonal (jog left bend right low high) ∧ IsSimple (jog left bend right low high) := by
  have hl := hb.trans hr
  have different := ne_of_lt hh
  refine ⟨?_, isSimple_of_segmentContactCheck ?_ ?_⟩
  · simp [jog, IsOrthogonal, List.consecutivePairs, AxisAligned,
      ne_of_lt hb, ne_of_lt hr, different]
  · simp [jog, ne_of_lt hb, ne_of_lt hr, ne_of_lt hl, different]
  · simp only [jog, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) h <;> try exact (h rfl).elim
    all_goals
      simp [segmentContactCheck, consecutiveContact, different, Ne.symm different, hb, hr, hh,
        le_of_lt]

/-- Each route that spreads the final relay ports is simple and orthogonal. -/
theorem fanRoute_valid (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool) :
    IsOrthogonal (fanRoute F lane upper) ∧ IsSimple (fanRoute F lane upper) :=
  jog_valid (fanBend_between F lane upper).1 (fanBend_between F lane upper).2
    (by exact_mod_cast laneHeight_lt_fanHeight F lane upper)

private theorem jog_support {left bend right low high : ℤ}
    (hb : left ≤ bend) (hr : bend ≤ right) (hh : low ≤ high) {p : ℝ × ℝ}
    (hp : p ∈ support (jog left bend right low high)) :
    (p.2 = low ∧ (left : ℝ) ≤ p.1 ∧ p.1 ≤ bend) ∨
    (p.1 = bend ∧ (low : ℝ) ≤ p.2 ∧ p.2 ≤ high) ∨
    (p.2 = high ∧ (bend : ℝ) ≤ p.1 ∧ p.1 ≤ right) := by
  have hb' : (left : ℝ) ≤ bend := by exact_mod_cast hb
  have hr' : (bend : ℝ) ≤ right := by exact_mod_cast hr
  have hh' : (low : ℝ) ≤ high := by exact_mod_cast hh
  obtain ⟨e, he, hpe⟩ := mem_support_iff_segmentPieces.mp hp
  simp only [jog, segmentPieces, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact Or.inl (by simpa [Orthogonal.segment, realPoint, mem_horizontal, hb'] using hpe)
  · exact Or.inr (Or.inl (by simpa [Orthogonal.segment, realPoint, mem_vertical, hh'] using hpe))
  · exact Or.inr (Or.inr (by simpa [Orthogonal.segment, realPoint, mem_horizontal, hr'] using hpe))

private theorem fanRoute_support {F : Formula n} {lane : Fin (grouped F).length}
    {upper : Bool} {p : ℝ × ℝ} (hp : p ∈ support (fanRoute F lane upper)) :
    (p.2 = (laneHeight lane.val upper : ℝ) ∧ (fanLeft F : ℝ) ≤ p.1 ∧
      p.1 ≤ fanBend F lane upper) ∨
    (p.1 = (fanBend F lane upper : ℝ) ∧ (laneHeight lane.val upper : ℝ) ≤ p.2 ∧
      p.2 ≤ fanHeight F lane upper) ∨
    (p.2 = (fanHeight F lane upper : ℝ) ∧ (fanBend F lane upper : ℝ) ≤ p.1 ∧ p.1 ≤ fanRight F) := by
  simpa only [Int.cast_natCast] using
    jog_support (fanBend_between F lane upper).1.le (fanBend_between F lane upper).2.le
      (by exact_mod_cast (laneHeight_lt_fanHeight F lane upper).le) hp

private theorem fanHeight_increasing {F : Formula n} {a b : Fin (grouped F).length}
    {u v : Bool} (h : a < b ∨ a = b ∧ u = false ∧ v = true) :
    laneHeight a.val u < laneHeight b.val v ∧ fanHeight F a u < fanHeight F b v := by
  have hlow : laneHeight a.val u < laneHeight b.val v := by
    rcases h with hab | ⟨rfl, rfl, rfl⟩
    · have hab' : a.val < b.val := hab
      cases u <;> cases v <;> simp [laneHeight] <;> omega
    · simp [laneHeight]
  have hkey : bucketRank (target F (grouped F)[a.val]) ≤
      bucketRank (target F (grouped F)[b.val]) := by
    rcases h with hab | ⟨rfl, _, _⟩
    · exact List.pairwise_iff_getElem.mp (grouped_rank F) _ _ a.isLt b.isLt hab
    · rfl
  refine ⟨hlow, ?_⟩
  unfold fanHeight
  omega

private theorem fanRoute_disjoint_of_lt {F : Formula n} {a b : Fin (grouped F).length}
    {u v : Bool} (h : a < b ∨ a = b ∧ u = false ∧ v = true) :
    Disjoint (support (fanRoute F a u)) (support (fanRoute F b v)) := by
  obtain ⟨hlow, hhigh⟩ := fanHeight_increasing h
  have hbend : fanBend F b v < fanBend F a u := by
    rcases h with hab | ⟨rfl, rfl, rfl⟩
    · have hab' : a.val < b.val := hab
      cases u <;> cases v <;> simp [fanBend] <;> omega
    · simp [fanBend]
  have hlow' : (laneHeight a.val u : ℝ) < laneHeight b.val v := by exact_mod_cast hlow
  have hhigh' : (fanHeight F a u : ℝ) < fanHeight F b v := by exact_mod_cast hhigh
  have hbend' : (fanBend F b v : ℝ) < fanBend F a u := by exact_mod_cast hbend
  have hu : (laneHeight a.val u : ℝ) < fanHeight F a u := by
    exact_mod_cast laneHeight_lt_fanHeight F a u
  have hv : (laneHeight b.val v : ℝ) < fanHeight F b v := by
    exact_mod_cast laneHeight_lt_fanHeight F b v
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  rcases fanRoute_support hp with ⟨ha, _, ha'⟩ | ⟨ha, ha', ha''⟩ | ⟨ha, ha', _⟩ <;>
    rcases fanRoute_support hq with ⟨hb, _, hb'⟩ | ⟨hb, hb', hb''⟩ | ⟨hb, hb', _⟩ <;>
    linarith

/-- Distinct final relay ports have disjoint paths through the variable approach. -/
theorem fanRoute_disjoint (F : Formula n) (a b : Fin (grouped F).length) (u v : Bool)
    (h : a ≠ b ∨ u ≠ v) :
    Disjoint (support (fanRoute F a u)) (support (fanRoute F b v)) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact fanRoute_disjoint_of_lt (Or.inl hab)
  · cases u <;> cases v
    · simp at h
    · exact fanRoute_disjoint_of_lt (Or.inr ⟨rfl, rfl, rfl⟩)
    · exact (fanRoute_disjoint_of_lt (Or.inr ⟨rfl, rfl, rfl⟩)).symm
    · simp at h
  · exact (fanRoute_disjoint_of_lt (Or.inl hba)).symm

private theorem fanHeight_le (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool) :
    fanHeight F lane upper ≤ 60 * F.length + 40 * n := by
  have hLane := lane.isLt.trans_le (grouped_length F).le
  have hVar := (target F (grouped F)[lane.val]).1.isLt
  unfold fanHeight bucketRank laneHeight
  split <;> split <;> omega

/-- The variable approach uses linear width, and expands the height only by a constant
amount for each signed variable. -/
theorem fanRoute_fits (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool)
    {p : Point} (hp : p ∈ fanRoute F lane upper) :
    0 ≤ p.1 ∧ p.1 ≤ (47 * (6 * F.length + 1) + 6 * F.length + 1 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n : ℕ) := by
  have hx : 0 ≤ fanLeft F := by
    unfold fanLeft relayPoint
    positivity
  have hx' : fanRight F ≤ (47 * (6 * F.length + 1) + 6 * F.length + 1 : ℕ) := by
    have h := (lastCol F).isLt.trans_le (columns_eq F).le
    simp only [fanRight, fanLeft, relayPoint, grouped_length]
    omega
  have hl := (fanBend_between F lane upper).1.le
  have hr := (fanBend_between F lane upper).2.le
  have hy := (laneHeight_lt_fanHeight F lane upper).le
  have hy' := fanHeight_le F lane upper
  simp only [fanRoute, jog, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> omega

/-- The variable approach lies to the right of the last relay gap, and meets its boundary
only at the designated relay port. -/
theorem fanRoute_relay_contact (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool)
    {p : ℝ × ℝ} (hp : p ∈ support (fanRoute F lane upper)) :
    (realPoint (relayPoint (lastCol F).val lane.val upper)).1 ≤ p.1 ∧
      (p.1 = (realPoint (relayPoint (lastCol F).val lane.val upper)).1 →
        p = realPoint (relayPoint (lastCol F).val lane.val upper)) := by
  have hx : (realPoint (relayPoint (lastCol F).val lane.val upper)).1 = (fanLeft F : ℝ) := rfl
  have hl : (fanLeft F : ℝ) < fanBend F lane upper := by
    exact_mod_cast (fanBend_between F lane upper).1
  rw [hx]
  rcases fanRoute_support hp with ⟨hy, hlo, _⟩ | ⟨hb, _, _⟩ | ⟨_, hlo, _⟩
  · exact ⟨hlo, fun h => Prod.ext (h.trans hx.symm) hy⟩
  · exact ⟨by linarith, fun h => by linarith⟩
  · exact ⟨by linarith, fun h => by linarith⟩

private def fanTileOrigin (F : Formula n) (lane : Fin (grouped F).length) : Point :=
  (fanRight F, (20 * lane.val + 21 + 20 * bucketRank (target F (grouped F)[lane.val]) : ℕ))

private theorem fanHeight_eq_origin (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) :
    (fanHeight F lane upper : ℝ) = ((fanTileOrigin F lane).2 : ℝ) + if upper then 11 else 8 := by
  have h : (fanHeight F lane upper : ℤ) = (fanTileOrigin F lane).2 + if upper then 11 else 8 := by
    cases upper <;> simp [fanTileOrigin, fanHeight, laneHeight] <;> omega
  cases upper <;> exact_mod_cast h

/-- The variable-side XOR is oriented upward on its right side. Its left source is the
upper endpoint of the final relay's opened slot. -/
def placedFanTile (F : Formula n) (lane : Fin (grouped F).length) : Graph.OrthogonalDrawing :=
  (ExclusiveOr.slabDrawing false).translate (fanTileOrigin F lane)

/-- The fan tile draws the numbered XOR patch in its allocated lane. -/
theorem placedFanTile_planar (F : Formula n) (lane : Fin (grouped F).length) :
    Graph.IsPlanarOrthogonalDrawing ExclusiveOr.slabGraph (placedFanTile F lane) :=
  (ExclusiveOr.slabDrawing_planar false).1.translate (fanTileOrigin F lane)

private theorem fanSlab_support {r : Route} (hr : r ∈ (ExclusiveOr.slabDrawing false).routes) :
    support r ⊆ Set.Icc (0 : ℝ) 45 ×ˢ Set.Icc (0 : ℝ) 19 := by
  apply support_subset_rectangle
  intro z hz
  obtain ⟨hl, hr, hb, ht⟩ := (ExclusiveOr.slabDrawing_planar false).2.2 r hr z hz
  simp only [Set.mem_prod, Set.mem_Icc, realPoint]
  exact ⟨⟨by exact_mod_cast hl, by exact_mod_cast hr⟩,
    ⟨by exact_mod_cast hb, by exact_mod_cast ht⟩⟩

private theorem placedFanTile_band (F : Formula n) (lane : Fin (grouped F).length)
    {r : Route} (hr : r ∈ (placedFanTile F lane).routes) {p : ℝ × ℝ}
    (hp : p ∈ support r) :
    p.1 ∈ Set.Icc (fanRight F : ℝ) ((fanRight F : ℝ) + 45) ∧
      ((fanTileOrigin F lane).2 : ℝ) ≤ p.2 ∧ p.2 ≤ ((fanTileOrigin F lane).2 : ℝ) + 19 := by
  simp only [placedFanTile, Graph.OrthogonalDrawing.translate] at hr
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  obtain ⟨q, hq, rfl⟩ := support_translate (fanTileOrigin F lane) r₀ ▸ hp
  obtain ⟨⟨hx, hx'⟩, ⟨hl, hu⟩⟩ := fanSlab_support hr₀ hq
  simp only [Prod.fst_add, Prod.snd_add, realPoint]
  refine ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
  · change (fanRight F : ℝ) ≤ q.1 + fanRight F
    linarith
  · change q.1 + fanRight F ≤ (fanRight F : ℝ) + 45
    linarith

private theorem fanTile_separated (F : Formula n) (a b : Fin (grouped F).length) (hab : a < b) :
    ((fanTileOrigin F a).2 : ℝ) + 20 ≤ (fanTileOrigin F b).2 := by
  have hkey := List.pairwise_iff_getElem.mp (grouped_rank F) _ _ a.isLt b.isLt hab
  have hlt : a.val < b.val := hab
  have hgap : (fanTileOrigin F a).2 + 20 ≤ (fanTileOrigin F b).2 := by
    simp only [fanTileOrigin]
    omega
  exact_mod_cast hgap

/-- Each variable-side XOR tile has its own lane, even when several occurrences share
the same signed variable. -/
theorem placedFanTile_disjoint (F : Formula n) (a b : Fin (grouped F).length) (hab : a < b)
    {r s : Route} (hr : r ∈ (placedFanTile F a).routes) (hs : s ∈ (placedFanTile F b).routes) :
    Disjoint (support r) (support s) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  linarith [(placedFanTile_band F a hr hp).2.2, (placedFanTile_band F b hs hq).2.1,
    fanTile_separated F a b hab]

/-- Each relay-to-variable route meets the XOR tiles only at its own landing point. -/
theorem fanRoute_tile_contact (F : Formula n) (a b : Fin (grouped F).length) (upper : Bool)
    {r : Route} (hr : r ∈ (placedFanTile F b).routes) {p : ℝ × ℝ}
    (hp : p ∈ support (fanRoute F a upper)) (hq : p ∈ support r) :
    a = b ∧ p = realPoint ((fanRoute F a upper).getLastD (0, 0)) := by
  obtain ⟨⟨hx, _⟩, hl, hh⟩ := placedFanTile_band F b hr hq
  have hb : (fanBend F a upper : ℝ) < fanRight F := by
    exact_mod_cast (fanBend_between F a upper).2
  have hy : p.2 = (fanHeight F a upper : ℝ) ∧ p.1 = fanRight F := by
    rcases fanRoute_support hp with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, hr⟩
    · linarith
    · linarith
    · exact ⟨h, hx.antisymm' hr⟩
  have ha : ((fanTileOrigin F a).2 : ℝ) ≤ p.2 ∧
      p.2 ≤ ((fanTileOrigin F a).2 : ℝ) + 19 := by
    rw [hy.1]
    rw [fanHeight_eq_origin]
    cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;>
      linarith
  refine ⟨?_, Prod.ext hy.2 hy.1⟩
  rcases lt_trichotomy a b with hab | hab | hba
  · linarith [fanTile_separated F a b hab, ha.2]
  · exact hab
  · linarith [fanTile_separated F b a hba, ha.1]

private def lanesBefore (F : Formula n) (rank : ℕ) : ℕ :=
  ((grouped F).filter fun o => decide (bucketRank (target F o) < rank)).length

private theorem lanesBefore_mono (F : Formula n) : Monotone (lanesBefore F) := by
  intro a b hab
  let xs := grouped F
  let left := fun o => decide (bucketRank (target F o) < a)
  let right := fun o => decide (bucketRank (target F o) < b)
  have h : (xs.filter right).filter left = xs.filter left := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases hx : bucketRank (target F x) < a
    · simp [left, right, hx, lt_of_lt_of_le hx hab]
    · simp [left, hx]
  change (xs.filter left).length ≤ (xs.filter right).length
  rw [← h]
  exact List.length_filter_le _ _

private theorem lanesBefore_window (F : Formula n) (lane : Fin (grouped F).length) :
    let rank := bucketRank (target F (grouped F)[lane.val])
    lanesBefore F rank ≤ lane.val ∧ lane.val < lanesBefore F (rank + 1) := by
  let rank := bucketRank (target F (grouped F)[lane.val])
  let xs := grouped F
  have order := List.pairwise_iff_getElem.mp (grouped_rank F)
  have below : (xs.drop lane.val).filter (fun o => decide (bucketRank (target F o) < rank)) =
      [] := by
    apply List.filter_eq_nil_iff.mpr
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
    rw [List.getElem_drop]
    have hb : lane.val + i < xs.length := by
      simp only [List.length_drop] at hi
      omega
    have hle : rank ≤ bucketRank (target F xs[lane.val + i]) := by
      by_cases hz : i = 0
      · subst i
        simp [rank, xs]
      · exact order _ _ lane.isLt hb (by omega)
    exact fun h => (Nat.not_lt_of_ge hle) (of_decide_eq_true h)
  have above :
      (xs.take (lane.val + 1)).filter (fun o => decide (bucketRank (target F o) < rank + 1)) =
        xs.take (lane.val + 1) := by
    apply List.filter_eq_self.mpr
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ho
    rw [List.getElem_take]
    have hi' : i < xs.length := by
      simp only [List.length_take, Nat.lt_min] at hi
      exact hi.2
    have hle : bucketRank (target F xs[i]) ≤ rank := by
      by_cases h : i = lane.val
      · subst i
        exact le_rfl
      · apply order _ _ hi' lane.isLt
        simp only [List.length_take, Nat.lt_min] at hi
        omega
    exact decide_eq_true (Nat.lt_succ_of_le hle)
  constructor
  · have h := congrArg (List.filter (fun o => decide (bucketRank (target F o) < rank)))
      (List.take_append_drop lane.val xs)
    rw [List.filter_append, below, List.append_nil] at h
    change (xs.filter _).length ≤ lane.val
    rw [← h]
    exact (List.length_filter_le _ _).trans (by simp)
  · have h := ((List.take_sublist (lane.val + 1) xs).filter
      (fun o => decide (bucketRank (target F o) < rank + 1))).length_le
    rw [above, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt lane.isLt)] at h
    exact h

/-- The base of the twenty-unit lane reserved for a signed variable station.
The spare pair uses the first two reserves after all real variable groups. -/
def variableBaseHeight (F : Formula n) (rank : ℕ) : ℕ :=
  20 * (lanesBefore F rank + rank)

/-- Each reserved station lane ends before the next station lane starts. -/
theorem variableBaseHeight_succ (F : Formula n) (rank : ℕ) :
    variableBaseHeight F rank + 20 ≤ variableBaseHeight F (rank + 1) := by
  have h := lanesBefore_mono F (show rank ≤ rank + 1 by omega)
  unfold variableBaseHeight
  omega

/-- The reserves for all variable stations and the spare pair fit in linear height. -/
theorem variableBaseHeight_le (F : Formula n) (rank : ℕ) (hrank : rank ≤ 2 * n + 2) :
    variableBaseHeight F rank ≤ 60 * F.length + 40 * n + 40 := by
  have h := (List.length_filter_le
    (p := fun o => decide (bucketRank (target F o) < rank)) (grouped F)).trans
      (grouped_length F).le
  change lanesBefore F rank ≤ 3 * F.length at h
  unfold variableBaseHeight
  omega

private theorem fanTile_between_variables (F : Formula n) (lane : Fin (grouped F).length) :
    let rank := bucketRank (target F (grouped F)[lane.val])
    ((variableBaseHeight F rank + 20 : ℕ) : ℤ) < (fanTileOrigin F lane).2 ∧
      (fanTileOrigin F lane).2 + 19 ≤ (variableBaseHeight F (rank + 1) : ℕ) := by
  have ⟨hl, hr⟩ := lanesBefore_window F lane
  simp only [variableBaseHeight, fanTileOrigin]
  omega

/-- A fan tile's entire support stays between the two consecutive station reserves. -/
theorem placedFanTile_between_variables (F : Formula n) (lane : Fin (grouped F).length)
    {r : Route} (hr : r ∈ (placedFanTile F lane).routes) {p : ℝ × ℝ}
    (hp : p ∈ support r) :
    let rank := bucketRank (target F (grouped F)[lane.val])
    (variableBaseHeight F rank : ℝ) + 20 < p.2 ∧
      p.2 ≤ (variableBaseHeight F (rank + 1) : ℝ) := by
  have ⟨hlo, hhi⟩ := fanTile_between_variables F lane
  obtain ⟨_, hl, hu⟩ := placedFanTile_band F lane hr hp
  have hlo' : (variableBaseHeight F (bucketRank (target F (grouped F)[lane.val])) : ℝ) +
      20 < ((fanTileOrigin F lane).2 : ℝ) := by exact_mod_cast hlo
  have hhi' : ((fanTileOrigin F lane).2 : ℝ) + 19 ≤
      (variableBaseHeight F (bucketRank (target F (grouped F)[lane.val]) + 1) : ℝ) := by
    exact_mod_cast hhi
  exact ⟨hlo'.trans_le hl, hu.trans hhi'⟩

private theorem variableBaseHeight_zero (F : Formula n) : variableBaseHeight F 0 = 0 := by
  simp [variableBaseHeight, lanesBefore]

/-- The source and exit of a variable station lie on the rail just below and above
its occurrence tiles. The two ports are distinct even with no occurrences. -/
def variableRailPoint (F : Formula n) (rank : ℕ) (exit : Bool) : Point :=
  (fanRight F + 45,
    (if exit then variableBaseHeight F (rank + 1) - 4 else variableBaseHeight F rank + 8 : ℕ))

/-- The station rail is at a single column, linear in the number of clauses. -/
theorem variableRailPoint_column (F : Formula n) (rank : ℕ) (exit : Bool) :
    (variableRailPoint F rank exit).1 = (288 * F.length + 92 : ℕ) := by
  simp only [variableRailPoint, fanRight, fanLeft, relayPoint, lastCol_val, grouped_length]
  omega

/-- All station terminals, including the spare pair, stay within the height budget. -/
theorem variableRailPoint_height (F : Formula n) (rank : ℕ) (exit : Bool)
    (hrank : rank ≤ 2 * n + 1) :
    8 ≤ (variableRailPoint F rank exit).2 ∧
      (variableRailPoint F rank exit).2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
  have h := variableBaseHeight_le F (rank + 1) (by omega)
  have hnext := variableBaseHeight_succ F rank
  simp only [variableRailPoint]
  split <;> omega

/-- Every station terminal fits the variable rail's linear-size rectangle. -/
theorem variableRailPoint_bounds (F : Formula n) (rank : ℕ) (exit : Bool)
    (hrank : rank ≤ 2 * n + 1) :
    0 ≤ (variableRailPoint F rank exit).1 ∧
      (variableRailPoint F rank exit).1 ≤ (288 * F.length + 92 : ℕ) ∧
      0 ≤ (variableRailPoint F rank exit).2 ∧
      (variableRailPoint F rank exit).2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
  have hx := variableRailPoint_column F rank exit
  have hy := variableRailPoint_height F rank exit hrank
  exact ⟨by omega, hx.le, by omega, hy.2⟩

/-- New fan vertices lie in the fan column, strictly west of the station rail. -/
theorem placedFanTile_newPositions_columns (F : Formula n) (lane : Fin (grouped F).length)
    {p : Point} (hp : p ∈ (placedFanTile F lane).positions.drop 4) :
    (288 * F.length + 47 : ℕ) ≤ p.1 ∧ p.1 < (288 * F.length + 92 : ℕ) := by
  simp only [placedFanTile, Graph.OrthogonalDrawing.translate, ← List.map_drop] at hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have inside := ExclusiveOr.slabDrawing_newPositions_between_walls false q hq
  have rail := variableRailPoint_column F 0 false
  change fanRight F + 45 = _ at rail
  change (288 * F.length + 47 : ℕ) ≤ q.1 + fanRight F ∧
    q.1 + fanRight F < (288 * F.length + 92 : ℕ)
  omega

/-- The height of the final spare port, just inside the upper return corridor. -/
theorem variableRailPoint_last_height (F : Formula n) :
    (variableRailPoint F (2 * n + 1) true).2 = (60 * F.length + 40 * n + 36 : ℕ) := by
  have all : ((grouped F).filter fun o => decide (bucketRank (target F o) < 2 * n + 2)) =
      grouped F := by
    apply List.filter_eq_self.mpr
    intro o _
    have h := (target F o).1.isLt
    simpa only [decide_eq_true_eq] using
      (show bucketRank (target F o) < 2 * n + 2 by unfold bucketRank; split <;> omega)
  have count : lanesBefore F (2 * n + 2) = 3 * F.length := by
    rw [lanesBefore, all, grouped_length]
  simp only [variableRailPoint, ite_true, variableBaseHeight, show 2 * n + 1 + 1 = 2 * n + 2 by
    omega, count]
  omega

/-- All fan-tile vertices and listed route points fit within the same station rail box. -/
theorem placedFanTile_fits (F : Formula n) (lane : Fin (grouped F).length) :
    Graph.drawingFits (placedFanTile F lane) (288 * F.length + 92) (60 * F.length + 40 * n) := by
  have hcolumn := variableRailPoint_column F 0 false
  change fanRight F + 45 = _ at hcolumn
  have hx : 0 ≤ fanRight F := by
    unfold fanRight fanLeft relayPoint
    positivity
  have hb := lane.isLt.trans_le (grouped_length F).le
  have hv := (target F (grouped F)[lane.val]).1.isLt
  have hy : 0 ≤ (fanTileOrigin F lane).2 := by unfold fanTileOrigin; positivity
  have ht : (fanTileOrigin F lane).2 + 19 ≤ (60 * F.length + 40 * n : ℕ) := by
    simp only [fanTileOrigin, bucketRank]
    split <;> omega
  have shift {p : Point} (bound : 0 ≤ p.1 ∧ p.1 ≤ 45 ∧ 0 ≤ p.2 ∧ p.2 ≤ 19) :
      0 ≤ (p + fanTileOrigin F lane).1 ∧
        (p + fanTileOrigin F lane).1 ≤ (288 * F.length + 92 : ℕ) ∧
        0 ≤ (p + fanTileOrigin F lane).2 ∧
        (p + fanTileOrigin F lane).2 ≤ (60 * F.length + 40 * n : ℕ) := by
    simp only [Prod.fst_add, Prod.snd_add]
    change 0 ≤ p.1 + fanRight F ∧ p.1 + fanRight F ≤ (288 * F.length + 92 : ℕ) ∧ _
    omega
  have fit := (ExclusiveOr.slabDrawing_planar false).2
  constructor
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact shift (fit.1 q hq)
  · intro r hr p hp
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
    exact shift (fit.2 r₀ hr₀ p₀ hp₀)

/-- A fan tile's entire support stays between the end of the fan corridor and the variable rail,
within the height of the occurrence lanes. -/
theorem placedFanTile_support_bounds (F : Formula n) (lane : Fin (grouped F).length)
    {r : Route} (hr : r ∈ (placedFanTile F lane).routes) :
    support r ⊆ Set.Icc (288 * (F.length : ℝ) + 47) (288 * (F.length : ℝ) + 92) ×ˢ
      Set.Icc 0 (60 * (F.length : ℝ) + 40 * (n : ℝ)) := by
  have hcol := variableRailPoint_column F 0 false
  change fanRight F + 45 = _ at hcol
  have hfit := (placedFanTile_fits F lane).2 r hr
  intro q hq
  have ⟨⟨hx, hx'⟩, _, _⟩ := placedFanTile_band F lane hr hq
  have ⟨_, _, hy, hy'⟩ := support_bounds_of_points hfit hq
  refine ⟨⟨?_, ?_⟩, ⟨by exact_mod_cast hy, ?_⟩⟩
  · cast_linarith only [hcol, hx]
  · cast_linarith only [hcol, hx']
  · exact_mod_cast hy'

/-- Station intervals are nondegenerate and separated by space for the host-cycle connector. -/
theorem variableRailPoint_order (F : Formula n) (rank : ℕ) :
    (variableRailPoint F rank false).2 < (variableRailPoint F rank true).2 ∧
      (variableRailPoint F rank true).2 < (variableRailPoint F (rank + 1) false).2 := by
  have h := variableBaseHeight_succ F rank
  simp only [variableRailPoint, Bool.false_eq_true, ite_false, ite_true]
  omega

/-- Both occurrence terminals are within the interval for their own signed variable. -/
theorem fanHeight_between_station_ends (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) :
    let rank := bucketRank (target F (grouped F)[lane.val])
    (variableRailPoint F rank false).2 < (fanHeight F lane upper : ℤ) ∧
      (fanHeight F lane upper : ℤ) < (variableRailPoint F rank true).2 := by
  have ⟨hlo, hhi⟩ := fanTile_between_variables F lane
  cases upper <;> simp only [variableRailPoint, fanHeight, fanTileOrigin, laneHeight,
    Bool.false_eq_true, ite_false, ite_true] at hlo hhi ⊢ <;> omega

/-- The variable-facing terminal of a fan tile at its lower or upper port. -/
@[expose] def fanRailPoint (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool) : Point :=
  ((variableRailPoint F 0 false).1, fanHeight F lane upper)

/-- The four boundary labels are the two relay landings followed by the lower and upper
terminals on the variable rail. -/
theorem placedFanTile_terminals (F : Formula n) (lane : Fin (grouped F).length) :
    (placedFanTile F lane).positions.take 4 =
      [(fanRoute F lane true).getLastD (0, 0), (fanRoute F lane false).getLastD (0, 0),
        fanRailPoint F lane false, fanRailPoint F lane true] := by
  simp only [placedFanTile, Graph.OrthogonalDrawing.translate, ← List.map_take,
    ExclusiveOr.slabDrawing_terminals, Bool.false_eq_true, ite_false]
  simp [fanRoute, jog, fanTileOrigin, fanHeight, laneHeight, Prod.mk_add_mk, fanRailPoint,
    variableRailPoint]
  omega

/-- Join two successive XOR tiles on the variable station's upward rail. -/
@[expose] def fanRail (F : Formula n) (a b : Fin (grouped F).length) : Route :=
  [fanRailPoint F a true, fanRailPoint F b false]

private theorem fanRail_support (F : Formula n) (a b : Fin (grouped F).length) (hab : a < b)
    {p : ℝ × ℝ} (hp : p ∈ support (fanRail F a b)) :
    p.1 = (fanRight F : ℝ) + 45 ∧
      (fanHeight F a true : ℝ) ≤ p.2 ∧ p.2 ≤ fanHeight F b false := by
  have hheight := (fanHeight_increasing (F := F) (u := true) (v := false) (Or.inl hab)).2.le
  have hheight' : (fanHeight F a true : ℝ) ≤ fanHeight F b false := by exact_mod_cast hheight
  rw [fanRail, support_pair, Orthogonal.segment] at hp
  simpa [fanRailPoint, variableRailPoint, realPoint, mem_vertical, hheight'] using hp

/-- A placed fan tile touches the variable rail only at its two designated ports. -/
theorem placedFanTile_rail_contact (F : Formula n) (lane : Fin (grouped F).length)
    {r : Route} (hr : r ∈ (placedFanTile F lane).routes) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hx : p.1 = ((variableRailPoint F 0 false).1 : ℝ)) :
    ∃ upper, p = realPoint (fanRailPoint F lane upper) := by
  have hx' : p.1 = (fanRight F : ℝ) + 45 := by simpa [variableRailPoint] using hx
  simp only [placedFanTile, Graph.OrthogonalDrawing.translate] at hr
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  obtain ⟨q, hq, rfl⟩ := support_translate (fanTileOrigin F lane) r₀ ▸ hp
  have hqx : q.1 = 45 := by
    simp only [Prod.fst_add, realPoint, fanTileOrigin] at hx'
    linarith
  have hy := (fanSlab_support hr₀ hq).2
  have hv : q ∈ Orthogonal.segment (45, 0) (45, 19) := by
    simpa [Orthogonal.segment, realPoint, mem_vertical, hqx] using hy
  obtain ⟨z, hz, rfl⟩ := ExclusiveOr.slabDrawing_vertical_contacts false hr₀ (Or.inr rfl) hq hv
  simp only [ExclusiveOr.slabDrawing_terminals, Bool.false_eq_true, ite_false, List.mem_cons,
    List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · norm_num [realPoint] at hqx
  · norm_num [realPoint] at hqx
  · refine ⟨false, Prod.ext ?_ ?_⟩
    · simp [fanRailPoint, variableRailPoint, fanTileOrigin, realPoint, add_comm]
    · simpa [fanRailPoint, realPoint, add_comm] using (fanHeight_eq_origin F lane false).symm
  · refine ⟨true, Prod.ext ?_ ?_⟩
    · simp [fanRailPoint, variableRailPoint, fanTileOrigin, realPoint, add_comm]
    · simpa [fanRailPoint, realPoint, add_comm] using (fanHeight_eq_origin F lane true).symm

/-- An upward connector between consecutive fan tiles is a nondegenerate vertical segment. -/
theorem fanRail_valid (F : Formula n) (a b : Fin (grouped F).length) (hab : a < b) :
    IsOrthogonal (fanRail F a b) ∧ IsSimple (fanRail F a b) := by
  have h := (fanHeight_increasing (F := F) (u := true) (v := false) (Or.inl hab)).2
  apply pair_valid
  exact ⟨Or.inl rfl, fun he => by
    have hs := congrArg Prod.snd he
    change (fanHeight F a true : ℤ) = (fanHeight F b false : ℤ) at hs
    omega⟩

/-- A connector between consecutive lanes can meet only the two adjacent fan tiles. -/
theorem fanRail_tile_contact (F : Formula n) (a b i : Fin (grouped F).length)
    (hab : a.val + 1 = b.val) {r : Route} (hr : r ∈ (placedFanTile F i).routes)
    {p : ℝ × ℝ} (hp : p ∈ support (fanRail F a b)) (hq : p ∈ support r) :
    (i = a ∧ p = realPoint ((fanRail F a b).headD (0, 0))) ∨
      (i = b ∧ p = realPoint ((fanRail F a b).getLastD (0, 0))) := by
  have hab' : a < b := by change a.val < b.val; omega
  obtain ⟨hx, hlo, hhi⟩ := fanRail_support F a b hab' hp
  obtain ⟨_, hmin, hmax⟩ := placedFanTile_band F i hr hq
  have hi : i = a ∨ i = b := by
    rw [fanHeight_eq_origin F a true] at hlo
    rw [fanHeight_eq_origin F b false] at hhi
    simp only [ite_true, Bool.false_eq_true, ite_false] at hlo hhi
    rcases lt_trichotomy i a with hia | hia | hai
    · linarith [fanTile_separated F i a hia]
    · exact Or.inl hia
    · rcases lt_trichotomy i b with hib | hib | hbi
      · have h₁ : a.val < i.val := hai
        have h₂ : i.val < b.val := hib
        omega
      · exact Or.inr hib
      · linarith [fanTile_separated F b i hbi]
  obtain ⟨u, hu⟩ := placedFanTile_rail_contact F i hr hq (by simpa [variableRailPoint] using hx)
  have hy : p.2 = (fanHeight F i u : ℝ) := congrArg Prod.snd hu
  rcases hi with rfl | rfl
  · apply Or.inl
    refine ⟨rfl, ?_⟩
    cases u
    · have h := (fanHeight_increasing (F := F) (a := i) (b := i)
        (Or.inr ⟨rfl, rfl, rfl⟩)).2
      cast_linarith [h]
    · exact hu
  · apply Or.inr
    refine ⟨rfl, ?_⟩
    cases u
    · exact hu
    · have h := (fanHeight_increasing (F := F) (a := i) (b := i)
        (Or.inr ⟨rfl, rfl, rfl⟩)).2
      cast_linarith [h]

private theorem fanHeight_lower_lt_upper {F : Formula n} {a b : Fin (grouped F).length}
    (hab : a ≤ b) : fanHeight F a false < fanHeight F b true :=
  (fanHeight_increasing ((lt_or_eq_of_le hab).imp id fun e => ⟨e, rfl, rfl⟩)).2

/-- Successive rail intervals are disjoint, including when they end and start at
different terminals of the same tile. -/
theorem fanRail_disjoint (F : Formula n) {a b c d : Fin (grouped F).length}
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) :
    Disjoint (support (fanRail F a b)) (support (fanRail F c d)) := by
  have sep : fanHeight F b false < fanHeight F c true :=
    fanHeight_lower_lt_upper hbc
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hi := (fanRail_support F a b hab hp).2.2
  have hj := (fanRail_support F c d hcd hq).2.1
  cast_linarith only [sep, hi, hj]

/-- Join the exit of a signed variable station to the entry of the next station. -/
@[expose] def variableBridge (F : Formula n) (rank : ℕ) : Route :=
  [variableRailPoint F rank true, variableRailPoint F (rank + 1) false]

/-- The bridge between adjacent signed variable stations is a nondegenerate vertical segment. -/
theorem variableBridge_valid (F : Formula n) (rank : ℕ) :
    IsOrthogonal (variableBridge F rank) ∧ IsSimple (variableBridge F rank) := by
  exact pair_valid ⟨Or.inl rfl, fun h =>
    (variableRailPoint_order F rank).2.ne (congrArg Prod.snd h)⟩

private theorem variableBridge_support (F : Formula n) (rank : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ support (variableBridge F rank)) :
    p.1 = (fanRight F : ℝ) + 45 ∧
      ((variableRailPoint F rank true).2 : ℝ) ≤ p.2 ∧
      p.2 ≤ ((variableRailPoint F (rank + 1) false).2 : ℝ) := by
  have ht := (variableRailPoint_order F rank).2.le
  have hle : ((variableRailPoint F rank true).2 : ℝ) ≤
      ((variableRailPoint F (rank + 1) false).2 : ℝ) := by exact_mod_cast ht
  have hle' : ((variableBaseHeight F (rank + 1) - 4 : ℕ) : ℝ) ≤
      (variableBaseHeight F (rank + 1) : ℝ) + 8 := by simpa [variableRailPoint] using hle
  rw [variableBridge, support_pair, Orthogonal.segment] at hp
  simpa [realPoint, mem_vertical, hle', variableRailPoint] using hp

/-- The straight bridges between adjacent stations fit in the variable rail's box. -/
theorem variableBridge_point_bounds (F : Formula n) (rank : Fin (2 * n + 1))
    {p : Point} (hp : p ∈ variableBridge F rank.val) :
    0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
  have h := rank.isLt
  simp only [variableBridge, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact variableRailPoint_bounds F rank.val true (by omega)
  · exact variableRailPoint_bounds F (rank.val + 1) false (by omega)

private theorem station_entry_mono (F : Formula n) :
    Monotone (fun i => (variableRailPoint F i false).2) :=
  (strictMono_nat_of_lt_succ fun i =>
    (variableRailPoint_order F i).1.trans (variableRailPoint_order F i).2).monotone

private theorem station_exit_mono (F : Formula n) :
    Monotone (fun i => (variableRailPoint F i true).2) :=
  (strictMono_nat_of_lt_succ fun i =>
    (variableRailPoint_order F i).2.trans (variableRailPoint_order F (i + 1)).1).monotone

/-- Both terminals of an earlier station lie below both terminals of a later one. -/
theorem variableRailPoint_lt (F : Formula n) {a b : ℕ} (hab : a < b)
    (e f : Bool) : (variableRailPoint F a e).2 < (variableRailPoint F b f).2 := by
  have ha := (variableRailPoint_order F a).1.le
  have hb := (variableRailPoint_order F b).1.le
  have h : (variableRailPoint F a true).2 < (variableRailPoint F b false).2 :=
    (variableRailPoint_order F a).2.trans_le (station_entry_mono F (Nat.succ_le_of_lt hab))
  cases e <;> cases f <;> omega

/-- The host-cycle bridges on the variable rail are pairwise disjoint. -/
theorem variableBridge_disjoint (F : Formula n) {a b : ℕ} (hab : a < b) :
    Disjoint (support (variableBridge F a)) (support (variableBridge F b)) := by
  apply Set.disjoint_left.mpr
  intro p ha hb
  have horder := (station_entry_mono F (Nat.succ_le_of_lt hab)).trans_lt
    (variableRailPoint_order F b).1
  have horder' : ((variableRailPoint F (a + 1) false).2 : ℝ) <
      ((variableRailPoint F b true).2 : ℝ) := by exact_mod_cast horder
  exact (not_lt_of_ge ((variableBridge_support F b hb).2.1.trans
    (variableBridge_support F a ha).2.2)) horder'

/-- A bridge touches a closed station band only at the exit of its lower station
or the entry of its upper station. -/
private theorem variableBridge_stationBand_contact (F : Formula n) (rank station : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ support (variableBridge F rank))
    (lo : ((variableRailPoint F station false).2 : ℝ) ≤ p.2)
    (hi : p.2 ≤ ((variableRailPoint F station true).2 : ℝ)) :
    (station = rank ∧ p = realPoint (variableRailPoint F station true)) ∨
      (station = rank + 1 ∧ p = realPoint (variableRailPoint F station false)) := by
  obtain ⟨x, start, finish⟩ := variableBridge_support F rank hp
  have lower : rank ≤ station := by
    by_contra! earlier
    have separated := variableRailPoint_lt F earlier true true
    cast_linarith only [separated, hi, start]
  have upper : station ≤ rank + 1 := by
    by_contra! later
    have separated := variableRailPoint_lt F later false false
    cast_linarith only [separated, lo, finish]
  have atLine (exit : Bool) : p.1 = (realPoint (variableRailPoint F station exit)).1 := by
    simpa [variableRailPoint, realPoint] using x
  rcases (show station = rank ∨ station = rank + 1 by omega) with rfl | rfl
  · exact Or.inl ⟨rfl, Prod.ext (atLine true) (hi.antisymm start)⟩
  · exact Or.inr ⟨rfl, Prod.ext (atLine false) (finish.antisymm lo)⟩

/-- A bridge between signed variable stations misses every occurrence tile. -/
theorem variableBridge_disjoint_tile (F : Formula n) (rank : ℕ)
    (lane : Fin (grouped F).length) {r : Route} (hr : r ∈ (placedFanTile F lane).routes) :
    Disjoint (support (variableBridge F rank)) (support r) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hx, hlo, hhi⟩ := variableBridge_support F rank hp
  obtain ⟨upper, heq⟩ := placedFanTile_rail_contact F lane hr hq
    (by simpa [variableRailPoint] using hx)
  have hy : p.2 = (fanHeight F lane upper : ℝ) := congrArg Prod.snd heq
  let k := bucketRank (target F (grouped F)[lane.val])
  have window := fanHeight_between_station_ends F lane upper
  change (variableRailPoint F k false).2 < (fanHeight F lane upper : ℤ) ∧
    (fanHeight F lane upper : ℤ) < (variableRailPoint F k true).2 at window
  by_cases h : k ≤ rank
  · have hlt : (fanHeight F lane upper : ℤ) < (variableRailPoint F rank true).2 :=
      window.2.trans_le (station_exit_mono F h)
    cast_linarith [hlt]
  · have hlt : (variableRailPoint F (rank + 1) false).2 < (fanHeight F lane upper : ℤ) :=
      (station_entry_mono F (Nat.lt_of_not_ge h)).trans_lt window.1
    cast_linarith [hlt]

/-- A bridge between signed stations is disjoint from a fan rail within one station. -/
theorem variableBridge_disjoint_fanRail (F : Formula n) (rank : ℕ)
    {a b : Fin (grouped F).length} (hab : a < b)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val]) :
    Disjoint (support (variableBridge F rank)) (support (fanRail F a b)) := by
  let station := bucketRank (target F (grouped F)[a.val])
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨_, hlow, hhigh⟩ := variableBridge_support F rank hp
  obtain ⟨_, hlo, hhi⟩ := fanRail_support F a b hab hq
  by_cases h : station ≤ rank
  · have win := (fanHeight_between_station_ends F b false).2
    rw [← same] at win
    have gap := win.trans_le (station_exit_mono F h)
    cast_linarith only [gap, hlow, hhi]
  · have win := (fanHeight_between_station_ends F a true).1
    have gap := (station_entry_mono F (Nat.lt_of_not_ge h)).trans_lt win
    cast_linarith only [gap, hhigh, hlo]

private def laneRank (F : Formula n) (lane : Fin (grouped F).length) : ℕ :=
  bucketRank (target F (grouped F)[lane.val])

private def endConnectorHeights (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) : ℤ × ℤ :=
  if exit then (fanHeight F lane true, (variableRailPoint F (laneRank F lane) true).2)
  else ((variableRailPoint F (laneRank F lane) false).2, fanHeight F lane false)

private theorem endConnectorHeights_order (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) :
    (endConnectorHeights F lane exit).1 < (endConnectorHeights F lane exit).2 := by
  cases exit
  · exact (fanHeight_between_station_ends F lane false).1
  · exact (fanHeight_between_station_ends F lane true).2

/-- Connect the first occurrence tile to its station entry, or the last tile to its station exit. -/
def stationFanConnector (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) : Route :=
  let y := endConnectorHeights F lane exit
  [(fanRight F + 45, y.1), (fanRight F + 45, y.2)]

/-- The listed points match the ports of the station and the extreme occurrence tile. -/
theorem stationFanConnector_points (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    let rank := bucketRank (target F (grouped F)[lane.val])
    stationFanConnector F lane exit =
      if exit then [fanRailPoint F lane true, variableRailPoint F rank true]
      else [variableRailPoint F rank false, fanRailPoint F lane false] := by
  cases exit <;> rfl

/-- The endpoints at either end of the station's occurrence chain determine a vertical segment. -/
theorem stationFanConnector_valid (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    IsOrthogonal (stationFanConnector F lane exit) ∧
      IsSimple (stationFanConnector F lane exit) := by
  exact pair_valid ⟨Or.inl rfl, fun h =>
    (endConnectorHeights_order F lane exit).ne (congrArg Prod.snd h)⟩

private theorem stationFanConnector_support (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) {p : ℝ × ℝ} (hp : p ∈ support (stationFanConnector F lane exit)) :
    p.1 = (fanRight F : ℝ) + 45 ∧
      ((endConnectorHeights F lane exit).1 : ℝ) ≤ p.2 ∧
      p.2 ≤ (endConnectorHeights F lane exit).2 := by
  have ht : ((endConnectorHeights F lane exit).1 : ℝ) ≤
      (endConnectorHeights F lane exit).2 := by
    exact_mod_cast (endConnectorHeights_order F lane exit).le
  rw [stationFanConnector, support_pair, Orthogonal.segment] at hp
  simpa [realPoint, mem_vertical, ht] using hp

/-- The station-entry segment is disjoint from the station-exit segment at the
same or a higher fan lane. -/
theorem stationFanConnector_disjoint (F : Formula n) {a b : Fin (grouped F).length}
    (hab : a ≤ b) :
    Disjoint (support (stationFanConnector F a false))
      (support (stationFanConnector F b true)) := by
  have h := fanHeight_lower_lt_upper hab
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hi := (stationFanConnector_support F a false hp).2.2
  have hj := (stationFanConnector_support F b true hq).2.1
  change p.2 ≤ (fanHeight F a false : ℝ) at hi
  change (fanHeight F b true : ℝ) ≤ p.2 at hj
  cast_linarith only [h, hi, hj]

/-- The segment from the station to its lowest tile lies below any fan rail
starting at or above that tile. -/
theorem stationFanConnector_entry_disjoint_fanRail (F : Formula n)
    {lane a b : Fin (grouped F).length} (order : lane ≤ a) (hab : a < b) :
    Disjoint (support (stationFanConnector F lane false)) (support (fanRail F a b)) := by
  have h := fanHeight_lower_lt_upper order
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hi := (stationFanConnector_support F lane false hp).2.2
  have hj := (fanRail_support F a b hab hq).2.1
  change p.2 ≤ (fanHeight F lane false : ℝ) at hi
  cast_linarith only [h, hi, hj]

/-- A fan rail ending at or below the highest tile lies below the segment
from that tile to the station exit. -/
theorem fanRail_disjoint_stationFanConnector_exit (F : Formula n)
    {lane a b : Fin (grouped F).length} (order : b ≤ lane) (hab : a < b) :
    Disjoint (support (fanRail F a b)) (support (stationFanConnector F lane true)) := by
  have h := fanHeight_lower_lt_upper order
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hi := (fanRail_support F a b hab hp).2.2
  have hj := (stationFanConnector_support F lane true hq).2.1
  change (fanHeight F lane true : ℝ) ≤ p.2 at hj
  cast_linarith only [h, hi, hj]

/-- The connector at either end of a station's occurrence chain meets its tiles only at
the selected terminal of the first or last tile. -/
theorem stationFanConnector_tile_contact (F : Formula n)
    (lane i : Fin (grouped F).length) (exit : Bool)
    (endLane : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j)
    {r : Route} (hr : r ∈ (placedFanTile F i).routes) {p : ℝ × ℝ}
    (hp : p ∈ support (stationFanConnector F lane exit)) (hq : p ∈ support r) :
    i = lane ∧ p = realPoint
      (if exit then (stationFanConnector F lane exit).headD (0, 0)
        else (stationFanConnector F lane exit).getLastD (0, 0)) := by
  obtain ⟨hx, hlo, hhi⟩ := stationFanConnector_support F lane exit hp
  obtain ⟨v, heq⟩ := placedFanTile_rail_contact F i hr hq (by simpa [variableRailPoint] using hx)
  have hy : p.2 = (fanHeight F i v : ℝ) := congrArg Prod.snd heq
  have hwindow := fanHeight_between_station_ends F i v
  change (variableRailPoint F (laneRank F i) false).2 < (fanHeight F i v : ℤ) ∧
    (fanHeight F i v : ℤ) < (variableRailPoint F (laneRank F i) true).2 at hwindow
  have hb : laneRank F i = laneRank F lane := by
    rcases lt_trichotomy (laneRank F i) (laneRank F lane) with h | h | h
    · have bound := hwindow.2.trans (variableRailPoint_lt F h true false)
      have strictly : (fanHeight F i v : ℝ) <
          (variableRailPoint F (laneRank F lane) false).2 := by exact_mod_cast bound
      have low : ((variableRailPoint F (laneRank F lane) false).2 : ℝ) ≤
          (endConnectorHeights F lane exit).1 := by
        cases exit
        · exact le_rfl
        · exact_mod_cast (fanHeight_between_station_ends F lane true).1.le
      exact (not_lt_of_ge (low.trans (hy ▸ hlo))) strictly |>.elim
    · exact h
    · have bound := (variableRailPoint_lt F h true false).trans hwindow.1
      have strictly : ((variableRailPoint F (laneRank F lane) true).2 : ℝ) <
          (fanHeight F i v : ℝ) := by exact_mod_cast bound
      have high : ((endConnectorHeights F lane exit).2 : ℝ) ≤
          (variableRailPoint F (laneRank F lane) true).2 := by
        cases exit
        · exact_mod_cast (fanHeight_between_station_ends F lane false).2.le
        · exact le_rfl
      exact (not_lt_of_ge ((hy ▸ hhi).trans high)) strictly |>.elim
  have hkey : target F (grouped F)[i.val] = target F (grouped F)[lane.val] :=
    bucketRank_injective hb
  have horder := endLane i hkey
  have same : i = lane := by
    cases exit
    · by_contra hne
      have hi : lane < i := lt_of_le_of_ne horder (Ne.symm hne)
      change p.2 ≤ (fanHeight F lane false : ℝ) at hhi
      cast_linarith [(fanHeight_increasing (u := false) (v := v) (Or.inl hi)).2]
    · by_contra hne
      have hi : i < lane := lt_of_le_of_ne horder hne
      change (fanHeight F lane true : ℝ) ≤ p.2 at hlo
      cast_linarith [(fanHeight_increasing (u := v) (v := true) (Or.inl hi)).2]
  subst i
  refine ⟨rfl, ?_⟩
  have hdiff : (fanHeight F lane false : ℝ) < fanHeight F lane true := by
    exact_mod_cast (fanHeight_increasing (Or.inr ⟨rfl, rfl, rfl⟩)).2
  cases exit <;> cases v
  · exact heq
  · change p.2 ≤ (fanHeight F lane false : ℝ) at hhi
    linarith
  · change (fanHeight F lane true : ℝ) ≤ p.2 at hlo
    linarith
  · exact heq

private theorem variableRailPoint_room (F : Formula n) (rank : ℕ) :
    (variableRailPoint F rank false).2 + 2 < (variableRailPoint F rank true).2 := by
  have h := variableBaseHeight_succ F rank
  simp only [variableRailPoint, Bool.false_eq_true, ite_false, ite_true]
  omega

/-- The XOR for a variable and its negation occupies the band immediately east of
their stations. The index `n` places the spare pair. -/
def variableComplement (F : Formula n) (v : Fin (n + 1)) : Graph.OrthogonalDrawing :=
  ExclusiveOr.complementDrawing (fanRight F + 45)
    (variableRailPoint F (2 * v.val) false).2 (variableRailPoint F (2 * v.val) true).2
    (variableRailPoint F (2 * v.val + 1) false).2 (variableRailPoint F (2 * v.val + 1) true).2

/-- The two signed stations define a planar XOR tile. -/
theorem variableComplement_planar (F : Formula n) (v : Fin (n + 1)) :
    Graph.IsPlanarOrthogonalDrawing ExclusiveOr.slabGraph (variableComplement F v) :=
  ExclusiveOr.complementDrawing_planar (variableRailPoint_room F _)
    (variableRailPoint_order F _).2 (variableRailPoint_order F _).1

/-- A variable bridge and an extreme fan connector can meet only at the fan's
station terminal, which is also a bridge endpoint. -/
theorem variableBridge_stationFanConnector_contact (F : Formula n) (rank : ℕ)
    (lane : Fin (grouped F).length) (exit : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (variableBridge F rank))
    (hq : p ∈ support (stationFanConnector F lane exit)) :
    let station := bucketRank (target F (grouped F)[lane.val])
    p = realPoint (variableRailPoint F station exit) ∧
      (if exit then station = rank else station = rank + 1) := by
  let station := bucketRank (target F (grouped F)[lane.val])
  obtain ⟨_, lower, upper⟩ := stationFanConnector_support F lane exit hq
  have height := fanHeight_between_station_ends F lane exit
  cases exit
  · change ((variableRailPoint F station false).2 : ℝ) ≤ p.2 at lower
    change p.2 ≤ (fanHeight F lane false : ℝ) at upper
    have strict : p.2 < ((variableRailPoint F station true).2 : ℝ) := by
      cast_linarith only [height.2, upper]
    rcases variableBridge_stationBand_contact F rank station hp lower strict.le
      with ⟨_, point⟩ | ⟨index, point⟩
    · exact (strict.ne (congrArg Prod.snd point)).elim
    · exact ⟨point, index⟩
  · change (fanHeight F lane true : ℝ) ≤ p.2 at lower
    change p.2 ≤ ((variableRailPoint F station true).2 : ℝ) at upper
    have strict : ((variableRailPoint F station false).2 : ℝ) < p.2 := by
      cast_linarith only [height.1, lower]
    rcases variableBridge_stationBand_contact F rank station hp strict.le upper
      with ⟨index, point⟩ | ⟨_, point⟩
    · exact ⟨point, index⟩
    · exact (strict.ne' (congrArg Prod.snd point)).elim

/-- The complement tile only uses space between the entry and exit of its station pair. -/
theorem variableComplement_bounds (F : Formula n) (v : Fin (n + 1))
    {r : Route} (hr : r ∈ (variableComplement F v).routes) :
    support r ⊆
      Set.Icc ((variableRailPoint F (2 * v.val) false).1 : ℝ)
        (((variableRailPoint F (2 * v.val) false).1 : ℝ) + 8) ×ˢ
      Set.Icc ((variableRailPoint F (2 * v.val) false).2 : ℝ)
        ((variableRailPoint F (2 * v.val + 1) true).2 : ℝ) :=
  ExclusiveOr.complementDrawing_route_bounds (variableRailPoint_room F (2 * v.val))
    (variableRailPoint_order F (2 * v.val)).2 (variableRailPoint_order F (2 * v.val + 1)).1 hr

/-- The complement tile's vertices stay in its allocated two-station band. -/
theorem variableComplement_position_bounds (F : Formula n) (v : Fin (n + 1))
    {p : Point} (hp : p ∈ (variableComplement F v).positions) :
    realPoint p ∈
      Set.Icc ((variableRailPoint F (2 * v.val) false).1 : ℝ)
        (((variableRailPoint F (2 * v.val) false).1 : ℝ) + 8) ×ˢ
      Set.Icc ((variableRailPoint F (2 * v.val) false).2 : ℝ)
        ((variableRailPoint F (2 * v.val + 1) true).2 : ℝ) :=
  ExclusiveOr.complementDrawing_position_bounds (variableRailPoint_room F (2 * v.val))
    (variableRailPoint_order F (2 * v.val)).2 (variableRailPoint_order F (2 * v.val + 1)).1 hp

/-- Complement tiles extend eight columns beyond the rail and stay within the station height. -/
theorem variableComplement_fits (F : Formula n) (v : Fin (n + 1)) :
    Graph.drawingFits (variableComplement F v) (288 * F.length + 100)
      (60 * F.length + 40 * n + 36) := by
  have hx := variableRailPoint_column F (2 * v.val) false
  have hlo := (variableRailPoint_height F (2 * v.val) false (by omega)).1
  have hhi := (variableRailPoint_height F (2 * v.val + 1) true (by omega)).2
  have inBox {p : Point} (hp : realPoint p ∈
      Set.Icc ((variableRailPoint F (2 * v.val) false).1 : ℝ)
        (((variableRailPoint F (2 * v.val) false).1 : ℝ) + 8) ×ˢ
      Set.Icc ((variableRailPoint F (2 * v.val) false).2 : ℝ)
        ((variableRailPoint F (2 * v.val + 1) true).2 : ℝ)) :
      0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 100 : ℕ) ∧
        0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
    have h : (variableRailPoint F (2 * v.val) false).1 ≤ p.1 ∧
        p.1 ≤ (variableRailPoint F (2 * v.val) false).1 + 8 ∧
        (variableRailPoint F (2 * v.val) false).2 ≤ p.2 ∧
        p.2 ≤ (variableRailPoint F (2 * v.val + 1) true).2 := by
      have ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ := hp
      simp only [realPoint] at ha hb hc hd
      exact ⟨by exact_mod_cast ha, by exact_mod_cast hb,
        by exact_mod_cast hc, by exact_mod_cast hd⟩
    omega
  exact ⟨fun _ hp => inBox (variableComplement_position_bounds F v hp),
    fun _ hr p hp => inBox (variableComplement_bounds F v hr (Or.inl ⟨p, hp, rfl⟩))⟩

/-- The tile terminals follow the entry and exit of the first station, then
the entry and exit of the next station in the pair. -/
theorem variableComplement_terminals (F : Formula n) (v : Fin (n + 1)) :
    (variableComplement F v).positions.take 4 =
      [variableRailPoint F (2 * v.val) false, variableRailPoint F (2 * v.val) true,
       variableRailPoint F (2 * v.val + 1) false, variableRailPoint F (2 * v.val + 1) true] := by
  rw [variableComplement, ExclusiveOr.complementDrawing_terminals]
  simp only [variableRailPoint]

/-- A new complement vertex lies strictly east of the variable rail. -/
theorem variableComplement_newPositions_east (F : Formula n) (v : Fin (n + 1)) {p : Point}
    (hp : p ∈ (variableComplement F v).positions.drop 4) :
    (288 * F.length + 92 : ℕ) < p.1 := by
  have h := variableRailPoint_column F 0 false
  change fanRight F + 45 = _ at h
  rw [← h]
  exact ExclusiveOr.complementDrawing_newPositions_east _ _ _ _ _ hp

private theorem complementStationBands_separated (F : Formula n) {u v : Fin (n + 1)}
    (h : u < v) :
    ((variableRailPoint F (2 * u.val + 1) true).2 : ℝ) <
      ((variableRailPoint F (2 * v.val) false).2 : ℝ) := by
  exact_mod_cast (variableRailPoint_lt F (show 2 * u.val + 1 < 2 * v.val by omega) true false)

/-- The only possible contacts on the variable rail are the four signed-station terminals. -/
theorem variableComplement_rail_contact (F : Formula n) (v : Fin (n + 1))
    {r : Route} (hr : r ∈ (variableComplement F v).routes) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hx : p.1 = ((variableRailPoint F (2 * v.val) false).1 : ℝ)) :
    ∃ (sign exit : Bool), p = realPoint (variableRailPoint F (2 * v.val + sign.toNat) exit) := by
  obtain ⟨q, hq, rfl⟩ := ExclusiveOr.complementDrawing_west_contact
    (variableRailPoint_room F (2 * v.val)) (variableRailPoint_order F (2 * v.val)).2
    (variableRailPoint_order F (2 * v.val + 1)).1 hr hp hx
  change q ∈ (variableComplement F v).positions.take 4 at hq
  rw [variableComplement_terminals] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨false, false, rfl⟩
  · exact ⟨false, true, rfl⟩
  · exact ⟨true, false, rfl⟩
  · exact ⟨true, true, rfl⟩

/-- Complement tiles for distinct variables occupy disjoint bands. -/
theorem variableComplement_disjoint (F : Formula n) {u v : Fin (n + 1)} (huv : u < v)
    {r s : Route} (hr : r ∈ (variableComplement F u).routes)
    (hs : s ∈ (variableComplement F v).routes) : Disjoint (support r) (support s) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact (not_lt_of_ge ((variableComplement_bounds F v hs hq).2.1.trans
    (variableComplement_bounds F u hr hp).2.2)) (complementStationBands_separated F huv)

/-- A bridge between adjacent signed stations can meet a complement tile only at its ends. -/
theorem variableComplement_bridge_contact (F : Formula n) (v : Fin (n + 1)) (rank : ℕ)
    {r : Route} (hr : r ∈ (variableComplement F v).routes) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hbridge : p ∈ support (variableBridge F rank)) :
    p = realPoint (variableRailPoint F rank true) ∨
      p = realPoint (variableRailPoint F (rank + 1) false) := by
  obtain ⟨hx, hlo, hhi⟩ := variableBridge_support F rank hbridge
  have hrail : ((variableRailPoint F (2 * v.val) false).1 : ℝ) = (fanRight F : ℝ) + 45 := by
    norm_num [variableRailPoint]
  obtain ⟨sign, exit, rfl⟩ := variableComplement_rail_contact F v hr hp (hx.trans hrail.symm)
  let k := 2 * v.val + sign.toNat
  change ((variableRailPoint F rank true).2 : ℝ) ≤
    ((variableRailPoint F k exit).2 : ℝ) at hlo
  change ((variableRailPoint F k exit).2 : ℝ) ≤
    ((variableRailPoint F (rank + 1) false).2 : ℝ) at hhi
  have low : (variableRailPoint F rank true).2 ≤ (variableRailPoint F k exit).2 := by
    exact_mod_cast hlo
  have high : (variableRailPoint F k exit).2 ≤ (variableRailPoint F (rank + 1) false).2 := by
    exact_mod_cast hhi
  have hmin : rank ≤ k := le_of_not_gt fun h =>
    (variableRailPoint_lt F h exit true).not_ge low
  have hmax : k ≤ rank + 1 := le_of_not_gt fun h =>
    (variableRailPoint_lt F h false exit).not_ge high
  have hk : k = rank ∨ k = rank + 1 := by omega
  change realPoint (variableRailPoint F k exit) = _ ∨
    realPoint (variableRailPoint F k exit) = _
  rcases hk with hk | hk
  · rw [hk] at low ⊢
    cases exit
    · exact ((variableRailPoint_order F rank).1.not_ge low).elim
    · exact Or.inl rfl
  · rw [hk] at high ⊢
    cases exit
    · exact Or.inr rfl
    · exact ((variableRailPoint_order F (rank + 1)).1.not_ge high).elim

/-- The unused occurrence slot of a station with no occurrences stays on the rail. -/
@[expose] def emptyStationRoute (F : Formula n) (rank : ℕ) : Route :=
  [variableRailPoint F rank false, variableRailPoint F rank true]

/-- The unused occurrence slot is a nondegenerate vertical route. -/
theorem emptyStationRoute_valid (F : Formula n) (rank : ℕ) :
    IsOrthogonal (emptyStationRoute F rank) ∧ IsSimple (emptyStationRoute F rank) :=
  pair_valid ⟨Or.inl rfl, fun h => (variableRailPoint_order F rank).1.ne (congrArg Prod.snd h)⟩

/-- An empty station's rail route stays inside the variable-station box. -/
theorem emptyStationRoute_point_bounds (F : Formula n) (rank : Fin (2 * n + 2))
    {p : Point} (hp : p ∈ emptyStationRoute F rank.val) :
    0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
  have h := rank.isLt
  simp only [emptyStationRoute, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact variableRailPoint_bounds F rank.val false (by omega)
  · exact variableRailPoint_bounds F rank.val true (by omega)

/-- The unused station slot stays on the rail between its two station terminals. -/
theorem emptyStationRoute_support (F : Formula n) (rank : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ support (emptyStationRoute F rank)) :
    p.1 = ((variableRailPoint F rank false).1 : ℝ) ∧
      ((variableRailPoint F rank false).2 : ℝ) ≤ p.2 ∧
      p.2 ≤ ((variableRailPoint F rank true).2 : ℝ) := by
  have hle : ((variableRailPoint F rank false).2 : ℝ) ≤
      (variableRailPoint F rank true).2 := by exact_mod_cast (variableRailPoint_order F rank).1.le
  rw [emptyStationRoute, support_pair, Orthogonal.segment] at hp
  change p ∈ _root_.segment ℝ
    (((variableRailPoint F rank false).1 : ℝ), ((variableRailPoint F rank false).2 : ℝ))
    (((variableRailPoint F rank false).1 : ℝ), ((variableRailPoint F rank true).2 : ℝ)) at hp
  simpa only [mem_vertical, Set.uIcc_of_le hle, Set.mem_Icc] using hp

/-- Contacts between a variable bridge and an unused station slot are endpoints
of both segments. -/
theorem variableBridge_emptyStation_contact (F : Formula n) (rank station : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ support (variableBridge F rank))
    (hq : p ∈ support (emptyStationRoute F station)) :
    (p = realPoint (variableRailPoint F station true) ∧ station = rank) ∨
      (p = realPoint (variableRailPoint F station false) ∧ station = rank + 1) := by
  obtain ⟨_, lower, upper⟩ := emptyStationRoute_support F station hq
  exact (variableBridge_stationBand_contact F rank station hp lower upper).imp
    And.comm.mp And.comm.mp

private theorem stationTerminal_mem_band (F : Formula n) {rank other : ℕ} (exit : Bool)
    (lo : ((variableRailPoint F rank false).2 : ℝ) ≤ (variableRailPoint F other exit).2)
    (hi : ((variableRailPoint F other exit).2 : ℝ) ≤ (variableRailPoint F rank true).2) :
    other = rank := by
  rcases lt_trichotomy other rank with lt | eq | gt
  · have sep := variableRailPoint_lt F lt exit false
    cast_linarith only [sep, lo]
  · exact eq
  · have sep := variableRailPoint_lt F gt true exit
    cast_linarith only [sep, hi]

/-- An empty station's occurrence slot meets a complement tile only at that station's ports. -/
theorem emptyStationRoute_complement_contact (F : Formula n) (rank : ℕ) (v : Fin (n + 1))
    {r : Route} (hr : r ∈ (variableComplement F v).routes) {p : ℝ × ℝ}
    (hp : p ∈ support (emptyStationRoute F rank)) (hq : p ∈ support r) :
    p = realPoint (variableRailPoint F rank false) ∨
      p = realPoint (variableRailPoint F rank true) := by
  obtain ⟨hx, hlo, hhi⟩ := emptyStationRoute_support F rank hp
  obtain ⟨sign, exit, rfl⟩ := variableComplement_rail_contact F v hr hq hx
  let k := 2 * v.val + sign.toNat
  change ((variableRailPoint F rank false).2 : ℝ) ≤
    ((variableRailPoint F k exit).2 : ℝ) at hlo
  change ((variableRailPoint F k exit).2 : ℝ) ≤
    ((variableRailPoint F rank true).2 : ℝ) at hhi
  have hk := stationTerminal_mem_band F exit hlo hhi
  change realPoint (variableRailPoint F k exit) = _ ∨ realPoint (variableRailPoint F k exit) = _
  rw [hk]
  cases exit <;> simp

/-- If a station has no occurrences, its occurrence slot misses every fan tile. -/
theorem emptyStationRoute_disjoint_fanTile (F : Formula n) (rank : ℕ)
    (lane : Fin (grouped F).length) (h : bucketRank (target F (grouped F)[lane.val]) ≠ rank)
    {r : Route} (hr : r ∈ (placedFanTile F lane).routes) :
    Disjoint (support (emptyStationRoute F rank)) (support r) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨hx, hlo, hhi⟩ := emptyStationRoute_support F rank hp
  obtain ⟨upper, heq⟩ := placedFanTile_rail_contact F lane hr hq hx
  have hy : p.2 = (fanHeight F lane upper : ℝ) := congrArg Prod.snd heq
  let k := bucketRank (target F (grouped F)[lane.val])
  obtain ⟨hmin, hmax⟩ := fanHeight_between_station_ends F lane upper
  rcases lt_or_gt_of_ne h with hk | hk
  · have hs := (variableRailPoint_lt F (a := k) (b := rank) hk true false)
    exact (hmax.trans hs).not_ge (by rw [hy] at hlo; exact_mod_cast hlo)
  · have hs := (variableRailPoint_lt F (a := rank) (b := k) hk true false)
    exact (hs.trans hmin).not_ge (by rw [hy] at hhi; exact_mod_cast hhi)

private theorem fanHeight_ne_variableRailPoint (F : Formula n)
    (lane : Fin (grouped F).length) (upper : Bool) (rank : ℕ) (exit : Bool) :
    (fanHeight F lane upper : ℤ) ≠ (variableRailPoint F rank exit).2 := by
  obtain ⟨hentry, hexit⟩ := fanHeight_between_station_ends F lane upper
  change (variableRailPoint F (laneRank F lane) false).2 < (fanHeight F lane upper : ℤ) at hentry
  change (fanHeight F lane upper : ℤ) < (variableRailPoint F (laneRank F lane) true).2 at hexit
  cases exit
  · by_cases h : rank ≤ laneRank F lane
    · exact ((station_entry_mono F h).trans_lt hentry).ne.symm
    · exact (hexit.trans (variableRailPoint_lt F (Nat.lt_of_not_ge h) true false)).ne
  · by_cases h : laneRank F lane ≤ rank
    · exact (hexit.trans_le (station_exit_mono F h)).ne
    · exact ((variableRailPoint_lt F (Nat.lt_of_not_ge h) true false).trans hentry).ne.symm

/-- All fan tiles lie west of the variable rail and touch it strictly between station ports. -/
theorem variableComplement_disjoint_fanTile (F : Formula n) (v : Fin (n + 1))
    (lane : Fin (grouped F).length) {r s : Route}
    (hr : r ∈ (variableComplement F v).routes) (hs : s ∈ (placedFanTile F lane).routes) :
    Disjoint (support r) (support s) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  have hxRail : ((variableRailPoint F (2 * v.val) false).1 : ℝ) = (fanRight F : ℝ) + 45 := by
    norm_num [variableRailPoint]
  have hx : p.1 = (fanRight F : ℝ) + 45 :=
    le_antisymm (placedFanTile_band F lane hs hq).1.2
      (hxRail ▸ (variableComplement_bounds F v hr hp).1.1)
  obtain ⟨sign, exit, heq⟩ := variableComplement_rail_contact F v hr hp (hx.trans hxRail.symm)
  obtain ⟨upper, hfan⟩ := placedFanTile_rail_contact F lane hs hq
    (by simpa [variableRailPoint] using hx)
  have hy := congrArg Prod.snd (hfan.symm.trans heq)
  change ((fanHeight F lane upper : ℤ) : ℝ) =
    ((variableRailPoint F (2 * v.val + sign.toNat) exit).2 : ℝ) at hy
  exact fanHeight_ne_variableRailPoint F lane upper _ exit (by exact_mod_cast hy)

/-- From the lowest port of the last relay gap, the host cycle goes below
the fan routes to reach the first variable station. -/
def relayToStations (F : Formula n) : Route :=
  let left := (relayPoint (lastCol F).val 0 false).1
  let right := (variableRailPoint F 0 false).1
  [(left, 8), (left, -1), (right, -1), (right, 8)]

private theorem fanLeft_lt_variableRail (F : Formula n) :
    fanLeft F < (variableRailPoint F 0 false).1 := by
  unfold variableRailPoint fanRight
  omega

/-- The lower transfer is a simple orthogonal route. -/
theorem relayToStations_valid (F : Formula n) :
    IsOrthogonal (relayToStations F) ∧ IsSimple (relayToStations F) :=
  threeSides_valid (fanLeft_lt_variableRail F) (by decide)

/-- The lower transfer links the last relay's lower port to the first variable entry. -/
theorem relayToStations_endpoints (F : Formula n) :
    (relayToStations F).head? = some (relayPoint (lastCol F).val 0 false) ∧
      (relayToStations F).getLast? = some (variableRailPoint F 0 false) := by
  simp [relayToStations, relayPoint, laneHeight, variableRailPoint, variableBaseHeight_zero]

/-- The lower transfer's grid points lie between its two gaps and at heights from -1 to 8. -/
theorem relayToStations_point_bounds (F : Formula n) {p : Point} (hp : p ∈ relayToStations F) :
    (relayPoint (lastCol F).val 0 false).1 ≤ p.1 ∧ p.1 ≤ (variableRailPoint F 0 false).1 ∧
      -1 ≤ p.2 ∧ p.2 ≤ 8 := by
  have h : (relayPoint (lastCol F).val 0 false).1 ≤ (variableRailPoint F 0 false).1 :=
    (fanLeft_lt_variableRail F).le
  simp only [relayToStations, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega, by omega, by omega⟩

private theorem relayToStations_support (F : Formula n) {p : ℝ × ℝ}
    (hp : p ∈ support (relayToStations F)) :
    ((fanLeft F : ℝ) ≤ p.1 ∧ p.1 ≤ ((variableRailPoint F 0 false).1 : ℝ)) ∧
      (-1 ≤ p.2 ∧ p.2 ≤ 8) ∧
      (p.1 = (fanLeft F : ℝ) ∨ p.1 = ((variableRailPoint F 0 false).1 : ℝ) ∨ p.2 = -1) := by
  obtain ⟨h1, h2, h3, h4⟩ := support_bounds_of_points (fun _ => relayToStations_point_bounds F) hp
  refine ⟨⟨h1, h2⟩, ⟨?_, ?_⟩, ?_⟩
  · exact_mod_cast h3
  · exact_mod_cast h4
  obtain ⟨e, he, hs⟩ := mem_support_iff_segmentPieces.mp hp
  simp only [relayToStations, segmentPieces, List.consecutivePairs, List.tail_cons,
    List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact Or.inl (by simpa [Set.uIcc_self, fanLeft] using (mem_segment_bounds hs).1)
  · exact Or.inr (Or.inr (by simpa [Set.uIcc_self] using (mem_segment_bounds hs).2))
  · exact Or.inr (Or.inl (by simpa [Set.uIcc_self] using (mem_segment_bounds hs).1))

private theorem fanLeft_eq (F : Formula n) :
    (fanLeft F : ℝ) = 47 * ((lastCol F).val : ℝ) + 46 := by
  simp [fanLeft, relayPoint]

/-- For a nonempty formula, the lower transfer lies strictly to the right of the
clause caps and the turn into the first relay column. -/
theorem relayToStations_disjoint_of_west (F : Formula n) (hF : 0 < F.length)
    {r : Route} (west : ∀ p ∈ support r, p.1 ≤ 46) :
    Disjoint (support (relayToStations F)) (support r) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hx := (relayToStations_support F hp).1.1
  rw [fanLeft_eq, lastCol_val] at hx
  cast_linarith only [hx, west p hq, hF]

/-- The lower transfer uses the corridor to the right of all relay tiles. -/
theorem relayToStations_disjoint_tile (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) {r : Route} (hr : r ∈ (placedTile F j i).routes) :
    Disjoint (support (relayToStations F)) (support r) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hx := (relayToStations_support F hp).1.1
  have ht := (placedTile_support_bounds F j i hr hq).1.2
  have hj : (j.val : ℝ) ≤ (lastCol F).val := by
    exact_mod_cast column_le_lastCol F j
  rw [fanLeft_eq] at hx
  linarith

/-- The lower transfer meets relay arms only at the final gap's lowest port. -/
theorem relayToStations_relayArm_contact (F : Formula n) (j lane : ℕ) (upper east : Bool)
    (hj : j ≤ (lastCol F).val) {p : ℝ × ℝ} (hp : p ∈ support (relayToStations F))
    (hq : p ∈ support (relayArm j lane upper east)) :
    j = (lastCol F).val ∧ lane = 0 ∧ upper = false ∧
      p = realPoint (relayPoint (lastCol F).val 0 false) := by
  have ⟨⟨hx, _⟩, ⟨_, hy⟩, hshape⟩ := relayToStations_support F hp
  obtain ⟨_, hright, hheight⟩ := relayArm_bounds hq
  have hright' : p.1 ≤ 47 * (j : ℝ) + 47 := by
    cases east <;> simp at hright <;> linarith
  rcases lt_or_eq_of_le hj with hj | rfl
  · rw [fanLeft_eq] at hx
    cast_linarith [Nat.succ_le_of_lt hj]
  · have hlabel : lane = 0 ∧ upper = false := by
      have h : laneHeight lane upper ≤ 8 := by
        rw [hheight] at hy
        exact_mod_cast hy
      cases upper <;> simp [laneHeight] at h ⊢
      omega
    obtain ⟨rfl, rfl⟩ := hlabel
    have hrow : p.2 = 8 := hheight
    have hcol : p.1 = (fanLeft F : ℝ) := by
      rcases hshape with h | h | h
      · exact h
      · have hgap : (fanLeft F : ℝ) + 46 ≤ (variableRailPoint F 0 false).1 := by
          simp only [variableRailPoint, fanRight, Int.cast_add, Int.cast_mul, Int.cast_natCast,
            Int.cast_one, Int.cast_ofNat]
          linarith [Nat.cast_nonneg (α := ℝ) (grouped F).length]
        rw [fanLeft_eq] at hgap
        linarith
      · linarith
    exact ⟨rfl, rfl, rfl, Prod.ext hcol hrow⟩

/-- A neighboring-lane bridge lies above the lower transfer. -/
theorem relayToStations_disjoint_relayBridge (F : Formula n) (j lane : ℕ) :
    Disjoint (support (relayToStations F)) (support (relayBridge j lane)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hy := (relayToStations_support F hp).2.1.2
  have hb := (relayBridge_bounds hq).2.1
  simp only [laneHeight, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hb
  linarith [Nat.cast_nonneg (α := ℝ) lane]

/-- A turn ending before the final column lies to the left of the lower transfer.
The final relay turn is an upper turn and lies above it. -/
theorem relayToStations_disjoint_relayTurn (F : Formula n) (j : ℕ) (down : Bool)
    (hj : j + 1 < (lastCol F).val ∨ j + 1 = (lastCol F).val ∧ down = false) :
    Disjoint (support (relayToStations F)) (support (relayTurn j (3 * F.length) down)) := by
  have hle : j + 1 ≤ (lastCol F).val := hj.elim le_of_lt (fun h => h.1.le)
  have hlen : 0 < 3 * F.length := by rw [lastCol_val] at hle; omega
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have ⟨⟨hx, _⟩, ⟨_, hy⟩, _⟩ := relayToStations_support F hp
  rw [fanLeft_eq] at hx
  obtain ⟨⟨_, hb⟩, hr⟩ := relayTurn_bounds hlen hq
  rcases hj with hj | ⟨_, rfl⟩
  · cast_linarith [Nat.succ_le_of_lt hj]
  · push_cast at hr
    cast_linarith [show 1 ≤ F.length by omega, hr.1]

/-- The lower transfer can meet a fan route only at the lowest relay vertex. -/
theorem relayToStations_fan_contact (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) {p : ℝ × ℝ} (hp : p ∈ support (relayToStations F))
    (hq : p ∈ support (fanRoute F lane upper)) :
    lane.val = 0 ∧ upper = false ∧ p = realPoint (relayPoint (lastCol F).val 0 false) := by
  have ⟨_, ⟨_, htop⟩, hshape⟩ := relayToStations_support F hp
  have hfloor : (8 : ℝ) ≤ (laneHeight lane.val upper : ℝ) := by
    exact_mod_cast (show 8 ≤ laneHeight lane.val upper by cases upper <;> simp [laneHeight])
  have hx : p.1 ≤ (fanRight F : ℝ) ∧ (8 : ℝ) ≤ p.2 := by
    have hle : (fanBend F lane upper : ℝ) ≤ fanRight F := by
      exact_mod_cast (fanBend_between F lane upper).2.le
    have hheight : (laneHeight lane.val upper : ℝ) ≤ fanHeight F lane upper := by
      exact_mod_cast (laneHeight_lt_fanHeight F lane upper).le
    rcases fanRoute_support hq with ⟨hy, _, hright⟩ | ⟨hmid, hlow, _⟩ | ⟨hy, _, hright⟩
    · exact ⟨hright.trans hle, hy ▸ hfloor⟩
    · exact ⟨hmid ▸ hle, hfloor.trans hlow⟩
    · exact ⟨hright, hy ▸ hfloor.trans hheight⟩
  have hleft : p.1 = (fanLeft F : ℝ) := by
    rcases hshape with h | h | h
    · exact h
    · simp only [variableRailPoint, Int.cast_add, Int.cast_ofNat] at h
      linarith [hx.1]
    · linarith [hx.2]
  have hterminal := (fanRoute_relay_contact F lane upper hq).2 hleft
  have hheight : laneHeight lane.val upper ≤ 8 := by
    rw [hterminal] at htop
    change ((laneHeight lane.val upper : ℕ) : ℝ) ≤ 8 at htop
    exact_mod_cast htop
  have hlabel : lane.val = 0 ∧ upper = false := by
    cases upper <;> simp [laneHeight] at hheight ⊢
    omega
  exact ⟨hlabel.1, hlabel.2, by simpa only [hlabel.1, hlabel.2] using hterminal⟩

/-- The lower transfer lies entirely below the fan tiles. -/
theorem relayToStations_disjoint_fanTile (F : Formula n) (lane : Fin (grouped F).length)
    {r : Route} (hr : r ∈ (placedFanTile F lane).routes) :
    Disjoint (support (relayToStations F)) (support r) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have htop := (relayToStations_support F hp).2.1.2
  have hlow := (placedFanTile_between_variables F lane hr hq).1
  have hb : (0 : ℝ) ≤ variableBaseHeight F (bucketRank (target F (grouped F)[lane.val])) :=
    Nat.cast_nonneg _
  linarith

private theorem firstStation_of_low (F : Formula n) (rank : ℕ) {y : ℝ}
    (hlow : ((variableRailPoint F rank false).2 : ℝ) ≤ y) (hy : y ≤ 8) :
    rank = 0 ∧ y = ((variableRailPoint F 0 false).2 : ℝ) := by
  have hb : (variableRailPoint F 0 false).2 = 8 := by
    simp [variableRailPoint, variableBaseHeight_zero]
  have h8 : ((variableRailPoint F 0 false).2 : ℝ) = 8 := by exact_mod_cast hb
  have hrank : rank = 0 := by
    by_contra hv
    have hlt := variableRailPoint_lt F (a := 0) (b := rank) (by omega) false false
    have hlt' : ((variableRailPoint F 0 false).2 : ℝ) <
        (variableRailPoint F rank false).2 := by exact_mod_cast hlt
    linarith
  rw [hrank] at hlow
  exact ⟨hrank, by linarith⟩

/-- The lower transfer reaches complement tiles only at the first station's entry. -/
theorem relayToStations_complement_contact (F : Formula n) (v : Fin (n + 1))
    {r : Route} (hr : r ∈ (variableComplement F v).routes) {p : ℝ × ℝ}
    (hp : p ∈ support (relayToStations F)) (hq : p ∈ support r) :
    v.val = 0 ∧ p = realPoint (variableRailPoint F 0 false) := by
  have ⟨⟨_, hx⟩, ⟨_, hy⟩, _⟩ := relayToStations_support F hp
  obtain ⟨⟨hleft, _⟩, hlow, _⟩ := variableComplement_bounds F v hr hq
  obtain ⟨rank, hheight⟩ := firstStation_of_low F (2 * v.val) hlow hy
  have hv : v.val = 0 := by omega
  rw [rank] at hleft
  exact ⟨hv, Prod.ext (le_antisymm hx hleft) hheight⟩

/-- A bare station rail meets the transfer only at the first station's entry. -/
theorem relayToStations_emptyStation_contact (F : Formula n) (rank : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ support (relayToStations F))
    (hq : p ∈ support (emptyStationRoute F rank)) :
    rank = 0 ∧ p = realPoint (variableRailPoint F 0 false) := by
  obtain ⟨hx, hlo, _⟩ := emptyStationRoute_support F rank hq
  obtain ⟨rfl, hy⟩ := firstStation_of_low F rank hlo (relayToStations_support F hp).2.1.2
  exact ⟨rfl, Prod.ext hx hy⟩

private theorem relayToStations_lt_station_exit (F : Formula n) (rank : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ support (relayToStations F)) :
    p.2 < ((variableRailPoint F rank true).2 : ℝ) := by
  have htop := (relayToStations_support F hp).2.1.2
  have h₀ : (variableRailPoint F 0 false).2 = 8 := by
    simp [variableRailPoint, variableBaseHeight_zero]
  have h₁ := station_entry_mono F (Nat.zero_le rank)
  have h₂ := (variableRailPoint_order F rank).1
  cast_linarith only [htop, h₀, h₁, h₂]

/-- The inter-station bridges start above the lower transfer. -/
theorem relayToStations_disjoint_variableBridge (F : Formula n) (rank : ℕ) :
    Disjoint (support (relayToStations F)) (support (variableBridge F rank)) :=
  Set.disjoint_left.mpr fun _ hp hq =>
    (relayToStations_lt_station_exit F rank hp).not_ge (variableBridge_support F rank hq).2.1

private theorem relayToStations_lt_fanHeight (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) {p : ℝ × ℝ} (hp : p ∈ support (relayToStations F)) :
    p.2 < (fanHeight F lane upper : ℝ) := by
  have lo : (variableRailPoint F (laneRank F lane) false).2 < (fanHeight F lane upper : ℤ) :=
    (fanHeight_between_station_ends F lane upper).1
  have low := (variableRailPoint_height F (laneRank F lane) false
    ((bucketRank_lt (target F (grouped F)[lane.val])).le.trans (Nat.le_succ _))).1
  have hi := (relayToStations_support F hp).2.1.2
  cast_linarith only [lo, low, hi]

/-- The lower transfer is below every link between successive fan tiles. -/
theorem relayToStations_disjoint_fanRail (F : Formula n) {a b : Fin (grouped F).length}
    (hab : a < b) : Disjoint (support (relayToStations F)) (support (fanRail F a b)) :=
  Set.disjoint_left.mpr fun _ hp hq =>
    (relayToStations_lt_fanHeight F a true hp).not_ge (fanRail_support F a b hab hq).2.1

/-- A station's fan connector can meet the transfer only at the first station's entry. -/
theorem relayToStations_stationFan_contact (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) {p : ℝ × ℝ} (hp : p ∈ support (relayToStations F))
    (hq : p ∈ support (stationFanConnector F lane exit)) :
    exit = false ∧ bucketRank (target F (grouped F)[lane.val]) = 0 ∧
      p = realPoint (variableRailPoint F 0 false) := by
  obtain ⟨hx, hlo, _⟩ := stationFanConnector_support F lane exit hq
  cases exit
  · change ((variableRailPoint F (laneRank F lane) false).2 : ℝ) ≤ p.2 at hlo
    obtain ⟨rank, hy⟩ := firstStation_of_low F _ hlo (relayToStations_support F hp).2.1.2
    exact ⟨rfl, rank, Prod.ext (by simpa [realPoint, variableRailPoint] using hx) hy⟩
  · exact ((relayToStations_lt_fanHeight F lane true hp).not_ge hlo).elim

private def outsideTurn (rail top entry : ℤ) : Route :=
  [(rail, top), (rail, top + 1), (-6, top + 1), (-6, -2), (entry, -2), (entry, 8)]

private theorem outsideTurn_valid {rail top entry : ℤ} (hentry : -6 < entry)
    (hrail : entry ≤ rail) (htop : 8 < top) :
    IsOrthogonal (outsideTurn rail top entry) ∧ IsSimple (outsideTurn rail top entry) := by
  have hr : -6 < rail := hentry.trans_le hrail
  have he : entry ≠ -6 := hentry.ne'
  have hx : rail ≠ -6 := hr.ne'
  have hpos : (-2 : ℤ) < top := by omega
  have hpos' : (-2 : ℤ) < top + 1 := by omega
  have hne : top ≠ 8 := htop.ne'
  have hne' : top + 1 ≠ 8 := by omega
  refine ⟨?_, isSimple_of_segmentContactCheck ?_ ?_⟩
  · simp [outsideTurn, IsOrthogonal, List.consecutivePairs, AxisAligned,
      he.symm, hx, hpos'.ne']
  · simp [outsideTurn, hx, he.symm, hpos.ne', hpos'.ne', hne, hne']
  · simp only [outsideTurn, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl | rfl) h
    all_goals try exact (h rfl).elim
    all_goals
      simp [segmentContactCheck, consecutiveContact, hx, he, hpos, hpos', htop,
        hr, hentry, hrail, le_of_lt, ne_of_lt]

private def hostReturnEntry (F : Formula n) : ℤ :=
  if F.isEmpty then (variableRailPoint F 0 false).1 else -1

/-- Close the host cycle by going around the relay array from the last spare station to
the first clause. With no clauses, the return goes to the first variable station. -/
def hostReturn (F : Formula n) : Route :=
  let last := variableRailPoint F (2 * n + 1) true
  outsideTurn last.1 last.2 (hostReturnEntry F)

/-- Closing the host cycle uses a simple orthogonal route, also when there are no clauses. -/
theorem hostReturn_valid (F : Formula n) :
    IsOrthogonal (hostReturn F) ∧ IsSimple (hostReturn F) := by
  have hrail : 0 ≤ (variableRailPoint F (2 * n + 1) true).1 := by
    unfold variableRailPoint fanRight fanLeft relayPoint
    positivity
  apply outsideTurn_valid
  · unfold hostReturnEntry
    split
    · exact (show (-6 : ℤ) < 0 by decide).trans_le hrail
    · decide
  · unfold hostReturnEntry
    split
    · exact le_rfl
    · omega
  · have h := variableBaseHeight_succ F (2 * n + 1)
    simp only [variableRailPoint, ite_true]
    omega

/-- The return starts at the last spare station and ends at the host cycle's first vertex. -/
theorem hostReturn_endpoints (F : Formula n) :
    (hostReturn F).head? = some (variableRailPoint F (2 * n + 1) true) ∧
      (hostReturn F).getLast? = some
        (if F.isEmpty then variableRailPoint F 0 false else (-1, 8)) := by
  have hz := variableBaseHeight_zero F
  simp only [hostReturn, outsideTurn, hostReturnEntry, List.head?_cons, List.getLast?_cons_cons,
    List.getLast?_singleton, Prod.mk.eta, true_and, Option.some.injEq]
  split <;> simp [variableRailPoint, hz]

/-- The outer return uses six extra columns on the left, two extra rows below the layout,
and one row above the final station. -/
theorem hostReturn_point_bounds (F : Formula n) {p : Point} (hp : p ∈ hostReturn F) :
    -6 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
      -2 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 37 : ℕ) := by
  have hx := variableRailPoint_column F (2 * n + 1) true
  have ⟨hlo, hhi⟩ := variableRailPoint_height F (2 * n + 1) true le_rfl
  have he : -6 ≤ hostReturnEntry F ∧ hostReturnEntry F ≤ (288 * F.length + 92 : ℕ) := by
    unfold hostReturnEntry
    split
    · rw [variableRailPoint_column]
      omega
    · omega
  simp only [hostReturn, outsideTurn, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem outsideTurn_shape {rail top entry : ℤ} {p : ℝ × ℝ}
    (hp : p ∈ support (outsideTurn rail top entry)) :
    (p.1 = rail ∧ (top : ℝ) ≤ p.2) ∨ p.2 = (top : ℝ) + 1 ∨ p.1 = -6 ∨
      p.2 = -2 ∨ (p.1 = entry ∧ p.2 ≤ 8) := by
  obtain ⟨e, he, h⟩ := mem_support_iff_segmentPieces.mp hp
  simp only [outsideTurn, segmentPieces, List.consecutivePairs, List.tail_cons,
    List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  all_goals
    obtain ⟨hx, hy⟩ := mem_segment_bounds h
    simp only [Set.uIcc_self, Set.mem_singleton_iff, Int.cast_add, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat] at hx hy
  · exact Or.inl ⟨hx, (Set.uIcc_of_le (by linarith : (top : ℝ) ≤ (top : ℝ) + 1) ▸ hy).1⟩
  · exact Or.inr (Or.inl hy)
  · exact Or.inr (Or.inr (Or.inl hx))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hx, (Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 8) ▸ hy).2⟩)))

/-- In the open interior of the layout rectangle the closing edge can only be on an endpoint
leg. One leg leaves the last spare station upward. The other reaches the first vertex from below. -/
theorem hostReturn_interior (F : Formula n) {p : ℝ × ℝ} (hp : p ∈ support (hostReturn F))
    (hleft : -6 < p.1) (hbottom : -2 < p.2)
    (htop : p.2 < ((variableRailPoint F (2 * n + 1) true).2 : ℝ) + 1) :
    (p.1 = ((variableRailPoint F (2 * n + 1) true).1 : ℝ) ∧
      ((variableRailPoint F (2 * n + 1) true).2 : ℝ) ≤ p.2) ∨
    (p.1 = (if F.isEmpty then ((variableRailPoint F 0 false).1 : ℝ) else -1) ∧ p.2 ≤ 8) := by
  rcases outsideTurn_shape hp with h | h | h | h | h
  · exact Or.inl h
  · exact (htop.ne h).elim
  · exact (hleft.ne' h).elim
  · exact (hbottom.ne' h).elim
  · exact Or.inr ⟨by simpa [hostReturnEntry, apply_ite (fun x : ℤ => (x : ℝ))] using h.1, h.2⟩

/-- Below the final station and inside the outer frame, the return is on its entry leg. -/
theorem hostReturn_contact_below_last (F : Formula n) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (west : -6 < p.1) (low : -2 < p.2)
    (high : p.2 < ((variableRailPoint F (2 * n + 1) true).2 : ℝ)) :
    p.1 = (if F.isEmpty then ((variableRailPoint F 0 false).1 : ℝ) else -1) ∧ p.2 ≤ 8 := by
  rcases hostReturn_interior F hp west low (by linarith) with last | entry
  · exact (high.not_ge last.2).elim
  · exact entry

/-- For a nonempty formula the return avoids the area east of the caps, above its
bottom horizontal segment and below the final station. -/
theorem hostReturn_outside (F : Formula n) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hF : F.isEmpty = false)
    (hx : 0 ≤ p.1) (hy : -2 < p.2) (ht : p.2 < (60 * F.length + 40 * n + 36 : ℕ)) :
    False := by
  have hr : p.2 < ((variableRailPoint F (2 * n + 1) true).2 : ℝ) := by
    rw [variableRailPoint_last_height]
    exact ht
  have entry := hostReturn_contact_below_last F hp (by linarith) hy hr
  simp only [hF, Bool.false_eq_true, ite_false] at entry
  linarith [entry.1]

/-- The outer return is disjoint from the lower transfer, which is used for nonempty formulas. -/
theorem hostReturn_disjoint_relayToStations (F : Formula n) (hF : F.isEmpty = false) :
    Disjoint (support (hostReturn F)) (support (relayToStations F)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have ⟨⟨hx, _⟩, ⟨hlo, hhi⟩, _⟩ := relayToStations_support F hq
  rw [fanLeft_eq] at hx
  have hx0 : (0 : ℝ) ≤ p.1 := by linarith [Nat.cast_nonneg (α := ℝ) (lastCol F).val]
  have htop : (8 : ℝ) < (60 * F.length + 40 * n + 36 : ℕ) := by
    exact_mod_cast (show 8 < 60 * F.length + 40 * n + 36 by omega)
  exact hostReturn_outside F hp hF hx0 (by linarith) (hhi.trans_lt htop)

/-- A fan lane is an occurrence of a clause in a nonempty formula. -/
theorem formula_nonempty_of_fanLane (F : Formula n) (lane : Fin (grouped F).length) :
    F.isEmpty = false := by
  cases F with
  | nil =>
    have h : (grouped ([] : Formula n)).length = 0 := by simp [grouped_length]
    exact (Nat.not_lt_zero _ (lane.isLt.trans_eq h)).elim
  | cons c cs => rfl

/-- The outer return stays outside the fan paths. -/
theorem hostReturn_disjoint_fanRoute (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) : Disjoint (support (hostReturn F)) (support (fanRoute F lane upper)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have hF := formula_nonempty_of_fanLane F lane
  obtain ⟨hx, _, hy, ht⟩ := support_bounds_of_points
    (fun _ => fanRoute_fits F lane upper) hq
  have hpos : (0 : ℝ) ≤ p.1 := by exact_mod_cast hx
  have hlow : (0 : ℝ) ≤ p.2 := by exact_mod_cast hy
  have hhi : p.2 ≤ (60 * F.length + 40 * n : ℕ) := by exact_mod_cast ht
  have htop : ((60 * F.length + 40 * n : ℕ) : ℝ) <
      (60 * F.length + 40 * n + 36 : ℕ) := by
    exact_mod_cast (show 60 * F.length + 40 * n < 60 * F.length + 40 * n + 36 by omega)
  exact hostReturn_outside F hp hF hpos (by linarith) (hhi.trans_lt htop)

private theorem hostReturn_station_interval (F : Formula n) {a b : ℕ}
    (ha : a ≤ 2 * n + 1) (hb : b ≤ 2 * n + 1) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hx : 0 ≤ p.1)
    (hlo : ((variableRailPoint F a false).2 : ℝ) ≤ p.2)
    (hhi : p.2 ≤ ((variableRailPoint F b true).2 : ℝ)) :
    (b = 2 * n + 1 ∧ p = realPoint (variableRailPoint F (2 * n + 1) true)) ∨
      (F.isEmpty = true ∧ a = 0 ∧ p = realPoint (variableRailPoint F 0 false)) := by
  have low := (variableRailPoint_height F a false ha).1
  have top := station_exit_mono F hb
  rcases hostReturn_interior F hp (by linarith) (by cast_linarith only [low, hlo])
      (by cast_linarith only [top, hhi]) with ⟨col, height⟩ | ⟨col, height⟩
  · have last : b = 2 * n + 1 := by
      by_contra hne
      have ltLast := variableRailPoint_lt F (lt_of_le_of_ne hb hne) true true
      cast_linarith only [hhi, height, ltLast]
    exact Or.inl ⟨last, Prod.ext col (le_antisymm (last ▸ hhi) height)⟩
  · cases hF : F.isEmpty
    · simp only [hF, Bool.false_eq_true, ite_false] at col
      linarith
    · simp only [hF, ite_true] at col
      obtain ⟨first, hy⟩ := firstStation_of_low F a hlo height
      exact Or.inr ⟨rfl, first, Prod.ext col hy⟩

/-- A contact in a complement tile with the closing route is at the final station's
exit, or at the first station's entry when there are no clauses. -/
theorem hostReturn_complement_contact (F : Formula n) (v : Fin (n + 1))
    {r : Route} (hr : r ∈ (variableComplement F v).routes) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support r) :
    (v.val = n ∧ p = realPoint (variableRailPoint F (2 * n + 1) true)) ∨
      (F.isEmpty = true ∧ v.val = 0 ∧ p = realPoint (variableRailPoint F 0 false)) := by
  obtain ⟨⟨hx, _⟩, ⟨hlo, hhi⟩⟩ := variableComplement_bounds F v hr hq
  have hx0 : (0 : ℝ) ≤ (variableRailPoint F (2 * v.val) false).1 := by
    rw [variableRailPoint_column]
    positivity
  rcases hostReturn_station_interval F (by omega) (by omega) hp (hx0.trans hx) hlo hhi with
    ⟨rank, eq⟩ | ⟨empty, rank, eq⟩
  · exact Or.inl ⟨by omega, eq⟩
  · exact Or.inr ⟨empty, by omega, eq⟩

/-- The closing route meets an unused station rail only at a shared end of the host cycle. -/
theorem hostReturn_emptyStation_contact (F : Formula n) {rank : ℕ} (hr : rank ≤ 2 * n + 1)
    {p : ℝ × ℝ} (hp : p ∈ support (hostReturn F)) (hq : p ∈ support (emptyStationRoute F rank)) :
    (rank = 2 * n + 1 ∧ p = realPoint (variableRailPoint F rank true)) ∨
      (F.isEmpty = true ∧ rank = 0 ∧ p = realPoint (variableRailPoint F rank false)) := by
  obtain ⟨hx, hlo, hhi⟩ := emptyStationRoute_support F rank hq
  have hx0 : 0 ≤ p.1 := by
    rw [hx, variableRailPoint_column]
    positivity
  rcases hostReturn_station_interval F hr hr hp hx0 hlo hhi with ⟨rfl, eq⟩ | ⟨empty, rfl, eq⟩
  · exact Or.inl ⟨rfl, eq⟩
  · exact Or.inr ⟨empty, rfl, eq⟩

private theorem railColumn_nonneg (F : Formula n) : 0 ≤ (fanRight F : ℝ) + 45 := by
  have h := variableRailPoint_column F 0 false
  change fanRight F + 45 = _ at h
  cast_linarith only [h, Nat.zero_le (288 * F.length + 92)]

/-- The closing route avoids the bridges between consecutive stations. -/
theorem hostReturn_disjoint_variableBridge (F : Formula n) {rank : ℕ} (hr : rank < 2 * n + 1) :
    Disjoint (support (hostReturn F)) (support (variableBridge F rank)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨hx, hlo, hhi⟩ := variableBridge_support F rank hq
  have hx0 : 0 ≤ p.1 := hx.symm ▸ railColumn_nonneg F
  have bottom := (variableRailPoint_height F rank false hr.le).1.trans_lt
    (variableRailPoint_order F rank).1
  have top := (variableRailPoint_order F (rank + 1)).1.trans_le
    (station_exit_mono F (Nat.succ_le_of_lt hr))
  rcases hostReturn_interior F hp (by linarith) (by cast_linarith only [hlo, bottom])
      (by cast_linarith only [hhi, top]) with h | h
  · cast_linarith only [hhi, top, h.2]
  · cast_linarith only [hlo, bottom, h.2]

/-- The connector between a station and its fan lies below the return's source
and east of its destination. -/
theorem hostReturn_disjoint_stationFanConnector (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    Disjoint (support (hostReturn F)) (support (stationFanConnector F lane exit)) := by
  have hF := formula_nonempty_of_fanLane F lane
  have hr : laneRank F lane < 2 * n + 1 :=
    (bucketRank_lt (target F (grouped F)[lane.val])).trans (Nat.lt_succ_self _)
  have bottom := (variableRailPoint_height F _ false hr.le).1
  have top := variableRailPoint_lt F hr true true
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨hx, hlo, hhi⟩ := stationFanConnector_support F lane exit hq
  have hx0 : 0 ≤ p.1 := hx.symm ▸ railColumn_nonneg F
  rw [variableRailPoint_last_height] at top
  have win :
      (variableRailPoint F (laneRank F lane) false).2 < (fanHeight F lane exit : ℤ) ∧
        (fanHeight F lane exit : ℤ) < (variableRailPoint F (laneRank F lane) true).2 :=
    fanHeight_between_station_ends F lane exit
  cases exit <;> simp only [endConnectorHeights, Bool.false_eq_true, ite_false, ite_true] at hlo hhi
  all_goals
    exact hostReturn_outside F hp hF hx0 (by cast_linarith only [bottom, win.1, hlo])
      (by cast_linarith only [top, win.2, hhi])

/-- Both station terminals lie in the reserve, excluding its lower boundary. -/
theorem variableRailPoint_between_reserves (F : Formula n) (rank : ℕ) (exit : Bool) :
    (variableBaseHeight F rank : ℤ) < (variableRailPoint F rank exit).2 ∧
      (variableRailPoint F rank exit).2 ≤ (variableBaseHeight F (rank + 1) : ℤ) := by
  have step := variableBaseHeight_succ F rank
  cases exit <;> simp only [variableRailPoint, Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- The placed tile occupies the height band reserved for its signed variable. -/
theorem placedFanTile_stationBand (F : Formula n) (lane : Fin (grouped F).length)
    {r : Route} (hr : r ∈ (placedFanTile F lane).routes) {p : ℝ × ℝ}
    (hp : p ∈ support r) :
    let rank := bucketRank (target F (grouped F)[lane.val])
    ((variableRailPoint F rank false).2 : ℝ) ≤ p.2 ∧
      p.2 ≤ (variableBaseHeight F (rank + 1) : ℝ) := by
  obtain ⟨lower, upper⟩ := placedFanTile_between_variables F lane hr hp
  refine ⟨?_, upper⟩
  change ((variableBaseHeight F (bucketRank (target F (grouped F)[lane.val])) + 8 : ℕ) : ℝ) ≤ p.2
  cast_linarith only [lower]

/-- The rail between ordered fan lanes of one station stays strictly between
that station's entry and exit vertices. -/
theorem fanRail_stationBand (F : Formula n) (a b : Fin (grouped F).length)
    (lt : a < b) (same : target F (grouped F)[a.val] = target F (grouped F)[b.val])
    {p : ℝ × ℝ} (hp : p ∈ support (fanRail F a b)) :
    let rank := bucketRank (target F (grouped F)[a.val])
    ((variableRailPoint F rank false).2 : ℝ) < p.2 ∧
      p.2 < ((variableRailPoint F rank true).2 : ℝ) := by
  obtain ⟨_, lower, upper⟩ := fanRail_support F a b lt hp
  have below := (fanHeight_between_station_ends F a true).1
  have above := (fanHeight_between_station_ends F b false).2
  rw [← same] at above
  exact ⟨by cast_linarith only [below, lower], by cast_linarith only [above, upper]⟩

/-- A fan connector leaving or approaching its station stays inside that station's
closed height interval. -/
theorem stationFanConnector_stationBand (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) {p : ℝ × ℝ} (hp : p ∈ support (stationFanConnector F lane exit)) :
    let rank := bucketRank (target F (grouped F)[lane.val])
    ((variableRailPoint F rank false).2 : ℝ) ≤ p.2 ∧
      p.2 ≤ ((variableRailPoint F rank true).2 : ℝ) := by
  obtain ⟨_, lower, upper⟩ := stationFanConnector_support F lane exit hp
  have height := fanHeight_between_station_ends F lane exit
  cases exit
  · change p.2 ≤ (fanHeight F lane false : ℝ) at upper
    exact ⟨lower, by cast_linarith only [height.2, upper]⟩
  · change (fanHeight F lane true : ℝ) ≤ p.2 at lower
    exact ⟨by cast_linarith only [height.1, lower], upper⟩

/-- A fan rail between two tiles misses all complement tiles. -/
theorem fanRail_disjoint_complement (F : Formula n) (a b : Fin (grouped F).length)
    (lt : a < b) (same : target F (grouped F)[a.val] = target F (grouped F)[b.val])
    (v : Fin (n + 1))
    {s : Route} (hr : s ∈ (variableComplement F v).routes) :
    Disjoint (support (fanRail F a b)) (support s) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have x := (fanRail_support F a b lt hp).1
  obtain ⟨sign, exit, rfl⟩ := variableComplement_rail_contact F v hr hq
    (by simpa [variableRailPoint] using x)
  obtain ⟨lower, upper⟩ := fanRail_stationBand F a b lt same hp
  have rank := stationTerminal_mem_band F exit lower.le upper.le
  rw [rank] at lower upper
  cases exit
  · exact (lt_irrefl _ lower)
  · exact (lt_irrefl _ upper)

/-- A station-to-fan segment meets a complement tile only at the station terminal
from which the segment leaves or to which it returns. -/
theorem stationFanConnector_complement_contact (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) (v : Fin (n + 1)) {s : Route} (hr : s ∈ (variableComplement F v).routes)
    {p : ℝ × ℝ} (hp : p ∈ support (stationFanConnector F lane exit)) (hq : p ∈ support s) :
    p = realPoint (variableRailPoint F (bucketRank (target F (grouped F)[lane.val])) exit) := by
  obtain ⟨x, lo, hi⟩ := stationFanConnector_support F lane exit hp
  obtain ⟨sign, out, rfl⟩ := variableComplement_rail_contact F v hr hq
    (by simpa [variableRailPoint] using x)
  obtain ⟨lower, upper⟩ := stationFanConnector_stationBand F lane exit hp
  have rank := stationTerminal_mem_band F out lower upper
  have heights := fanHeight_between_station_ends F lane exit
  rw [rank] at lo hi ⊢
  cases out <;> cases exit
  · rfl
  · change (fanHeight F lane true : ℝ) ≤
      ((variableRailPoint F (bucketRank (target F (grouped F)[lane.val])) false).2 : ℝ) at lo
    cast_linarith only [lo, heights.1]
  · change ((variableRailPoint F (bucketRank (target F (grouped F)[lane.val])) true).2 : ℝ) ≤
      (fanHeight F lane false : ℝ) at hi
    cast_linarith only [hi, heights.2]
  · rfl

-- Both signs of variable zero are absent, but each still reserves one lane.
private example :
    let F : Formula 2 := [fun _ => (1, true)]
    fanHeight F ⟨0, by decide⟩ false = 69 := by decide +kernel

-- With no clauses or variables, the host cycle still reserves both stations of the spare pair.
private example : (variableComplement ([] : Formula 0) 0).positions.take 4 =
    [(92, 8), (92, 16), (92, 28), (92, 36)] := by
  have empty : grouped ([] : Formula 0) = [] :=
    List.length_eq_zero_iff.mp (by simp [grouped_length])
  rw [variableComplement, ExclusiveOr.complementDrawing_terminals]
  simp [fanRight, fanLeft, relayPoint, lastCol, columns_eq, variableRailPoint,
    variableBaseHeight, lanesBefore, empty]

end Cslib.Complexity.Plesnik.Layout
