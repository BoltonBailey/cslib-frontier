/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Germs
public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FinCases

/-!
# Cutting the two ends of a finite polygonal route

`Route.cutEnds` moves the two listed endpoints into their original end segments and leaves
all internal listed points unchanged. The two cuts are independent, including when the
route has a single segment. The real local parameters are tracked explicitly, so support
containment and simplicity refer to every real point of every segment.

The sum of the two cut parameters must be less than one. This suffices even for a
single-segment open edge; no artificial bend or degenerate segment is introduced.

Each outgoing germ is multiplied by the positive width of its retained end segment.
This includes one-segment routes, where the opposite cut also changes that width.

Cut the first and last segments at positive outgoing times. The three routes follow
the original traversal order and preserve all real points of the original route.
The parameter law identifies the ends of each new route exactly, including when both
cuts lie in one original segment. `exists_subroute_between` restricts to an interval
with cuts on any two ordered source segments. This is original finite geometry.
-/

public section

namespace Cslib.Polygonal.Route

/-- Cut the initial and final outgoing segments by parameters `s` and `t`. Internal
points and their order are unchanged. Zero cuts are permitted. -/
@[expose] noncomputable def cutEnds (p : Route) (s t : ℝ) : Route where
  bends := p.bends
  point := fun i => if i.val = 0 then p.eval 0 s else
    if i.val = p.segments then p.eval (Fin.last p.bends) (1 - t) else p.point i

/-- The lower original parameter retained in a given segment after the two cuts. -/
@[expose] def cutLower (p : Route) (s : ℝ) (i : Fin p.segments) : ℝ :=
  if i.val = 0 then s else 0

/-- The upper original parameter retained in a given segment after the two cuts. -/
@[expose] def cutUpper (p : Route) (t : ℝ) (i : Fin p.segments) : ℝ :=
  if i.val + 1 = p.segments then 1 - t else 1

/-- The old real segment parameter of a point on the cut route. -/
@[expose] noncomputable def cutTime (p : Route) (s t : ℝ)
    (i : Fin p.segments) (u : ℝ) : ℝ :=
  AffineMap.lineMap (p.cutLower s i) (p.cutUpper t i) u

/-- The two new route ends are the chosen real parameters of the two old end segments. -/
theorem endpoint_cutEnds (p : Route) (s t : ℝ) (b : Bool) :
    (p.cutEnds s t).endpoint b =
      p.eval (p.endSegment b) (endTime b (if b then t else s)) := by
  cases b
  · rfl
  · simp [endpoint, finish, cutEnds, endSegment, endTime, segments]

private theorem point_cutEnds_castSucc (p : Route) (s t : ℝ) (i : Fin p.segments) :
    (p.cutEnds s t).point i.castSucc = p.eval i (p.cutLower s i) := by
  have hlast : ¬i.val = p.segments := Nat.ne_of_lt i.isLt
  by_cases hi : i.val = 0
  · obtain rfl : i = 0 := Fin.ext hi
    rfl
  · simp [cutEnds, cutLower, hi, hlast, eval]

private theorem point_cutEnds_succ (p : Route) (s t : ℝ) (i : Fin p.segments) :
    (p.cutEnds s t).point i.succ = p.eval i (p.cutUpper t i) := by
  by_cases hi : i.val = p.bends
  · obtain rfl : i = Fin.last p.bends := Fin.ext hi
    simp [cutEnds, cutUpper, segments]
  · simp [cutEnds, cutUpper, segments, hi, eval]

/-- Every cut segment is an affine subsegment of the original segment at the same index,
including when the first and last segment are the same. -/
theorem eval_cutEnds (p : Route) (s t : ℝ) (i : Fin p.segments) (u : ℝ) :
    (p.cutEnds s t).eval i u = p.eval i (p.cutTime s t i u) := by
  change AffineMap.lineMap ((p.cutEnds s t).point i.castSucc)
    ((p.cutEnds s t).point i.succ) u = _
  rw [point_cutEnds_castSucc, point_cutEnds_succ]
  exact ((AffineMap.lineMap (p.point i.castSucc) (p.point i.succ)).apply_lineMap _ _ _).symm

/-- Both retained local segment endpoints lie in the old unit interval, in strict order. -/
theorem cut_bounds (p : Route) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1)
    (i : Fin p.segments) :
    0 ≤ p.cutLower s i ∧ p.cutLower s i < p.cutUpper t i ∧ p.cutUpper t i ≤ 1 := by
  dsimp [cutLower, cutUpper]
  split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- Every cut parameter lies between the two retained endpoints of its old segment. -/
theorem cutTime_bounds (p : Route) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t < 1) (i : Fin p.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    p.cutLower s i ≤ p.cutTime s t i u ∧ p.cutTime s t i u ≤ p.cutUpper t i := by
  obtain ⟨_, hlu, _⟩ := p.cut_bounds hs ht hst i
  dsimp [cutTime]
  rw [AffineMap.lineMap_apply_ring']
  constructor <;> nlinarith [hu.1, hu.2]

/-- The lower end of an affine subsegment has only the new zero parameter. -/
theorem cutTime_eq_lower_iff (p : Route) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1) (i : Fin p.segments) (u : ℝ) :
    p.cutTime s t i u = p.cutLower s i ↔ u = 0 := by
  obtain ⟨_, hlu, _⟩ := p.cut_bounds hs ht hst i
  dsimp [cutTime]
  simp only [AffineMap.lineMap_eq_left_iff, ne_of_lt hlu, false_or]

/-- The upper end of an affine subsegment has only the new unit parameter. -/
theorem cutTime_eq_upper_iff (p : Route) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1) (i : Fin p.segments) (u : ℝ) :
    p.cutTime s t i u = p.cutUpper t i ↔ u = 1 := by
  obtain ⟨_, hlu, _⟩ := p.cut_bounds hs ht hst i
  dsimp [cutTime]
  simp only [AffineMap.lineMap_eq_right_iff, ne_of_lt hlu, false_or]

private theorem cutTime_mem_of_bounds (p : Route) {s t : ℝ} (i : Fin p.segments)
    (h : 0 ≤ p.cutLower s i ∧ p.cutLower s i < p.cutUpper t i ∧ p.cutUpper t i ≤ 1)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    p.cutTime s t i u ∈ Set.Icc 0 1 := by
  have hu' : p.cutTime s t i u ∈ Set.Icc (p.cutLower s i) (p.cutUpper t i) :=
    segment_eq_Icc h.2.1.le ▸ lineMap_mem_segment ℝ _ _ hu
  exact ⟨h.1.trans hu'.1, hu'.2.trans h.2.2⟩

/-- Cutting both ends never sends a retained real parameter outside its old segment. -/
theorem cutTime_mem (p : Route) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t < 1) (i : Fin p.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    p.cutTime s t i u ∈ Set.Icc 0 1 :=
  p.cutTime_mem_of_bounds i (p.cut_bounds hs ht hst i) hu

private theorem cutTime_eq_zero (p : Route) {s t u : ℝ} (i : Fin p.segments)
    (h : 0 ≤ p.cutLower s i ∧ p.cutLower s i < p.cutUpper t i ∧ p.cutUpper t i ≤ 1)
    (hu : u ∈ Set.Icc 0 1) (heq : p.cutTime s t i u = 0) : u = 0 := by
  rw [cutTime, AffineMap.lineMap_apply_ring'] at heq
  nlinarith [h.1, h.2.1, hu.1]

private theorem cutTime_eq_one (p : Route) {s t u : ℝ} (i : Fin p.segments)
    (h : 0 ≤ p.cutLower s i ∧ p.cutLower s i < p.cutUpper t i ∧ p.cutUpper t i ≤ 1)
    (hu : u ∈ Set.Icc 0 1) (heq : p.cutTime s t i u = 1) : u = 1 := by
  rw [cutTime, AffineMap.lineMap_apply_ring'] at heq
  nlinarith [h.2.1, h.2.2, hu.2]

/-- Cutting both ends only removes actual points from the continuous support. -/
theorem support_cutEnds_subset (p : Route) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1) :
    (p.cutEnds s t).support ⊆ p.support := fun z hz => by
  obtain ⟨i, u, hu, rfl⟩ := ((p.cutEnds s t).mem_support_iff z).mp hz
  exact eval_cutEnds p s t i u ▸ p.at_mem_support i (p.cutTime_mem hs ht hst i hu)

/-- If every retained segment has positive width within the unit interval, equal original
chain positions give equal restricted positions, including at shared segment endpoints. -/
theorem position_cutEnds_eq_of_source_position_eq {p : Route} {s t u v : ℝ}
    (hbounds : ∀ k, 0 ≤ p.cutLower s k ∧ p.cutLower s k < p.cutUpper t k ∧ p.cutUpper t k ≤ 1)
    (i j : Fin p.segments) (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (heq : p.position i (p.cutTime s t i u) = p.position j (p.cutTime s t j v)) :
    (p.cutEnds s t).position i u = (p.cutEnds s t).position j v := by
  by_cases hij : i = j
  · subst j
    rw [position, position, cutTime, cutTime, AffineMap.lineMap_apply_ring',
      AffineMap.lineMap_apply_ring'] at heq
    exact congrArg _ (by nlinarith [(hbounds i).2.1])
  · wlog hlt : i.val < j.val generalizing i j u v
    · exact (this j i hv hu heq.symm (Ne.symm hij)
        (lt_of_le_of_ne (not_lt.mp hlt) (Fin.val_ne_of_ne hij).symm)).symm
    have hi := p.cutTime_mem_of_bounds i (hbounds i) hu
    have hj := p.cutTime_mem_of_bounds j (hbounds j) hv
    dsimp [position] at heq
    have hi1 : p.cutTime s t i u = 1 := by cast_linarith [hlt, hi.2, hj.1]
    have hj0 : p.cutTime s t j v = 0 := by cast_linarith [hlt, hi.2, hj.1]
    rw [hi1, hj0] at heq
    rw [cutTime_eq_one p i (hbounds i) hu hi1, cutTime_eq_zero p j (hbounds j) hv hj0]
    exact heq

/-- If a retained point was at an old route end, it is at the same end of the cut route.
The converse need not hold: a positive cut creates a new end in an old segment interior. -/
theorem atEnd_cutEnds_of_atEnd {p : Route} {s t u : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1)
    (i : Fin p.segments) (hu : u ∈ Set.Icc 0 1) (b : Bool)
    (heq : p.AtEnd i (p.cutTime s t i u) b) : (p.cutEnds s t).AtEnd i u b := by
  have hi := p.cutTime_mem hs ht hst i hu
  cases b
  · obtain ⟨rfl, h0⟩ := (p.atEnd_false_iff i hi).mp heq
    exact ((p.cutEnds s t).atEnd_false_iff 0 hu).mpr
      ⟨rfl, p.cutTime_eq_zero 0 (p.cut_bounds hs ht hst 0) hu h0⟩
  · obtain ⟨rfl, h1⟩ := (p.atEnd_true_iff i hi).mp heq
    exact ((p.cutEnds s t).atEnd_true_iff (Fin.last p.bends) hu).mpr
      ⟨rfl, p.cutTime_eq_one (Fin.last p.bends) (p.cut_bounds hs ht hst _) hu h1⟩

/-- Cutting the two end segments preserves continuous simplicity, also for a closed loop
and for a one-segment open edge. The two cuts may have different parameters. -/
theorem IsSimple.cutEnds {p : Route} (hp : p.IsSimple) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t < 1) : (p.cutEnds s t).IsSimple := by
  intro i j u v hu hv heq
  change Fin p.segments at i j
  rw [eval_cutEnds p s t i u, eval_cutEnds p s t j v] at heq
  rcases hp i j _ _ (p.cutTime_mem hs ht hst i hu)
      (p.cutTime_mem hs ht hst j hv) heq with h | ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inl (position_cutEnds_eq_of_source_position_eq (p.cut_bounds hs ht hst) i j hu hv h)
  · exact Or.inr (Or.inl ⟨atEnd_cutEnds_of_atEnd hs ht hst i hu false h,
      atEnd_cutEnds_of_atEnd hs ht hst j hv true k⟩)
  · exact Or.inr (Or.inr ⟨atEnd_cutEnds_of_atEnd hs ht hst i hu true h,
      atEnd_cutEnds_of_atEnd hs ht hst j hv false k⟩)

end Cslib.Polygonal.Route

/-! ### Outgoing germs after independent cuts -/

namespace Cslib.Polygonal.Route

/-- Independent cuts scale each outgoing germ by its retained segment width. -/
theorem germ_cutEnds (p : Route) (s t : ℝ) (side : Bool) :
    (p.cutEnds s t).germ side =
      (p.cutUpper t (p.endSegment side) - p.cutLower s (p.endSegment side)) • p.germ side := by
  have h : (p.cutEnds s t).germ side =
      p.eval (p.endSegment side) (p.cutTime s t (p.endSegment side) (endTime side 1)) -
        p.eval (p.endSegment side) (p.cutTime s t (p.endSegment side) (endTime side 0)) := by
    rw [← p.eval_cutEnds, ← p.eval_cutEnds]
    change (p.cutEnds s t).germ side =
      (p.cutEnds s t).eval ((p.cutEnds s t).endSegment side) (endTime side 1) -
        (p.cutEnds s t).eval ((p.cutEnds s t).endSegment side) (endTime side 0)
    simp [eval_near_end]
  rw [h]
  cases side <;>
    simp only [endSegment, endTime, cutTime, eval, AffineMap.lineMap_apply_module',
      germ, Bool.false_eq_true, ↓reduceIte, start, finish, Fin.castSucc_zero, Fin.succ_last,
      sub_self, sub_zero] <;>
    module

/-- Valid independent cuts preserve each literal outgoing argument. -/
theorem arg_germ_cutEnds (p : Route) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t < 1) (side : Bool) :
    ((p.cutEnds s t).germ side).arg = (p.germ side).arg := by
  rw [germ_cutEnds, Complex.real_smul,
    Complex.arg_ofReal_mul (sub_pos.mpr (p.cut_bounds hs ht hst _).2.1) _]

end Cslib.Polygonal.Route

/-! ### Trisection of an indexed polygonal route -/

namespace Cslib.Polygonal.Route

/-- The initial chord, retained middle route and final chord, in source order. -/
@[expose] noncomputable def trisect (p : Route) (s t : ℝ) : Fin 3 → Route :=
  ![line p.start (p.cutEnds s t).start, p.cutEnds s t, line (p.cutEnds s t).finish p.finish]

/-- The old start, first cut, last cut and old finish, in traversal order. -/
@[expose] noncomputable def trisectionPoints (p : Route) (s t : ℝ) : Fin 4 → ℂ :=
  ![p.start, p.eval (p.endSegment false) (endTime false s),
    p.eval (p.endSegment true) (endTime true t), p.finish]

/-- Each piece joins the consecutive source boundary points in traversal order. -/
theorem endpoint_trisect (p : Route) (s t : ℝ) (k : Fin 3) (b : Bool) :
    (p.trisect s t k).endpoint b =
      p.trisectionPoints s t (if b then k.succ else k.castSucc) := by
  have hr : (p.cutEnds s t).finish = p.eval (p.endSegment true) (endTime true t) :=
    p.endpoint_cutEnds s t true
  fin_cases k <;> cases b <;> first | rfl | exact hr

/-- The four boundaries of the pieces in the original route's position parameter. -/
@[expose] def trisectionBounds (p : Route) (s t : ℝ) : Fin 4 → ℝ :=
  ![0, s, (p.segments : ℝ) - t, p.segments]

/-- Positive, nonoverlapping cuts give three strictly ordered position intervals. -/
theorem strictMono_trisectionBounds (p : Route) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    StrictMono (p.trisectionBounds s t) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun k => ?_
  fin_cases k
  · exact hs
  · change s < (p.segments : ℝ) - t
    have hn : (1 : ℝ) ≤ p.segments := mod_cast Nat.le_add_left 1 p.bends
    linarith
  · exact sub_lt_self _ ht

private theorem lineMap_cut (p : Route) (b : Bool) (v u : ℝ) :
    AffineMap.lineMap (p.endpoint b) (p.eval (p.endSegment b) (endTime b v)) u =
      p.eval (p.endSegment b) (endTime b (v * u)) := by
  rw [p.eval_near_end b v, p.eval_near_end b (v * u), AffineMap.lineMap_apply_module',
    add_sub_cancel_left, smul_smul, mul_comm u v, add_comm]

private theorem eval_trisect_first (p : Route) (s t : ℝ)
    (i : Fin (p.trisect s t 0).segments) (u : ℝ) :
    (p.trisect s t 0).eval i u = p.eval 0 (s * u) :=
  (eval_line _ _ i u).trans <| by
    rw [show (p.cutEnds s t).start = p.eval (p.endSegment false) (endTime false s) from
      p.endpoint_cutEnds s t false]
    exact p.lineMap_cut false s u

private theorem endTime_last (t u : ℝ) :
    endTime true (t * (1 - u)) = 1 - t + t * u := by
  change 1 - t * (1 - u) = _
  ring

private theorem eval_trisect_last (p : Route) (s t : ℝ)
    (i : Fin (p.trisect s t 2).segments) (u : ℝ) :
    (p.trisect s t 2).eval i u = p.eval (Fin.last p.bends) (1 - t + t * u) :=
  (eval_line _ _ i u).trans <| by
    rw [show (p.cutEnds s t).finish = p.eval (p.endSegment true) (endTime true t) from
      p.endpoint_cutEnds s t true, ← AffineMap.lineMap_apply_one_sub p.finish _ u]
    exact endTime_last t u ▸ p.lineMap_cut true t (1 - u)

private theorem middle_position_lower (p : Route) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1)
    (i : Fin p.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    s ≤ p.position i (p.cutTime s t i u) ∧
      (p.position i (p.cutTime s t i u) = s ↔ (p.cutEnds s t).AtEnd i u false) := by
  by_cases hi : i = 0
  · subst hi
    simpa [AtEnd, position, cutLower] using
      ⟨(p.cutTime_bounds hs.le ht.le hst 0 hu).1, p.cutTime_eq_lower_iff hs.le ht.le hst 0 u⟩
  · have hi1 : (1 : ℝ) ≤ i.val := by exact_mod_cast Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
    have hr := p.cutTime_mem hs.le ht.le hst i hu
    rw [(p.cutEnds s t).atEnd_false_iff i hu]
    exact ⟨by dsimp [position]; linarith [hr.1],
      iff_of_false (by dsimp [position]; linarith [hr.1]) (fun h => hi h.1)⟩

private theorem middle_position_upper (p : Route) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1)
    (i : Fin p.segments) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    p.position i (p.cutTime s t i u) ≤ (p.segments : ℝ) - t ∧
      (p.position i (p.cutTime s t i u) = (p.segments : ℝ) - t ↔
        (p.cutEnds s t).AtEnd i u true) := by
  rw [(p.cutEnds s t).atEnd_true_iff i hu]
  by_cases hi : i = Fin.last p.bends
  · subst hi
    have hb := (p.cutTime_bounds hs.le ht.le hst (Fin.last p.bends) hu).2
    have he := p.cutTime_eq_upper_iff hs.le ht.le hst (Fin.last p.bends) u
    simp only [cutUpper, position, Fin.val_last, cutEnds, segments, Nat.cast_add, Nat.cast_one,
      ↓reduceIte, true_and] at hb he ⊢
    exact ⟨by linarith, ⟨fun h => he.mp (by linarith), fun h => by linarith [he.mpr h]⟩⟩
  · have hic : (i.val : ℝ) + 2 ≤ p.segments := by
      exact_mod_cast Nat.add_le_add_right
        (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (Fin.val_ne_of_ne hi)) 1
    have hlt : (i.val : ℝ) + p.cutTime s t i u < (p.segments : ℝ) - t := by
      linarith [(p.cutTime_mem hs.le ht.le hst i hu).2]
    exact ⟨hlt.le, iff_of_false hlt.ne (fun h => hi h.1)⟩

/-- Each closed piece parameter has a parameter on the original route at the same
point. It lies in the corresponding closed interval and reaches a boundary exactly
when the piece parameter is at the corresponding end. -/
theorem exists_trisect_eval (p : Route) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1)
    (k : Fin 3) (i : Fin (p.trisect s t k).segments) (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    ∃ (j : Fin p.segments) (r : ℝ), r ∈ Set.Icc 0 1 ∧
      p.eval j r = (p.trisect s t k).eval i u ∧
      p.position j r ∈ Set.Icc (p.trisectionBounds s t k.castSucc) (p.trisectionBounds s t k.succ) ∧
      (p.position j r = p.trisectionBounds s t k.castSucc ↔ (p.trisect s t k).AtEnd i u false) ∧
      (p.position j r = p.trisectionBounds s t k.succ ↔ (p.trisect s t k).AtEnd i u true) := by
  have hline (a b : ℂ) (side : Bool) :
      (line a b).AtEnd 0 u side ↔ u = if side then 1 else 0 := by
    cases side <;> simp [AtEnd, position, line]
  fin_cases k
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hsu : s * u ∈ Set.Icc 0 s :=
      ⟨mul_nonneg hs.le hu.1, by simpa using mul_le_mul_of_nonneg_left hu.2 hs.le⟩
    refine ⟨0, s * u, ⟨hsu.1, hsu.2.trans (by linarith)⟩,
      (p.eval_trisect_first s t 0 u).symm, ?_⟩
    change p.position 0 (s * u) ∈ Set.Icc 0 s ∧
      (p.position 0 (s * u) = 0 ↔ (line p.start (p.cutEnds s t).start).AtEnd 0 u false) ∧
      (p.position 0 (s * u) = s ↔ (line p.start (p.cutEnds s t).start).AtEnd 0 u true)
    simp only [position, Fin.val_zero, Nat.cast_zero, zero_add, hline, Bool.false_eq_true,
      ↓reduceIte, mul_eq_zero, hs.ne', false_or, mul_eq_left₀ hs.ne']
    exact ⟨hsu, trivial, trivial⟩
  · exact ⟨i, _, p.cutTime_mem hs.le ht.le hst i hu, (p.eval_cutEnds s t i u).symm,
      ⟨(p.middle_position_lower hs ht hst i hu).1, (p.middle_position_upper hs ht hst i hu).1⟩,
      (p.middle_position_lower hs ht hst i hu).2, (p.middle_position_upper hs ht hst i hu).2⟩
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have htu : t * u ∈ Set.Icc 0 t :=
      ⟨mul_nonneg ht.le hu.1, by simpa using mul_le_mul_of_nonneg_left hu.2 ht.le⟩
    refine ⟨Fin.last p.bends, 1 - t + t * u, ⟨by linarith [htu.1], by linarith [htu.2]⟩,
      (p.eval_trisect_last s t 0 u).symm, ?_⟩
    have hpos : p.position (Fin.last p.bends) (1 - t + t * u) = (p.segments : ℝ) - t + t * u := by
      simp only [position, Fin.val_last, segments, Nat.cast_add, Nat.cast_one]
      ring
    let r := 1 - t + t * u
    change p.position (Fin.last p.bends) r ∈ Set.Icc ((p.segments : ℝ) - t) p.segments ∧
      (p.position (Fin.last p.bends) r = (p.segments : ℝ) - t ↔
        (line (p.cutEnds s t).finish p.finish).AtEnd 0 u false) ∧
      (p.position (Fin.last p.bends) r = p.segments ↔
        (line (p.cutEnds s t).finish p.finish).AtEnd 0 u true)
    rw [hpos, hline, hline]
    simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Icc]
    exact ⟨⟨by linarith [htu.1], by linarith [htu.2]⟩,
      add_eq_left.trans (mul_eq_zero_iff_left ht.ne'),
      ⟨fun h => (mul_eq_left₀ ht.ne').mp (by linarith),
        fun h => by rw [h, mul_one, sub_add_cancel]⟩⟩

/-- Each of the three pieces is simple when the original route is simple.
The original route may have the same start and finish. -/
theorem IsSimple.trisect {p : Route} (hp : p.IsSimple) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) (k : Fin 3) :
    (p.trisect s t k).IsSimple := by
  have hcut (b : Bool) (h : (if b then t else s) ≠ 0) :
      (p.cutEnds s t).endpoint b ≠ p.endpoint b := fun he => by
    rw [p.endpoint_cutEnds, p.eval_near_end] at he
    exact smul_ne_zero h (hp.germ_ne_zero b) (add_left_cancel (he.trans (add_zero _).symm))
  fin_cases k
  · exact isSimple_line (hcut false hs.ne').symm
  · exact hp.cutEnds hs.le ht.le hst
  · exact isSimple_line (hcut true ht.ne')

/-- The pieces cover precisely the continuous support of the original route. -/
theorem support_trisect (p : Route) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    (⋃ k : Fin 3, (p.trisect s t k).support) = p.support := by
  have preimage {a b r : ℝ} (hab : a ≤ b) (hr : r ∈ Set.Icc a b) :
      ∃ u ∈ Set.Icc (0 : ℝ) 1, AffineMap.lineMap a b u = r := by
    rwa [← segment_eq_Icc hab, segment_eq_image_lineMap] at hr
  refine Set.ext fun z => ⟨fun hz => ?_, fun hz => ?_⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    obtain ⟨i, u, hu, he⟩ := ((p.trisect s t k).mem_support_iff z).mp hk
    obtain ⟨j, r, hr, h, _, _, _⟩ := p.exists_trisect_eval hs ht hst k i u hu
    exact (p.mem_support_iff z).mpr ⟨j, r, hr, h.trans he⟩
  · obtain ⟨i, r, hr, rfl⟩ := (p.mem_support_iff z).mp hz
    rcases lt_or_ge r (p.cutLower s i) with hlow | hlow
    · obtain rfl : i = 0 := Classical.byContradiction fun h => not_lt_of_ge hr.1
        (by simpa only [cutLower, ite_eq_right (fun e : i.val = 0 => h (Fin.ext e))] using hlow)
      obtain ⟨u, hu, he⟩ := preimage hs.le ⟨hr.1, hlow.le⟩
      exact Set.mem_iUnion.mpr ⟨0, ((p.eval_trisect_first s t 0 u).trans
        (congrArg (p.eval 0) (by simpa [AffineMap.lineMap_apply_ring', mul_comm] using he))) ▸
          (p.trisect s t 0).at_mem_support 0 hu⟩
    · rcases le_or_gt r (p.cutUpper t i) with hupp | hupp
      · obtain ⟨u, hu, he⟩ := preimage (p.cut_bounds hs.le ht.le hst i).2.1.le ⟨hlow, hupp⟩
        exact Set.mem_iUnion.mpr ⟨1, ((p.eval_cutEnds s t i u).trans (congrArg (p.eval i) he)) ▸
          (p.trisect s t 1).at_mem_support i hu⟩
      · have hi : i.val + 1 = p.segments := Classical.byContradiction fun hn =>
          not_lt_of_ge hr.2 (by simpa only [cutUpper, ite_eq_right hn] using hupp)
        obtain rfl : i = Fin.last p.bends := Fin.ext (Nat.add_right_cancel hi)
        obtain ⟨u, hu, he⟩ := preimage (sub_le_self 1 ht.le)
          ⟨(by simpa [cutUpper, segments] using hupp : 1 - t < r).le, hr.2⟩
        exact Set.mem_iUnion.mpr ⟨2, ((p.eval_trisect_last s t 0 u).trans
          (congrArg (p.eval (Fin.last p.bends)) (show 1 - t + t * u = r by
            rw [← he, AffineMap.lineMap_apply_ring']
            ring))) ▸ (p.trisect s t 2).at_mem_support 0 hu⟩

/-- Cut out a nonempty portion of a route between local times `s` on segment `i` and `t`
on segment `j`. The new segments keep the original interval of indices in order,
with affine time reparameterization only at the cut ends. Equal original chain positions
give equal subroute positions, including at retained joints. If `i` and `j` differ,
their local times are independent. -/
theorem exists_subroute_between (p : Route) (i j : Fin p.segments) (hij : i ≤ j)
    {s t : ℝ} (hs : s ∈ Set.Ico 0 1) (ht : t ∈ Set.Ioc 0 1)
    (hst : i = j → s < t) :
    ∃ q : Route, ∃ e : Fin q.segments ≃o Set.Icc i j,
      let sourceTime (k : Fin q.segments) (u : ℝ) := AffineMap.lineMap
        (if (e k).val = i then s else 0) (if (e k).val = j then t else 1) u
      q.start = p.eval i s ∧ q.finish = p.eval j t ∧ (∀ k,
        let lo := if (e k).val = i then s else 0
        let hi := if (e k).val = j then t else 1
        0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 ∧ ∀ u : ℝ,
          q.eval k u = p.eval (e k).val (sourceTime k u)) ∧
      ∀ (k l : Fin q.segments) {u v : ℝ}, u ∈ Set.Icc 0 1 → v ∈ Set.Icc 0 1 →
        p.position (e k).val (sourceTime k u) = p.position (e l).val (sourceTime l v) →
          q.position k u = q.position l v := by
  have hij' : i.val ≤ j.val := hij
  have hjlt : j.val < p.bends + 1 := j.isLt
  let r : Route := ⟨j.val - i.val, fun k => p.point ⟨i.val + k.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left k.isLt i.val) (by omega)⟩⟩
  let q := r.cutEnds s (1 - t)
  let e : Fin q.segments ≃o Set.Icc i j :=
    { toFun := fun k =>
        have hk : k.val < j.val - i.val + 1 := k.isLt
        ⟨⟨i.val + k.val, show i.val + k.val < p.bends + 1 by omega⟩,
          ⟨Nat.le_add_right _ _, show i.val + k.val ≤ j.val by omega⟩⟩
      invFun := fun k =>
        have hk : k.val.val ≤ j.val := k.property.2
        ⟨k.val.val - i.val, show k.val.val - i.val < j.val - i.val + 1 by omega⟩
      left_inv := fun k => Fin.ext (Nat.add_sub_cancel_left i.val k.val)
      right_inv := fun k => Subtype.ext (Fin.ext (Nat.add_sub_of_le k.property.1))
      map_rel_iff' := fun {a b} => Nat.add_le_add_iff_left }
  have heval (k : Fin q.segments) (u : ℝ) : r.eval k u = p.eval (e k).val u := rfl
  have hcuts (k : Fin q.segments) :
      r.cutLower s k = (if (e k).val = i then s else 0) ∧
      r.cutUpper (1 - t) k = (if (e k).val = j then t else 1) := by
    have hki : k.val = 0 ↔ (e k).val = i :=
      ⟨fun h => Fin.ext ((congrArg (i.val + ·) h).trans (Nat.add_zero i.val)),
        fun h => Nat.add_left_cancel ((congrArg Fin.val h).trans (Nat.add_zero i.val).symm)⟩
    have hkj : k.val + 1 = r.segments ↔ (e k).val = j := by
      rw [Fin.ext_iff]
      change _ ↔ i.val + k.val = j.val
      dsimp [r, segments]
      omega
    exact ⟨by simp only [cutLower, hki], by simp only [cutUpper, hkj, sub_sub_cancel]⟩
  have hbounds (k : Fin q.segments) :
      0 ≤ r.cutLower s k ∧ r.cutLower s k < r.cutUpper (1 - t) k ∧
        r.cutUpper (1 - t) k ≤ 1 := by
    rw [(hcuts k).1, (hcuts k).2]
    split_ifs with h₁ h₂ h₂
    exacts [⟨hs.1, hst (h₁.symm.trans h₂), ht.2⟩, ⟨hs.1, hs.2, le_rfl⟩,
      ⟨le_rfl, ht.1, ht.2⟩, ⟨le_rfl, zero_lt_one, le_rfl⟩]
  let sourceTime (k : Fin q.segments) (u : ℝ) := AffineMap.lineMap
    (if (e k).val = i then s else 0) (if (e k).val = j then t else 1) u
  have htime (k : Fin q.segments) (u : ℝ) : r.cutTime s (1 - t) k u = sourceTime k u := by
    simp only [cutTime, sourceTime, (hcuts k).1, (hcuts k).2]
  refine ⟨q, e, ?_, ?_, fun k => ?_, fun k l u v hu hv he => ?_⟩
  · exact (r.endpoint_cutEnds s (1 - t) false).trans
      ((heval 0 s).trans (congrArg (p.eval · s) (Fin.ext (Nat.add_zero i.val))))
  · exact (r.endpoint_cutEnds s (1 - t) true).trans <|
      (congrArg (r.eval _) (sub_sub_cancel 1 t)).trans
        ((heval (Fin.last r.bends) t).trans
          (congrArg (p.eval · t) (Fin.ext (Nat.add_sub_of_le hij'))))
  · obtain ⟨hl, hlt, hh⟩ := (hcuts k).1 ▸ (hcuts k).2 ▸ hbounds k
    exact ⟨hl, hlt, hh, fun u =>
      (r.eval_cutEnds s (1 - t) k u).trans ((heval k _).trans (congrArg _ (htime k u)))⟩
  · have hsource (m : Fin q.segments) : ((e m).val.val : ℝ) = (i.val : ℝ) + m.val :=
      Nat.cast_add i.val m.val
    apply position_cutEnds_eq_of_source_position_eq (p := r) hbounds k l hu hv
    simp only [position, htime]
    simp only [position, hsource] at he
    linarith only [he]

end Cslib.Polygonal.Route
