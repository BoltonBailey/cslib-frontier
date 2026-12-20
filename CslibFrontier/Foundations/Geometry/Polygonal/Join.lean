/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Route

/-!
# Adding one segment to either end of a polygonal route

`Route.prepend` and `Route.append` each add exactly one real segment. Their contact
conditions distinguish the two parameter ends, including when the new route closes.
Adding a segment to an already closed route cannot preserve simplicity, and a new
degenerate segment is rejected.

## Main results

* `Cslib.Polygonal.Route.IsSimple.position_eq_of_eval_eq`: exact continuum position
  equality from equal evaluations on a simple route with distinct ends.

These are original finite route constructions. No topological path replacement theorem
or geometric drawing provider is assumed.
-/

public section

namespace Cslib.Polygonal.Route

/-- Add the segment from `a` to the old start. This adds exactly one segment. -/
@[expose] def prepend (a : ℂ) (p : Route) : Route where
  bends := p.bends + 1
  point := Fin.cases a p.point

/-- Add the segment from the old finish to `b`. This adds exactly one segment. -/
@[expose] def append (p : Route) (b : ℂ) : Route where
  bends := p.bends + 1
  point := Fin.lastCases b p.point

/-- Prepending adds exactly one segment. -/
@[simp] theorem segments_prepend (a : ℂ) (p : Route) :
    (Route.prepend a p).segments = p.segments + 1 := rfl

/-- Appending adds exactly one segment. -/
@[simp] theorem segments_append (p : Route) (b : ℂ) :
    (p.append b).segments = p.segments + 1 := rfl

/-- The new initial segment has its full real affine parameter. -/
theorem eval_prepend_zero (a : ℂ) (p : Route) (t : ℝ) :
    (Route.prepend a p).eval 0 t = AffineMap.lineMap a p.start t := rfl

/-- Every old segment retains its orientation and local real parameter after prepending. -/
theorem eval_prepend_succ (a : ℂ) (p : Route) (i : Fin p.segments) (t : ℝ) :
    (Route.prepend a p).eval i.succ t = p.eval i t := by
  simp only [eval, prepend, Fin.castSucc_succ, Fin.cases_succ]

/-- Every old segment retains its orientation and local real parameter after appending. -/
theorem eval_append_castSucc (p : Route) (b : ℂ) (i : Fin p.segments) (t : ℝ) :
    (p.append b).eval i.castSucc t = p.eval i t := by
  simp only [eval, append, Fin.succ_castSucc, Fin.lastCases_castSucc]

/-- The new final segment has its full real affine parameter. -/
theorem eval_append_last (p : Route) (b : ℂ) (t : ℝ) :
    (p.append b).eval (Fin.last p.segments) t = AffineMap.lineMap p.finish b t := by
  simp [eval, append, finish, segments]

/-- Prepending changes only the start endpoint. -/
@[simp] theorem endpoint_prepend (a : ℂ) (p : Route) (b : Bool) :
    (Route.prepend a p).endpoint b = if b then p.finish else a := by
  cases b
  · rfl
  · simp [endpoint, finish, prepend, segments, ← Fin.succ_last]

/-- Appending changes only the finish endpoint. -/
@[simp] theorem endpoint_append (p : Route) (b : ℂ) (side : Bool) :
    (p.append b).endpoint side = if side then b else p.start := by
  cases side
  · simp only [endpoint, Bool.false_eq_true, ↓reduceIte, start, append]
    change Fin.lastCases b p.point (0 : Fin (p.bends + 2)).castSucc = p.point 0
    rw [Fin.lastCases_castSucc]
  · simp [endpoint, finish, append, segments]

/-- The new start germ is the added segment; the old final outgoing germ is unchanged. -/
@[simp] theorem germ_prepend (a : ℂ) (p : Route) (b : Bool) :
    (Route.prepend a p).germ b = if b then p.germ true else p.start - a := by
  cases b
  · rfl
  · simp only [germ, ↓reduceIte, prepend, finish, segments, ← Fin.succ_last,
      Fin.castSucc_succ, Fin.cases_succ]

/-- The old initial germ is unchanged; the new finish germ points back along the added segment. -/
@[simp] theorem germ_append (p : Route) (b : ℂ) (side : Bool) :
    (p.append b).germ side = if side then p.finish - b else p.germ false := by
  cases side
  · change Fin.lastCases b p.point (Fin.succ (0 : Fin (p.bends + 1)).castSucc) -
      Fin.lastCases b p.point (0 : Fin (p.bends + 2)).castSucc = p.point (Fin.succ 0) - p.point 0
    rw [← Fin.castSucc_succ, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  · simp [germ, append, finish, segments]

/-- Prepending shifts every old global route parameter by one. -/
theorem position_prepend_succ (a : ℂ) (p : Route) (i : Fin p.segments) (t : ℝ) :
    (Route.prepend a p).position i.succ t = 1 + p.position i t := by
  simp only [position, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- Appending preserves every old global route parameter. -/
theorem position_append_castSucc (p : Route) (b : ℂ) (i : Fin p.segments) (t : ℝ) :
    (p.append b).position i.castSucc t = p.position i t := rfl

/-- On a simple route with distinct ends, equal evaluations have equal chain positions. -/
theorem IsSimple.position_eq_of_eval_eq {p : Route} (hp : p.IsSimple)
    (hopen : p.start ≠ p.finish) (i j : Fin p.segments) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (heq : p.eval i s = p.eval j t) :
    p.position i s = p.position j t := by
  rcases hp i j s t hs ht heq with h | ⟨h, k⟩ | ⟨h, k⟩
  · exact h
  · exact (hopen ((p.at_eq_start i hs h).symm.trans (heq.trans (p.at_eq_finish j ht k)))).elim
  · exact (hopen ((p.at_eq_start j ht k).symm.trans (heq.symm.trans (p.at_eq_finish i hs h)))).elim

/-- A simple route may be prepended with one nondegenerate segment if every contact
is either the intended join or the two distinct parameter ends of the new closed route.
The latter alternative is allowed only by actual geometric equality. -/
theorem IsSimple.prepend {p : Route} (hp : p.IsSimple) {a : ℂ} (ha : a ≠ p.start)
    (hcontact : ∀ (j : Fin p.segments) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      AffineMap.lineMap a p.start s = p.eval j t →
        (s = 1 ∧ p.AtEnd j t false) ∨ (s = 0 ∧ p.AtEnd j t true)) :
    (Route.prepend a p).IsSimple := by
  have hopen : p.start ≠ p.finish := fun heq => by
    rcases hcontact (Fin.last p.bends) 1 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
        (by simpa [eval_one, finish, segments] using heq) with ⟨_, h⟩ | ⟨h, _⟩
    · exact one_ne_zero ((p.atEnd_false_iff _ ⟨zero_le_one, le_rfl⟩).mp h).2
    · exact one_ne_zero h
  have cross (j : Fin p.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
      (heq : AffineMap.lineMap a p.start s = p.eval j t) :
      (Route.prepend a p).position 0 s = (Route.prepend a p).position j.succ t ∨
        ((Route.prepend a p).AtEnd 0 s false ∧ (Route.prepend a p).AtEnd j.succ t true) :=
    (hcontact j s t hs ht heq).imp
      (fun ⟨hs1, ht0⟩ => by
        rw [position_prepend_succ, show p.position j t = 0 from ht0, hs1]
        simp [position])
      (fun ⟨hs0, ht1⟩ => ⟨by simp [AtEnd, position, hs0], by
        change (Route.prepend a p).position j.succ t = ((p.segments + 1 : ℕ) : ℝ)
        rw [position_prepend_succ, show p.position j t = p.segments from ht1]
        simp [segments, add_comm]⟩)
  intro i j s t hs ht
  refine Fin.cases (n := p.segments) (Fin.cases (n := p.segments)
      (fun heq => .inl (congrArg _ (AffineMap.lineMap_injective ℝ ha heq)))
      (fun j heq => (cross j hs ht (heq.trans (eval_prepend_succ a p j t))).imp_right .inl) j)
    (fun i => Fin.cases (n := p.segments)
      (fun heq => (cross i ht hs (heq.symm.trans (eval_prepend_succ a p i s))).imp Eq.symm
        fun h => .inr ⟨h.2, h.1⟩)
      (fun j heq => .inl (by
        simp [position_prepend_succ, hp.position_eq_of_eval_eq hopen i j hs ht
          ((eval_prepend_succ a p i s).symm.trans (heq.trans (eval_prepend_succ a p j t)))])) j) i

/-- A simple route may be appended with one nondegenerate segment under the exact
parameter-level join and possible new-loop closure contact alternatives. -/
theorem IsSimple.append {p : Route} (hp : p.IsSimple) {b : ℂ} (hb : p.finish ≠ b)
    (hcontact : ∀ (i : Fin p.segments) (s t : ℝ), s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 →
      p.eval i s = AffineMap.lineMap p.finish b t →
        (p.AtEnd i s true ∧ t = 0) ∨ (p.AtEnd i s false ∧ t = 1)) :
    (p.append b).IsSimple := by
  have hopen : p.start ≠ p.finish := fun heq =>
    (hcontact 0 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
      (by simpa [eval_zero, start] using heq)).elim
      (fun ⟨h, _⟩ => zero_ne_one ((p.atEnd_true_iff _ ⟨le_rfl, zero_le_one⟩).mp h).2)
      (fun ⟨_, h⟩ => zero_ne_one h)
  have cross (i : Fin p.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
      (heq : p.eval i s = AffineMap.lineMap p.finish b t) :
      (p.append b).position i.castSucc s = (p.append b).position (Fin.last p.segments) t ∨
        ((p.append b).AtEnd i.castSucc s false ∧
          (p.append b).AtEnd (Fin.last p.segments) t true) :=
    (hcontact i s t hs ht heq).imp
      (fun ⟨hs1, ht0⟩ => by
        rw [position_append_castSucc, show p.position i s = p.segments from hs1, ht0]
        simp [position, segments])
      (fun ⟨hs0, ht1⟩ => ⟨hs0, by simp [AtEnd, position, segments, ht1]⟩)
  intro i j s t hs ht
  refine Fin.lastCases (n := p.segments) (Fin.lastCases (n := p.segments)
      (fun heq => .inl (congrArg _ (AffineMap.lineMap_injective ℝ hb
        ((eval_append_last p b s).symm.trans (heq.trans (eval_append_last p b t))))))
      (fun j heq => (cross j ht hs ((eval_append_castSucc p b j t).symm.trans
        (heq.symm.trans (eval_append_last p b s)))).imp Eq.symm fun h => .inr ⟨h.2, h.1⟩) j)
    (fun i => Fin.lastCases (n := p.segments)
      (fun heq => (cross i hs ht ((eval_append_castSucc p b i s).symm.trans
        (heq.trans (eval_append_last p b t)))).imp_right .inl)
      (fun j heq => .inl (hp.position_eq_of_eval_eq hopen i j hs ht
        ((eval_append_castSucc p b i s).symm.trans (heq.trans (eval_append_castSucc p b j t)))))
      j) i

/-- Simplicity rejects a degenerate newly prepended segment. -/
theorem IsSimple.prepend_ne {p : Route} {a : ℂ} (h : (Route.prepend a p).IsSimple) :
    a ≠ p.start := h.segment_ne 0

/-- Simplicity rejects a degenerate newly appended segment. -/
theorem IsSimple.append_ne {p : Route} {b : ℂ} (h : (p.append b).IsSimple) :
    p.finish ≠ b := by
  simpa [Route.append, finish, segments] using h.segment_ne (Fin.last p.segments)

/-- A route that was already closed cannot be extended at its start while remaining
simple: its two old end occurrences would become an interior contact. -/
theorem IsSimple.prepend_start_ne_finish {p : Route} {a : ℂ}
    (h : (Route.prepend a p).IsSimple) : p.start ≠ p.finish := fun heq => by
  have hn : 1 ≤ (p.segments : ℝ) := by exact_mod_cast Nat.le_add_left 1 p.bends
  rcases h 0 (Fin.last p.bends).succ 1 1 ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ (by
      rw [eval_prepend_zero, eval_prepend_succ]
      simpa [eval_one, finish, segments] using heq) with h | ⟨h, _⟩ | ⟨h, _⟩
  all_goals simp only [AtEnd, position, segments_prepend, Fin.val_zero, Fin.val_succ, Fin.val_last,
    Bool.false_eq_true, ↓reduceIte, segments, Nat.cast_zero, Nat.cast_add, Nat.cast_one,
    zero_add] at h
  all_goals linarith

/-- A route that was already closed cannot be extended at its finish while remaining
simple. The old finish is an interior parameter after appending. -/
theorem IsSimple.append_start_ne_finish {p : Route} {b : ℂ}
    (h : (p.append b).IsSimple) : p.start ≠ p.finish := fun heq => by
  have hn : 1 ≤ (p.segments : ℝ) := by exact_mod_cast Nat.le_add_left 1 p.bends
  rcases h (0 : Fin p.segments).castSucc (Fin.last p.segments) 0 0 ⟨le_rfl, zero_le_one⟩
      ⟨le_rfl, zero_le_one⟩ (by
        rw [eval_append_castSucc, eval_append_last]
        simpa [eval_zero, start] using heq) with h | ⟨_, h⟩ | ⟨h, _⟩
  all_goals simp only [AtEnd, position, segments_append, Fin.val_castSucc, Fin.val_zero,
    Fin.val_last, ↓reduceIte, segments, Nat.cast_zero, Nat.cast_add, Nat.cast_one, add_zero] at h
  all_goals linarith

end Cslib.Polygonal.Route
