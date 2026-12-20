/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Join
public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Thickening
import CslibFrontier.Foundations.Geometry.Polygonal.Germs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Concatenating polygonal routes

A concatenation keeps the first route and appends the nodes after the second route's
start. When the ends match, it preserves every actual segment and joins their supports.
Two simple open routes stay simple under the stated contact condition, which also allows
the two remaining ends to close the concatenation. This is original geometry.

Every actual segment parameter is either an unchanged old parameter or a parameter of
an attached end segment. The global position is recorded exactly, so contact proofs can
recover the original route ends after one or both attachments. Finite append words retain
every old segment and specify every added segment by its exact list position.

Uniform samples on the closed unit interval give actual finite routes with exact endpoints.
Uniform continuity confines sufficiently fine chords to any prescribed open thickening of
the original image. For a finite family with disjoint images, one mesh works for every pair.
An affine increase in radius and a Lipschitz bound also ensure that sufficiently fine
segments satisfy the outward chord inequality. Sampling also realizes a continuous path
in an open set by a finite polygonal route with the same endpoints.

## Main results

* `Cslib.Polygonal.Route.support_append`: exact support union for arbitrary routes.
* `Cslib.Polygonal.Route.support_prepend`: exact support after adding the initial segment.
* `Cslib.Polygonal.Route.support_attach`: exact support after adding both end segments.
* `Cslib.Polygonal.Route.segments_foldl_append`: the exact number of segments after a word.
* `Cslib.Polygonal.Route.foldl_append_eval_cases`: all-real evaluation and chain-position
  classification of every actual segment after a finite append word.
* `Cslib.Polygonal.Route.eval_foldl_append_line`: actual adjacent-node evaluation after a line.
-/

public section

namespace Cslib.Polygonal.Route

/-- Every parameter of a prepended route is an old parameter shifted by one, or a
parameter of the new initial segment. The statement holds for every real parameter. -/
theorem prepend_eval_cases (a : ℂ) (p : Route) (i : Fin (Route.prepend a p).segments) (t : ℝ) :
    (∃ j : Fin p.segments, (Route.prepend a p).eval i t = p.eval j t ∧
      (Route.prepend a p).position i t = 1 + p.position j t) ∨
    ((Route.prepend a p).eval i t = AffineMap.lineMap a p.start t ∧
      (Route.prepend a p).position i t = t) := by
  induction i using Fin.cases with
  | zero => exact Or.inr ⟨eval_prepend_zero a p t, by simp [position]⟩
  | succ j =>
    change Fin p.segments at j
    exact Or.inl ⟨j, eval_prepend_succ a p j t, position_prepend_succ a p j t⟩

/-- Every parameter of an appended route is an unchanged old parameter or a parameter
of its new final segment, with its exact global position. -/
theorem append_eval_cases (p : Route) (b : ℂ) (i : Fin (p.append b).segments) (t : ℝ) :
    (∃ j : Fin p.segments, (p.append b).eval i t = p.eval j t ∧
      (p.append b).position i t = p.position j t) ∨
    ((p.append b).eval i t = AffineMap.lineMap p.finish b t ∧
      (p.append b).position i t = (p.segments : ℝ) + t) := by
  induction i using Fin.lastCases with
  | last => exact Or.inr ⟨eval_append_last p b t, rfl⟩
  | cast j =>
    change Fin p.segments at j
    exact Or.inl ⟨j, eval_append_castSucc p b j t, position_append_castSucc p b j t⟩

/-- Appending adds exactly the full closed segment from the previous finish to the
new point. Closed routes and an unchanged finish are admitted without extra hypotheses. -/
theorem support_append (p : Route) (b : ℂ) :
    (p.append b).support = p.support ∪ segment ℝ p.finish b := by
  simp only [support, segment_eq_image_lineMap]
  change (⋃ i : Fin (p.segments + 1), (p.append b).eval i '' Set.Icc 0 1) =
    (⋃ i : Fin p.segments, p.eval i '' Set.Icc 0 1) ∪ _
  rw [Set.iUnion_fin_add_one_eq_iUnion_castSucc]
  simp only [Function.comp_def, eval_append_castSucc, eval_append_last]

/-- Prepending adds exactly the full closed segment from the new point to the old start. -/
theorem support_prepend (a : ℂ) (p : Route) :
    (p.prepend a).support = p.support ∪ segment ℝ a p.start := by
  simp only [support, segment_eq_image_lineMap]
  change (⋃ i : Fin (p.segments + 1), (p.prepend a).eval i '' Set.Icc 0 1) =
    (⋃ i : Fin p.segments, p.eval i '' Set.Icc 0 1) ∪ _
  rw [Set.iUnion_fin_add_one_eq_iUnion_succ, Set.union_comm]
  simp only [Function.comp_def, eval_prepend_succ]
  rfl

/-- Attaching both ends adds exactly the two closed end segments to the old support. -/
theorem support_attach (a : ℂ) (p : Route) (b : ℂ) :
    ((p.prepend a).append b).support =
      p.support ∪ segment ℝ a p.start ∪ segment ℝ p.finish b := by
  have hfinish : (p.prepend a).finish = p.finish := endpoint_prepend a p true
  rw [support_append, support_prepend, hfinish]

/-- Attaching both ends retains every old parameter and distinguishes both new
segments, even when the new route is closed. -/
theorem attach_eval_cases (a : ℂ) (p : Route) (b : ℂ)
    (i : Fin ((Route.prepend a p).append b).segments) (t : ℝ) :
    (∃ j : Fin p.segments, ((Route.prepend a p).append b).eval i t = p.eval j t ∧
      ((Route.prepend a p).append b).position i t = 1 + p.position j t) ∨
    (((Route.prepend a p).append b).eval i t = AffineMap.lineMap a p.start t ∧
      ((Route.prepend a p).append b).position i t = t) ∨
    (((Route.prepend a p).append b).eval i t = AffineMap.lineMap p.finish b t ∧
      ((Route.prepend a p).append b).position i t = (p.segments : ℝ) + 1 + t) := by
  rcases append_eval_cases (Route.prepend a p) b i t with ⟨j, heval, hpos⟩ | ⟨heval, hpos⟩
  · rcases prepend_eval_cases a p j t with ⟨k, heval', hpos'⟩ | ⟨heval', hpos'⟩
    · exact .inl ⟨k, heval.trans heval', hpos.trans hpos'⟩
    · exact .inr (.inl ⟨heval.trans heval', hpos.trans hpos'⟩)
  · exact .inr (.inr ⟨heval.trans (congrArg (AffineMap.lineMap · b t) (endpoint_prepend a p true)),
      by simpa only [segments_prepend, Nat.cast_add, Nat.cast_one] using hpos⟩)

/-- Each appended node contributes exactly one actual segment. -/
theorem segments_foldl_append (p : Route) (nodes : List ℂ) :
    (nodes.foldl Route.append p).segments = p.segments + nodes.length := by
  rw [← List.foldl_hom Route.segments (g₂ := fun n _ => Nat.succ n) (fun p a => rfl),
    List.foldl_const, Nat.succ_iterate]

private theorem index_of_position (p : Route) (i : Fin p.segments) (t : ℝ) (n : ℕ)
    (h : p.position i t = (n : ℝ) + t) : i.val = n := by
  change (i.val : ℝ) + t = (n : ℝ) + t at h
  exact_mod_cast add_right_cancel h

/-- Every final segment is either an unchanged old segment or the specified consecutive
node pair of the append word. Indices, evaluations and positions are exact for ALL real times. -/
theorem foldl_append_eval_cases (p : Route) (nodes : List ℂ)
    (i : Fin (nodes.foldl Route.append p).segments) (t : ℝ) :
    (∃ j : Fin p.segments, i.val = j.val ∧
      (nodes.foldl Route.append p).eval i t = p.eval j t ∧
      (nodes.foldl Route.append p).position i t = p.position j t) ∨
    (∃ q : Fin nodes.length, i.val = p.segments + q.val ∧
      (nodes.foldl Route.append p).eval i t =
        AffineMap.lineMap ((p.finish :: nodes)[q.castSucc]) (nodes[q]) t ∧
      (nodes.foldl Route.append p).position i t = (p.segments : ℝ) + q.val + t) := by
  induction nodes generalizing p with
  | nil => exact .inl ⟨i, rfl, rfl, rfl⟩
  | cons a nodes ih =>
    rcases ih (p.append a) i with ⟨j, _, heval, hpos⟩ | ⟨q, _, heval, hpos⟩
    · rcases append_eval_cases p a j t with ⟨k, hkval, hkpos⟩ | ⟨hkval, hkpos⟩
      · exact .inl ⟨k, index_of_position _ i t k.val (hpos.trans hkpos),
          heval.trans hkval, hpos.trans hkpos⟩
      · have hpos' : ((a :: nodes).foldl Route.append p).position i t = (p.segments : ℝ) + t :=
          hpos.trans hkpos
        exact .inr ⟨0, by simpa using index_of_position _ i t p.segments hpos',
          by simpa using heval.trans hkval, by simpa using hpos'⟩
    · have hpos' : ((a :: nodes).foldl Route.append p).position i t =
          (p.segments : ℝ) + (q.val + 1 : ℕ) + t := by
        change (nodes.foldl Route.append (p.append a)).position i t = _
        rw [hpos, segments_append]
        push_cast
        ring
      have hidx := index_of_position _ i t (p.segments + (q.val + 1))
        (by simpa [Nat.cast_add] using hpos')
      rw [show (p.append a).finish = a from endpoint_append p a true] at heval
      exact .inr ⟨q.succ, hidx, heval, hpos'⟩

/-- All-real evaluation of a line followed by an append word at its actual adjacent nodes. -/
theorem eval_foldl_append_line (a b : ℂ) (nodes : List ℂ)
    (i : Fin (nodes.foldl Route.append (Route.line a b)).segments) (t : ℝ) :
    (nodes.foldl Route.append (Route.line a b)).eval i t =
      AffineMap.lineMap ((a :: b :: nodes)[i.val]'(by
        have hi := i.isLt
        simp only [Route.segments_foldl_append] at hi
        change i.val < 1 + nodes.length at hi
        simp only [List.length_cons]
        omega))
        ((a :: b :: nodes)[i.val + 1]'(by
          have hi := i.isLt
          simp only [Route.segments_foldl_append] at hi
          change i.val < 1 + nodes.length at hi
          simp only [List.length_cons]
          omega)) t := by
  rcases Route.foldl_append_eval_cases (Route.line a b) nodes i t with
    ⟨j, hij, heval, _⟩ | ⟨q, hiq, heval, _⟩
  · obtain rfl : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    simpa only [hij, Fin.val_zero, Nat.zero_add, List.getElem_cons_zero,
      List.getElem_cons_succ, Route.eval_line] using heval
  · change i.val = 1 + q.val at hiq
    simpa only [hiq, Nat.add_comm 1 q.val, Nat.add_assoc,
      Fin.getElem_fin, Fin.val_castSucc, List.getElem_cons_succ,
      Route.finish_line] using heval

end Cslib.Polygonal.Route

/-! ### Concatenating polygonal routes -/

namespace Cslib.Polygonal.Route

private abbrev followingNodes (q : Route) : List ℂ :=
  List.ofFn fun j : Fin q.segments => q.point j.succ

/-- Retain the first route, then append the second route's nodes after its start.
When the first finish equals the second start, the route contains exactly the two
original segment chains in traversal order. -/
def concat (p q : Route) : Route := (followingNodes q).foldl Route.append p

/-- Concatenation lists precisely the sum of the two original segment counts. -/
@[simp] theorem segments_concat (p q : Route) :
    (p.concat q).segments = p.segments + q.segments := by
  simp only [concat, segments_foldl_append, followingNodes, List.length_ofFn]

private theorem concat_eval_cases_at (p q : Route) (h : p.finish = q.start)
    (i : Fin (p.concat q).segments) (t : ℝ) :
    (∃ j : Fin p.segments, i.val = j.val ∧ (p.concat q).eval i t = p.eval j t) ∨
      (∃ j : Fin q.segments, i.val = p.segments + j.val ∧ (p.concat q).eval i t = q.eval j t) := by
  rcases foldl_append_eval_cases p (followingNodes q) i t with ⟨j, hj, he, _⟩ | ⟨j, hj, he, _⟩
  · exact .inl ⟨j, hj, he⟩
  · let k : Fin q.segments := ⟨j.val, by simpa [followingNodes] using j.isLt⟩
    refine .inr ⟨k, hj, he.trans (congrArg₂ (AffineMap.lineMap · · t) ?_
      (List.getElem_ofFn (f := fun j : Fin q.segments => q.point j.succ) _))⟩
    cases hm : j.val with
    | zero => simpa [hm, k, Route.start, Route.endpoint] using h
    | succ n =>
      simp only [hm, Fin.getElem_fin, Fin.val_castSucc, List.getElem_cons_succ,
        followingNodes, List.getElem_ofFn]
      exact congrArg q.point (Fin.ext hm.symm)

private theorem eval_left (p q : Route) (h : p.finish = q.start)
    (i : Fin (p.concat q).segments) (j : Fin p.segments) (hij : i.val = j.val) (t : ℝ) :
    (p.concat q).eval i t = p.eval j t := by
  rcases concat_eval_cases_at p q h i t with ⟨k, hk, he⟩ | ⟨k, hk, _⟩
  · exact he.trans (congrArg (fun a => p.eval a t) (Fin.ext (hk.symm.trans hij)))
  · exact (by have := j.isLt; omega : False).elim

private theorem eval_right (p q : Route) (h : p.finish = q.start)
    (i : Fin (p.concat q).segments) (j : Fin q.segments)
    (hij : i.val = p.segments + j.val) (t : ℝ) : (p.concat q).eval i t = q.eval j t := by
  rcases concat_eval_cases_at p q h i t with ⟨k, hk, _⟩ | ⟨k, hk, he⟩
  · exact (by have := k.isLt; omega : False).elim
  · exact he.trans (congrArg (fun a => q.eval a t) (Fin.ext (by omega)))

/-- Label the joined segments by the segment positions of the first and second routes. -/
def concatSegmentEquiv (p q : Route) :
    Fin p.segments ⊕ Fin q.segments ≃ Fin (p.concat q).segments :=
  finSumFinEquiv.trans (finCongr (segments_concat p q).symm)

/-- Left segment indices keep their values in the concatenation. -/
theorem val_concatSegmentEquiv_inl (p q : Route) (i : Fin p.segments) :
    (concatSegmentEquiv p q (.inl i)).val = i.val := by
  unfold concatSegmentEquiv
  rfl

/-- Right segment indices are shifted by the number of left segments. -/
theorem val_concatSegmentEquiv_inr (p q : Route) (i : Fin q.segments) :
    (concatSegmentEquiv p q (.inr i)).val = p.segments + i.val := by
  unfold concatSegmentEquiv
  rfl

/-- The segment labels of a concatenation preserve affine evaluation at every real time. -/
theorem eval_concatSegmentEquiv (p q : Route) (h : p.finish = q.start)
    (i : Fin p.segments ⊕ Fin q.segments) (t : ℝ) :
    (p.concat q).eval (concatSegmentEquiv p q i) t =
      i.elim (fun j => p.eval j t) (fun j => q.eval j t) := by
  rcases i with i | i
  · exact eval_left p q h _ i rfl t
  · exact eval_right p q h _ i rfl t

/-- Every joined segment has one source segment whose evaluation it preserves for all real
parameters. The source index is unchanged on the left and shifted on the right. -/
theorem concat_eval_cases (p q : Route) (h : p.finish = q.start)
    (i : Fin (p.concat q).segments) :
    (∃ j : Fin p.segments, i.val = j.val ∧ ∀ t, (p.concat q).eval i t = p.eval j t) ∨
    (∃ j : Fin q.segments, i.val = p.segments + j.val ∧
      ∀ t, (p.concat q).eval i t = q.eval j t) := by
  obtain ⟨j, rfl⟩ := (concatSegmentEquiv p q).surjective i
  rcases j with j | j
  · exact Or.inl ⟨j, rfl, eval_concatSegmentEquiv p q h (Sum.inl j)⟩
  · exact Or.inr ⟨j, rfl, eval_concatSegmentEquiv p q h (Sum.inr j)⟩

/-- A sum that assigns a value to each ordered pair of consecutive route points splits
into the two original sums when the joined ends match. -/
theorem sum_segments_concat {M : Type*} [AddCommMonoid M] (p q : Route)
    (h : p.finish = q.start) (f : ℂ → ℂ → M) :
    (∑ i : Fin (p.concat q).segments, f ((p.concat q).point i.castSucc)
      ((p.concat q).point i.succ)) =
      (∑ i : Fin p.segments, f (p.point i.castSucc) (p.point i.succ)) +
        ∑ i : Fin q.segments, f (q.point i.castSucc) (q.point i.succ) := by
  let e := concatSegmentEquiv p q
  let value (r : Route) (i : Fin r.segments) := f (r.point i.castSucc) (r.point i.succ)
  have hvalue (r s : Route) (i : Fin r.segments) (j : Fin s.segments)
      (he : ∀ t, r.eval i t = s.eval j t) : value r i = value s j :=
    congrArg₂ f (by simpa only [eval, AffineMap.lineMap_apply_zero] using he 0)
      (by simpa only [eval, AffineMap.lineMap_apply_one] using he 1)
  change (∑ i, value (p.concat q) i) = (∑ i, value p i) + ∑ j, value q j
  rw [← Equiv.sum_comp e (value (p.concat q)), Fintype.sum_sum_type]
  exact congrArg₂ _
    (Finset.sum_congr rfl fun i _ => hvalue _ _ _ _ (eval_concatSegmentEquiv p q h (Sum.inl i)))
    (Finset.sum_congr rfl fun i _ => hvalue _ _ _ _ (eval_concatSegmentEquiv p q h (Sum.inr i)))

private theorem eval_end_concat (p q : Route) (h : p.finish = q.start) (b : Bool) (t : ℝ) :
    (p.concat q).eval ((p.concat q).endSegment b) t =
      if b then q.eval (q.endSegment b) t else p.eval (p.endSegment b) t := by
  cases b
  · exact eval_left p q h _ _ rfl t
  · apply eval_right p q h
    have hn := segments_concat p q
    simp only [endSegment, ↓reduceIte, Fin.val_last, segments] at hn ⊢
    omega

/-- With matching ends, the concatenation keeps the two outer endpoints. -/
theorem endpoint_concat (p q : Route) (h : p.finish = q.start) (b : Bool) :
    (p.concat q).endpoint b = if b then q.endpoint b else p.endpoint b := by
  have he := eval_end_concat p q h b (endTime b 0)
  cases b <;> simpa only [↓reduceIte, eval_near_end, zero_smul, add_zero] using he

/-- With matching ends, the concatenation starts where the first route starts. -/
theorem start_concat {p q : Route} (h : p.finish = q.start) :
    (p.concat q).start = p.start :=
  endpoint_concat p q h false

/-- With matching ends, the concatenation finishes where the second route finishes. -/
theorem finish_concat {p q : Route} (h : p.finish = q.start) :
    (p.concat q).finish = q.finish :=
  endpoint_concat p q h true

/-- With matching ends, the concatenation keeps the two outer outgoing germs. -/
theorem germ_concat (p q : Route) (h : p.finish = q.start) (b : Bool) :
    (p.concat q).germ b = if b then q.germ b else p.germ b := by
  have he := eval_end_concat p q h b (endTime b 1)
  simp only [eval_near_end, one_smul, endpoint_concat p q h] at he
  cases b <;> exact add_left_cancel he

/-- With matching ends, the support is exactly the union of the two old supports. -/
theorem support_concat (p q : Route) (h : p.finish = q.start) :
    (p.concat q).support = p.support ∪ q.support := by
  ext x
  simp only [mem_support_iff, Set.mem_union]
  rw [(concatSegmentEquiv p q).symm.exists_congr_left]
  simp only [Equiv.symm_symm, Sum.exists, eval_concatSegmentEquiv p q h, Sum.elim_inl, Sum.elim_inr]

private theorem position_left (p q : Route) (i : Fin (p.concat q).segments)
    (j : Fin p.segments) (hij : i.val = j.val) (t : ℝ) :
    (p.concat q).position i t = p.position j t := by simp only [position, hij]

private theorem position_right (p q : Route) (i : Fin (p.concat q).segments)
    (j : Fin q.segments) (hij : i.val = p.segments + j.val) (t : ℝ) :
    (p.concat q).position i t = (p.segments : ℝ) + q.position j t := by
  simp only [position, hij, Nat.cast_add]
  ring

/-- Simple open routes concatenate to a simple route when cross contacts are the shared
join or the two remaining ends of a closed concatenation. The contact condition is on
actual closed segment parameters and allows the outer ends to coincide only geometrically. -/
theorem IsSimple.concat {p q : Route} (hp : p.IsSimple) (hq : q.IsSimple)
    (hpopen : p.start ≠ p.finish) (hqopen : q.start ≠ q.finish) (h : p.finish = q.start)
    (hcontact : ∀ (i : Fin p.segments) (j : Fin q.segments) (s t : ℝ),
      s ∈ Set.Icc 0 1 → t ∈ Set.Icc 0 1 → p.eval i s = q.eval j t →
      (p.AtEnd i s true ∧ q.AtEnd j t false) ∨ (p.AtEnd i s false ∧ q.AtEnd j t true)) :
    (p.concat q).IsSimple := by
  have cross (i j : Fin (p.concat q).segments) (k : Fin p.segments) (l : Fin q.segments)
      {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
      (hi : i.val = k.val) (hj : j.val = p.segments + l.val) (he : p.eval k s = q.eval l t) :
      (p.concat q).position i s = (p.concat q).position j t ∨
        ((p.concat q).AtEnd i s false ∧ (p.concat q).AtEnd j t true) := by
    rcases hcontact k l s t hs ht he with ⟨hps, hqt⟩ | ⟨hps, hqt⟩ <;>
      simp only [AtEnd, ↓reduceIte, Bool.false_eq_true] at hps hqt
    · exact .inl (by rw [position_left p q i k hi, position_right p q j l hj, hps, hqt, add_zero])
    · exact .inr ⟨(position_left p q i k hi s).trans hps,
        by simp [AtEnd, position_right p q j l hj, hqt]⟩
  intro i j s t hs ht he
  rcases concat_eval_cases p q h i with ⟨a, ha, hea⟩ | ⟨a, ha, hea⟩ <;>
    rcases concat_eval_cases p q h j with ⟨b, hb, heb⟩ | ⟨b, hb, heb⟩
  · exact .inl (by
      rw [position_left p q i a ha, position_left p q j b hb]
      exact hp.position_eq_of_eval_eq hpopen a b hs ht ((hea s).symm.trans (he.trans (heb t))))
  · exact (cross i j a b hs ht ha hb ((hea s).symm.trans (he.trans (heb t)))).imp_right .inl
  · exact (cross j i b a ht hs hb ha ((heb t).symm.trans (he.symm.trans (hea s)))).imp Eq.symm
      fun hends => .inr ⟨hends.2, hends.1⟩
  · exact .inl (by
      rw [position_right p q i a ha, position_right p q j b hb,
        hq.position_eq_of_eval_eq hqopen a b hs ht ((hea s).symm.trans (he.trans (heb t)))])

/-- Concatenating routes with injective point lists preserves injectivity when the second
route's listed points after its start are distinct from every listed point of the first. -/
theorem points_injective_concat (p q : Route) (h : p.finish = q.start)
    (hp : Function.Injective p.point) (hq : Function.Injective q.point)
    (hdisj : ∀ (a : Fin (p.segments + 1)) (b : Fin q.segments), p.point a ≠ q.point b.succ) :
    Function.Injective (p.concat q).point := by
  have source (k : Fin ((p.concat q).segments + 1)) :
      (∃ a : Fin (p.segments + 1), k.val = a.val ∧ (p.concat q).point k = p.point a) ∨
      (∃ b : Fin q.segments, k.val = p.segments + b.val + 1 ∧
        (p.concat q).point k = q.point b.succ) := by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · exact .inl ⟨0, rfl, p.endpoint_concat q h false⟩
    · rcases p.concat_eval_cases q h i with ⟨a, ha, hev⟩ | ⟨b, hb, hev⟩
      · exact .inl ⟨a.succ, congrArg Nat.succ ha, by simpa only [eval_one] using hev 1⟩
      · exact .inr ⟨b, congrArg Nat.succ hb, by simpa only [eval_one] using hev 1⟩
  intro i j hij
  rcases source i with ⟨a, hi, ha⟩ | ⟨a, hi, ha⟩ <;>
    rcases source j with ⟨b, hj, hb⟩ | ⟨b, hj, hb⟩
  · exact Fin.ext (hi.trans ((congrArg Fin.val (hp (ha.symm.trans (hij.trans hb)))).trans hj.symm))
  · exact (hdisj a b (ha.symm.trans (hij.trans hb))).elim
  · exact (hdisj b a (hb.symm.trans (hij.symm.trans ha))).elim
  · have hval : a.val = b.val :=
      Nat.succ.inj (congrArg Fin.val (hq (ha.symm.trans (hij.trans hb))))
    exact Fin.ext (by rw [hi, hj, hval])

end Cslib.Polygonal.Route

/-! ### Polygonal samples of continuous paths -/

namespace Cslib.Polygonal.Route

open Filter Set
open scoped NNReal Topology

/-- Connect successive uniform samples of `γ` on `[0,1]` by straight segments. -/
noncomputable def sampled (γ : ℝ → ℂ) (m : ℕ) : Route :=
  ⟨m, fun i => γ ((i.val : ℝ) / (m + 1 : ℝ))⟩

/-- Sampling retains the initial endpoint. -/
@[simp] theorem sampled_start (γ : ℝ → ℂ) (m : ℕ) :
    (sampled γ m).start = γ 0 := by
  simp [sampled, start]

/-- Sampling retains the final endpoint. -/
@[simp] theorem sampled_finish (γ : ℝ → ℂ) (m : ℕ) :
    (sampled γ m).finish = γ 1 := by
  change γ (((m + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) = γ 1
  rw [Nat.cast_add, Nat.cast_one, div_self (by positivity)]

private theorem eventually_uniform_mesh_lt {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, 1 / (m + 1 : ℝ) < δ :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds hδ)

private theorem sampled_segment (γ : ℝ → ℂ) (m : ℕ) (i : Fin (sampled γ m).segments) :
    ∃ a b : ℝ, a ∈ Icc 0 1 ∧ b ∈ Icc 0 1 ∧ b - a = 1 / (m + 1 : ℝ) ∧
      (sampled γ m).point i.castSucc = γ a ∧ (sampled γ m).point i.succ = γ b := by
  have hmpos : 0 < (m + 1 : ℝ) := by positivity
  have hiv : (i.val : ℝ) + 1 ≤ m + 1 := by exact_mod_cast i.isLt
  refine ⟨(i.val : ℝ) / (m + 1 : ℝ), ((i.val : ℝ) + 1) / (m + 1 : ℝ),
    ⟨by positivity, (div_le_one hmpos).mpr (by linarith)⟩,
    ⟨by positivity, (div_le_one hmpos).mpr hiv⟩, by ring, rfl, ?_⟩
  exact congrArg γ (by rw [Fin.val_succ, Nat.cast_add, Nat.cast_one])

/-- All sufficiently fine uniform samples of a continuous path stay in any positive
open metric thickening of its image, including along the interiors of the chords. -/
theorem eventually_sampled_support_subset (γ : ℝ → ℂ)
    (hγ : ContinuousOn γ (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (sampled γ m).support ⊆ Metric.thickening ε (γ '' Icc 0 1) := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hγ) ε hε
  filter_upwards [eventually_uniform_mesh_lt hδ] with m hmesh x hx
  obtain ⟨i, t, ht, rfl⟩ := ((sampled γ m).mem_support_iff x).mp hx
  obtain ⟨a, b, ha, hb, hsub, hleft, hright⟩ := sampled_segment γ m i
  have hdist : dist b a < δ := by rwa [Real.dist_eq, hsub, abs_of_nonneg (by positivity)]
  rw [eval, hleft, hright]
  exact Metric.mem_thickening_iff.mpr ⟨γ a, mem_image_of_mem γ ha,
    (convex_ball (γ a) ε).segment_subset (Metric.mem_ball_self hε)
      (Metric.mem_ball.mpr (hclose b hb a ha hdist)) (lineMap_mem_segment ℝ _ _ ht)⟩

/-- If the image of a continuous path lies in an open set, so does the support of
every sufficiently fine polygonal sample. -/
theorem eventually_sampled_support_subset_of_isOpen (γ : ℝ → ℂ)
    (hγ : ContinuousOn γ (Icc 0 1)) {U : Set ℂ} (hU : IsOpen U)
    (hsub : γ '' Icc 0 1 ⊆ U) :
    ∀ᶠ m : ℕ in atTop, (sampled γ m).support ⊆ U := by
  obtain ⟨ε, hε, hthick⟩ :=
    (isCompact_Icc.image_of_continuousOn hγ).exists_thickening_subset_open hU hsub
  exact (eventually_sampled_support_subset γ hγ hε).mono fun _ hs => hs.trans hthick

/-- Pairwise disjoint continuous path images give pairwise disjoint sampled route supports
on every sufficiently fine common mesh. -/
theorem eventually_pairwise_disjoint_sampled {ι : Type*} [Finite ι] (γ : ι → ℝ → ℂ)
    (hγ : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hdisj : Pairwise (fun i j => Disjoint (γ i '' Icc 0 1) (γ j '' Icc 0 1))) :
    ∀ᶠ m : ℕ in atTop, Pairwise (fun i j => Disjoint (sampled (γ i) m).support
      (sampled (γ j) m).support) := by
  refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Filter.Eventually.of_forall fun _ hne => (hne h).elim
  obtain ⟨δ, hδ, hsep⟩ := (hdisj h).exists_thickenings
    (isCompact_Icc.image_of_continuousOn (hγ i))
    (isCompact_Icc.image_of_continuousOn (hγ j)).isClosed
  filter_upwards [eventually_sampled_support_subset (γ i) (hγ i) hδ,
    eventually_sampled_support_subset (γ j) (hγ j) hδ] with _ hi hj _
  exact hsep.mono hi hj

/-- A Lipschitz path whose radius grows affinely from a positive inner radius has
outward chords on every sufficiently fine uniform mesh. The squared chord length is
quadratic in the step size, whereas the squared radial gain has a positive linear bound. -/
theorem eventually_sampled_outward (γ : ℝ → ℂ) (z : ℂ) {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ (Icc 0 1)) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hrad : ∀ t ∈ Icc 0 1, ‖γ t - z‖ = AffineMap.lineMap r R t) :
    ∀ᶠ m : ℕ in atTop, ∀ i : Fin (sampled γ m).segments,
      ‖(sampled γ m).point i.succ - (sampled γ m).point i.castSucc‖ ^ 2 <
        ‖(sampled γ m).point i.succ - z‖ ^ 2 - ‖(sampled γ m).point i.castSucc - z‖ ^ 2 := by
  have hthreshold : 0 < 2 * r * (R - r) / ((K : ℝ) ^ 2 + 1) :=
    div_pos (mul_pos (by positivity) (sub_pos.mpr hrR)) (by positivity)
  filter_upwards [eventually_uniform_mesh_lt hthreshold] with m hmesh i
  obtain ⟨a, b, ha, hb, hstep, hleft, hright⟩ := sampled_segment γ m i
  have hpos : 0 < b - a := by rw [hstep]; positivity
  have hchord : ‖γ b - γ a‖ ≤ (K : ℝ) * (b - a) := by
    simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_pos hpos] using hγ.dist_le_mul b hb a ha
  have hsmall : (K : ℝ) ^ 2 * (b - a) < 2 * r * (R - r) := by
    linarith [(lt_div_iff₀ (by positivity : 0 < (K : ℝ) ^ 2 + 1)).mp (hstep ▸ hmesh)]
  rw [hleft, hright, hrad a ha, hrad b hb, AffineMap.lineMap_apply_ring',
    AffineMap.lineMap_apply_ring']
  have hsq : ‖γ b - γ a‖ ^ 2 ≤ ((K : ℝ) * (b - a)) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hchord
  nlinarith [mul_nonneg (mul_nonneg hpos.le (add_nonneg ha.1 hb.1)) (sq_nonneg (R - r)),
    mul_lt_mul_of_pos_right hsmall hpos]

/-- A continuous path inside an open region admits a polygonal route in the same region
with the original endpoints. -/
theorem exists_support_subset_of_joinedIn {U : Set ℂ} {a b : ℂ}
    (hU : IsOpen U) (h : JoinedIn U a b) :
    ∃ p : Route, p.start = a ∧ p.finish = b ∧ p.support ⊆ U := by
  let γ := h.somePath
  have hsub : γ.extend '' Icc 0 1 ⊆ U := by
    rw [γ.image_extend_of_subset Subset.rfl]
    exact Set.range_subset_iff.mpr h.somePath_mem
  obtain ⟨m, hm⟩ := (eventually_sampled_support_subset_of_isOpen γ.extend
    γ.continuous_extend.continuousOn hU hsub).exists
  exact ⟨sampled γ.extend m, (sampled_start _ _).trans γ.extend_zero,
    (sampled_finish _ _).trans γ.extend_one, hm⟩

end Cslib.Polygonal.Route
