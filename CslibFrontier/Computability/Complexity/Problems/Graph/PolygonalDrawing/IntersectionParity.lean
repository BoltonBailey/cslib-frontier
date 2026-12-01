/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Prod

/-!
# Even crossing parity of polygonal drawings

`EvenCrossings` records even indexed open-segment crossing parity on independent edges and
on distinct edge occurrences incident with a marked vertex of a polygonal drawing.
The subdrawing module proves that restricting routes preserves this condition.
Concatenating a directed dart sequence retains the original indexed crossing parities
additively and preserves the two outer germs. Each segment retains its original
point on the corresponding traversed edge route, with the time reversed when needed.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal

/-- Independent edge pairs and pairs incident with a marked vertex have even indexed
open-segment crossing parity. Edges and their incidences are distinguished by list position. -/
@[expose] def EvenCrossings {G : Graph} (D : PolygonalDrawing G) (marked : ℕ → Prop) : Prop :=
  ∀ e f : Fin G.edges.length, e ≠ f →
    ((∀ b c : Bool, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) ∨
      ∃ b c : Bool, Dart.vertex (e, b) = Dart.vertex (f, c) ∧ marked (Dart.vertex (e, b))) →
    (D.route e).intersectionParity (D.route f) = false

private theorem orientedRoute_spec {G : Graph} (D : PolygonalDrawing G) (d : Dart G) :
    let p := if d.2 then (D.route d.1).reverse else D.route d.1
    p.start = D.vertex d.vertex ∧ p.finish = D.vertex d.reverse.vertex ∧
      p.germ false = D.germ d ∧ p.germ true = D.germ d.reverse ∧
      p.support = (D.route d.1).support ∧
      ∀ e, p.intersectionParity (D.route e) = (D.route d.1).intersectionParity (D.route e) := by
  rcases d with ⟨i, tag⟩
  cases tag
  · exact ⟨D.endpoint_eq i false, D.endpoint_eq i true, rfl, rfl, rfl, fun _ => rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, Route.support_reverse _, fun e => ?_⟩
    · change (D.route i).reverse.endpoint false = _
      rw [Route.endpoint_reverse]
      exact D.endpoint_eq i true
    · change (D.route i).reverse.endpoint true = _
      rw [Route.endpoint_reverse]
      exact D.endpoint_eq i false
    · exact Route.germ_reverse _ false
    · exact Route.germ_reverse _ true
    · exact Route.intersectionParity_reverse_left _ _

/-- Orient each edge route along its given dart and concatenate the routes in sequence.
The geometry agrees with traversal when consecutive darts have matching vertices. -/
@[expose] def dartSequenceRoute {G : Graph} (D : PolygonalDrawing G) {n : ℕ}
    (path : Fin (n + 1) → Dart G) : Route :=
  let piece i := if (path i).2 then (D.route (path i).1).reverse else D.route (path i).1
  Fin.foldr n (fun i q => (piece i.castSucc).concat q) (piece (Fin.last n))

/-- The concatenation of a one-dart sequence is the oriented route of that dart. -/
theorem dartSequenceRoute_zero {G : Graph} (D : PolygonalDrawing G)
    (path : Fin 1 → Dart G) :
    let d := path 0
    D.dartSequenceRoute path = if d.2 then (D.route d.1).reverse else D.route d.1 := by
  dsimp only
  rw [dartSequenceRoute, Fin.foldr_zero, show Fin.last 0 = 0 from rfl]

private theorem dartSequenceRoute_succ {G : Graph} (D : PolygonalDrawing G) {n : ℕ}
    (path : Fin (n + 1 + 1) → Dart G) :
    let d := path 0
    let p := if d.2 then (D.route d.1).reverse else D.route d.1
    D.dartSequenceRoute path = p.concat (D.dartSequenceRoute fun i => path i.succ) := by
  dsimp only
  simp only [dartSequenceRoute, Fin.foldr_succ, Fin.castSucc_zero, Fin.castSucc_succ,
    Fin.succ_last, Nat.succ_eq_add_one]
  rfl

private theorem exists_oriented_point_equiv {G : Graph} (D : PolygonalDrawing G) (d : Dart G) :
    let p := if d.2 then (D.route d.1).reverse else D.route d.1
    ∃ e : Fin (p.segments + 1) ≃ Fin ((D.route d.1).segments + 1),
      ∀ k, p.point k = (D.route d.1).point (e k) := by
  rcases d with ⟨i, _ | _⟩
  · exact ⟨Equiv.refl _, fun _ => rfl⟩
  · exact ⟨Fin.revPerm, fun _ => rfl⟩

/-- The route of a consecutive dart sequence has its original outer endpoints and germs.
Its support is the union of the traversed edge supports, and its crossing parity against
any edge sums with multiplicity along the sequence. The route may have self-intersections. -/
theorem dartSequenceRoute_spec {G : Graph} (D : PolygonalDrawing G) {n : ℕ}
    (path : Fin (n + 1) → Dart G)
    (hstep : ∀ i : Fin n, (path i.castSucc).reverse.vertex = (path i.succ).vertex) :
    let p := D.dartSequenceRoute path
    p.start = D.vertex (path 0).vertex ∧
      p.finish = D.vertex (path (Fin.last n)).reverse.vertex ∧
      p.germ false = D.germ (path 0) ∧ p.germ true = D.germ (path (Fin.last n)).reverse ∧
      p.support = ⋃ i, (D.route (path i).1).support ∧
      ∀ e, p.intersectionParity (D.route e) =
        ∑ i, (D.route (path i).1).intersectionParity (D.route e) := by
  dsimp only
  induction n with
  | zero =>
    rw [dartSequenceRoute_zero]
    obtain ⟨hstart, hfinish, hfirst, hlast, hsupport, hparity⟩ :=
      orientedRoute_spec D (path 0)
    refine ⟨hstart, hfinish, hfirst, hlast, ?_, fun e => by simpa using hparity e⟩
    ext z
    simp [hsupport, Fin.fin_one_eq_zero]
  | succ n ih =>
    let tail (i : Fin (n + 1)) := path i.succ
    let d := path 0
    let p := if d.2 then (D.route d.1).reverse else D.route d.1
    let q := D.dartSequenceRoute tail
    obtain ⟨hpStart, hpFinish, hpFirst, _, hpSupport, hpParity⟩ := orientedRoute_spec D d
    obtain ⟨hqStart, hqFinish, _, hqLast, hqSupport, hqParity⟩ := ih tail (fun i => by
      simpa only [tail, Fin.castSucc_succ] using hstep i.succ)
    have hjoin : p.finish = q.start :=
      hpFinish.trans ((congrArg D.vertex (hstep 0)).trans hqStart.symm)
    rw [dartSequenceRoute_succ D path]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Route.endpoint_concat p q hjoin false).trans hpStart
    · exact (Route.endpoint_concat p q hjoin true).trans hqFinish
    · exact (Route.germ_concat p q hjoin false).trans hpFirst
    · exact (Route.germ_concat p q hjoin true).trans hqLast
    · rw [Route.support_concat p q hjoin, hpSupport, hqSupport]
      ext z
      simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ, d, tail]
    · intro e
      rw [Route.intersectionParity_concat_left p q _ hjoin, hpParity, hqParity]
      exact (Fin.sum_univ_succ (fun i => (D.route (path i).1).intersectionParity (D.route e))).symm

/-- Concatenating the edge routes along a path with distinct vertices retains an injective
point list. Only adjacent pieces can share a listed point, and their common endpoint is
stored once by concatenation. -/
theorem HasRegularContacts.dartSequenceRoute_points_injective {G : Graph}
    {D : PolygonalDrawing G} (hD : D.HasRegularContacts) {n : ℕ}
    (path : Fin (n + 1) → Dart G) (hedges : Function.Injective fun i => (path i).1)
    (site : Fin (n + 1 + 1) → ℕ) (hsite : Function.Injective site)
    (hfrom : ∀ i, (path i).vertex = site i.castSucc)
    (hto : ∀ i, (path i).reverse.vertex = site i.succ) :
    Function.Injective (D.dartSequenceRoute path).point := by
  induction n with
  | zero =>
    rw [dartSequenceRoute_zero]
    obtain ⟨e, he⟩ := exists_oriented_point_equiv D (path 0)
    exact fun i j h => e.injective (hD.points_injective _ ((he i).symm.trans (h.trans (he j))))
  | succ n ih =>
    let tail (i : Fin (n + 1)) := path i.succ
    let sites (i : Fin (n + 1 + 1)) := site i.succ
    have htailFrom (i : Fin (n + 1)) : (tail i).vertex = sites i.castSucc := by
      simpa only [tail, sites, Fin.castSucc_succ] using hfrom i.succ
    have htailTo (i : Fin (n + 1)) : (tail i).reverse.vertex = sites i.succ := hto i.succ
    have htail (i : Fin n) : (tail i.castSucc).reverse.vertex = (tail i.succ).vertex :=
      (htailTo i.castSucc).trans ((congrArg sites (Fin.ext rfl)).trans (htailFrom i.succ).symm)
    let d := path 0
    let p := if d.2 then (D.route d.1).reverse else D.route d.1
    let q := D.dartSequenceRoute tail
    have hroute : D.dartSequenceRoute path = p.concat q := dartSequenceRoute_succ D path
    obtain ⟨e, he⟩ := exists_oriented_point_equiv D d
    obtain ⟨hqstart, _, _, _, hqsupport, _⟩ := D.dartSequenceRoute_spec tail htail
    have hpfinish : p.finish = D.vertex d.reverse.vertex := (orientedRoute_spec D d).2.1
    have hjoin : p.finish = q.start := hpfinish.trans
      ((congrArg D.vertex ((hto 0).trans (hfrom (0 : Fin (n + 1)).succ).symm)).trans hqstart.symm)
    have hp : Function.Injective p.point := fun i j h =>
      e.injective (hD.points_injective _ ((he i).symm.trans (h.trans (he j))))
    have hq : Function.Injective q.point := ih tail
      (fun _ _ h => Fin.succ_injective _ (hedges h)) sites
      (fun _ _ h => Fin.succ_injective _ (hsite h)) htailFrom htailTo
    rw [hroute]
    apply p.points_injective_concat q hjoin hp hq
    intro a b hab
    have hmem : (D.route d.1).point (e a) ∈ q.support :=
      ((he a).symm.trans hab).symm ▸ q.point_mem_support b.succ
    rw [show q.support = ⋃ i, (D.route (tail i).1).support from hqsupport] at hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    have hne : d.1 ≠ (tail i).1 := fun hv => Fin.succ_ne_zero i (hedges hv).symm
    obtain ⟨tag, other, hpoint, hv⟩ := hD.point_eq_common_vertex_of_mem_support d.1
      (tail i).1 hne (e a) hi
    have hnot : Dart.vertex (G := G) ((tail i).1, other) ≠ d.vertex := by
      intro hfirst
      rcases Dart.eq_or_eq_reverse_of_edge_eq (d := ((tail i).1, other)) (e := tail i) rfl
        with ht | ht
      · rw [ht, hfrom i.succ, hfrom 0] at hfirst
        exact Fin.succ_ne_zero i.castSucc (hsite hfirst)
      · rw [ht, hto i.succ, hfrom 0] at hfirst
        exact Fin.succ_ne_zero i.succ (hsite hfirst)
    have htag : Dart.vertex (G := G) (d.1, tag) = d.reverse.vertex := by
      rcases Dart.eq_or_eq_reverse_of_edge_eq (d := (d.1, tag)) (e := d) rfl with ht | ht
      · exact (hnot (hv.symm.trans (congrArg Dart.vertex ht))).elim
      · exact congrArg Dart.vertex ht
    have heq : q.point b.succ = q.point 0 := hab.symm.trans
      ((he a).trans (hpoint.trans ((congrArg D.vertex htag).trans (hpfinish.symm.trans hjoin))))
    exact Fin.succ_ne_zero b (hq heq)

private def sigmaFinSucc {n : ℕ} (F : Fin (n + 1) → Type*) :
    (Σ i, F i) ≃ F 0 ⊕ (Σ i : Fin n, F i.succ) where
  toFun x := Fin.cases (motive := fun i => F i → _) Sum.inl
    (fun i j => Sum.inr ⟨i, j⟩) x.1 x.2
  invFun := Sum.elim (Sigma.mk 0) (Sigma.map Fin.succ fun _ => id)
  left_inv := by
    rintro ⟨i, j⟩
    revert j
    exact Fin.cases (fun _ => rfl) (fun _ _ => rfl) i
  right_inv := by rintro (j | ⟨i, j⟩) <;> rfl

private theorem exists_oriented_segment_equiv {G : Graph} (D : PolygonalDrawing G)
    (d : Dart G) :
    let p := if d.2 then (D.route d.1).reverse else D.route d.1
    ∃ e : Fin (D.route d.1).segments ≃ Fin p.segments, ∀ j t,
      p.eval (e j) t = (D.route d.1).eval j (if d.2 then 1 - t else t) := by
  rcases d with ⟨i, tag⟩
  cases tag
  · exact ⟨Equiv.refl _, fun _ _ => rfl⟩
  · exact ⟨Fin.revPerm, fun j t => (Route.eval_reverse _ j.rev t).trans
      (congrArg (fun k => (D.route i).eval k (1 - t)) (Fin.rev_rev j))⟩

/-- Every segment of a consecutive dart sequence corresponds bijectively to one original
route segment at one traversal position. Repeated traversals keep separate indices, and
the exact affine evaluation reverses time precisely on reverse traversals. -/
theorem exists_dartSequenceRoute_segment_equiv {G : Graph} (D : PolygonalDrawing G) {n : ℕ}
    (path : Fin (n + 1) → Dart G)
    (hstep : ∀ i : Fin n, (path i.castSucc).reverse.vertex = (path i.succ).vertex) :
    let p := D.dartSequenceRoute path
    ∃ e : ((i : Fin (n + 1)) × Fin (D.route (path i).1).segments) ≃ Fin p.segments,
      ∀ i j t, p.eval (e ⟨i, j⟩) t =
        (D.route (path i).1).eval j (if (path i).2 then 1 - t else t) := by
  dsimp only
  induction n with
  | zero =>
    rw [dartSequenceRoute_zero]
    obtain ⟨e, he⟩ := exists_oriented_segment_equiv D (path 0)
    let : Unique (Fin 1) := ⟨⟨0⟩, Fin.fin_one_eq_zero⟩
    let onlyPosition := Equiv.uniqueSigma (fun i : Fin 1 => Fin (D.route (path i).1).segments)
    refine ⟨onlyPosition.trans e, fun i => ?_⟩
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    exact he
  | succ n ih =>
    let tail (i : Fin (n + 1)) := path i.succ
    let d := path 0
    let p := if d.2 then (D.route d.1).reverse else D.route d.1
    let q := D.dartSequenceRoute tail
    have htail (i : Fin n) : (tail i.castSucc).reverse.vertex = (tail i.succ).vertex := by
      simpa only [tail, Fin.castSucc_succ] using hstep i.succ
    have hjoin : p.finish = q.start :=
      (orientedRoute_spec D d).2.1.trans
        ((congrArg D.vertex (hstep 0)).trans (D.dartSequenceRoute_spec tail htail).1.symm)
    obtain ⟨e₀, he₀⟩ := exists_oriented_segment_equiv D d
    obtain ⟨e₁, he₁⟩ := ih tail htail
    have hroute : D.dartSequenceRoute path = p.concat q := dartSequenceRoute_succ D path
    rw [hroute]
    let split := sigmaFinSucc (fun i => Fin (D.route (path i).1).segments)
    let label := split.trans ((Equiv.sumCongr e₀ e₁).trans (Route.concatSegmentEquiv p q))
    refine ⟨label, fun i => Fin.cases ?_ (fun k => ?_) i⟩
    · intro j t
      exact (Route.eval_concatSegmentEquiv p q hjoin (Sum.inl (e₀ j)) t).trans (he₀ j t)
    · intro j t
      exact (Route.eval_concatSegmentEquiv p q hjoin (Sum.inr (e₁ ⟨k, j⟩)) t).trans (he₁ k j t)

end Cslib.Complexity.Graph.PolygonalDrawing
