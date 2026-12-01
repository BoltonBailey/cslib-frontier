/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.ConnectedPaths
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CycleSpaceConverse
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceDartColors
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FiberOrder

/-!
# Sector colors after correcting crossing parity

For a vertex-even edge selection, add the crossing parity with its selected
incident edges to each dart color. The resulting colors give the sector
differences of the rotation whose comparisons were flipped by anchored parity.
In the 3-connected case the two ends of each edge account for all of its
crossing terms. The corrected rotation then has numerical genus zero.
At marked vertices its successor agrees with the original clockwise successor.

This is the rotation-system step for the 3-connected case of
[FulekKynclPalvolgyi2017], §3, Case 3. The regular polygonal drawing and its
realized rotation supply the input drawing and its clockwise orders. The
marked vertices supply the set at which incident pairs must cross evenly.
The proof corrects the dart colors algebraically and concludes numerical
genus zero with the marked successors preserved.
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

variable {G : Graph} (D : PolygonalDrawing G)
open Cslib.Polygonal

/-- Indexed crossing parity for distinct edges, extended by zero on the diagonal. -/
private noncomputable def edgeCrossingBit (e f : Fin G.edges.length) : Bool :=
  if f = e then 0 else (D.route f).intersectionParity (D.route e)

private theorem anchoredCrossingParity_eq_edgeCrossingBit {v : ℕ}
    (hindex : Function.Injective fun d : {d : Dart G // d.vertex = v} => d.val.1)
    (o a b : {d : Dart G // d.vertex = v}) :
    D.anchoredCrossingParity o.val a.val b.val =
      D.edgeCrossingBit a.val.1 b.val.1 + D.edgeCrossingBit a.val.1 o.val.1 +
        D.edgeCrossingBit b.val.1 o.val.1 := by
  classical
  by_cases hab : a = b
  · subst b
    simp [anchoredCrossingParity, edgeCrossingBit, Bool.add_eq_xor, Bool.zero_eq_false]
  by_cases hao : a = o
  · subst a
    simp [anchoredCrossingParity, edgeCrossingBit, hindex.ne (Ne.symm hab), hindex.ne hab,
      Route.intersectionParity_symm (D.route b.val.1) (D.route o.val.1),
      Bool.add_eq_xor, Bool.zero_eq_false]
  by_cases hbo : b = o
  · subst b
    simp [anchoredCrossingParity, edgeCrossingBit, hindex.ne (Ne.symm hao),
      Bool.add_eq_xor, Bool.zero_eq_false]
  have hval (x y : {d : Dart G // d.vertex = v}) (h : x ≠ y) : x.val ≠ y.val :=
    fun eq => h (Subtype.ext eq)
  rw [anchoredCrossingParity, ite_eq_right (not_or_intro (hval a b hab)
    (not_or_intro (hval a o hao) (hval b o hbo)))]
  simp only [edgeCrossingBit, ite_eq_right (hindex.ne (Ne.symm hab)),
    ite_eq_right (hindex.ne (Ne.symm hao)), ite_eq_right (hindex.ne (Ne.symm hbo)),
    Route.intersectionParity_symm (D.route b.val.1) (D.route a.val.1)]

private theorem inclusive_compare {r : RotationSystem G} {v : ℕ}
    (rank : {d : Dart G // d.vertex = v} → ℕ) (o a b : {d : Dart G // d.vertex = v})
    (hcompare : rank a < rank b ↔
      decide (r.rotationDistance o.val a.val < r.rotationDistance o.val b.val) +
        D.anchoredCrossingParity o.val a.val b.val = true) :
    decide (rank b ≤ rank a) =
      decide (r.rotationDistance o.val b.val ≤ r.rotationDistance o.val a.val) +
        D.anchoredCrossingParity o.val a.val b.val := by
  have hlt : decide (rank a < rank b) =
      decide (r.rotationDistance o.val a.val < r.rotationDistance o.val b.val) +
        D.anchoredCrossingParity o.val a.val b.val :=
    Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans hcompare)
  simp only [← not_lt, decide_not, hlt]
  cases decide (r.rotationDistance o.val a.val < r.rotationDistance o.val b.val) <;>
    cases D.anchoredCrossingParity o.val a.val b.val <;> rfl

open Classical in
/-- For an enumeration whose comparisons are flipped by anchored crossing
parity, the original sector colors plus the incident crossing sums have the
new inclusive-prefix form. The offset at the vertex is independent of the dart. -/
private theorem exists_corrected_prefix_colors {r : RotationSystem G} {v : ℕ}
    (o : {d : Dart G // d.vertex = v})
    (rank : {d : Dart G // d.vertex = v} → ℕ)
    (hcompare : ∀ a b, rank a < rank b ↔
      decide (r.rotationDistance o.val a.val < r.rotationDistance o.val b.val) +
        D.anchoredCrossingParity o.val a.val b.val = true)
    (hindex : Function.Injective fun d : {d : Dart G // d.vertex = v} => d.val.1)
    (color weight : Dart G → Bool)
    (hsector : ∀ d, color d + color (r.rotate.symm d) = weight d)
    (heven : (∑ b : {d : Dart G // d.vertex = v}, weight b.val) = 0) :
    ∃ offset : Bool, ∀ a : {d : Dart G // d.vertex = v},
      color a.val + (∑ b : {d : Dart G // d.vertex = v},
        weight b.val * D.edgeCrossingBit a.val.1 b.val.1) =
      offset + ∑ b : {d : Dart G // d.vertex = v},
        if rank b ≤ rank a then weight b.val else 0 := by
  let anchorSum : Bool := ∑ b : {d : Dart G // d.vertex = v},
    weight b.val * D.edgeCrossingBit b.val.1 o.val.1
  refine ⟨color o.val + weight o.val + anchorSum, fun a => ?_⟩
  let old := ∑ b : {d : Dart G // d.vertex = v},
    if r.rotationDistance o.val b.val ≤ r.rotationDistance o.val a.val then weight b.val else 0
  let correction := ∑ b : {d : Dart G // d.vertex = v},
    weight b.val * D.edgeCrossingBit a.val.1 b.val.1
  have hstep (b : {d : Dart G // d.vertex = v}) :
      (if rank b ≤ rank a then weight b.val else 0) =
        (if r.rotationDistance o.val b.val ≤ r.rotationDistance o.val a.val then weight b.val
          else 0) +
        weight b.val * (D.edgeCrossingBit a.val.1 b.val.1 + D.edgeCrossingBit a.val.1 o.val.1 +
          D.edgeCrossingBit b.val.1 o.val.1) := by
    have ite_mul_decide (p : Prop) [Decidable p] :
        (if p then weight b.val else 0) = weight b.val * decide p := by
      by_cases hp : p <;> cases weight b.val <;> simp [hp] <;> rfl
    rw [ite_mul_decide, ite_mul_decide, D.inclusive_compare rank o a b (hcompare a b),
      D.anchoredCrossingParity_eq_edgeCrossingBit hindex, mul_add]
  have hsum : (∑ b : {d : Dart G // d.vertex = v},
      if rank b ≤ rank a then weight b.val else 0) = old + (correction + anchorSum) := by
    simp_rw [hstep, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, heven, zero_mul, add_zero]
    rfl
  rw [hsum, r.color_eq_prefix_of_sector color weight hsector o a]
  change (color o.val + weight o.val + old) + correction =
    (color o.val + weight o.val + anchorSum) + (old + (correction + anchorSum))
  calc
    _ = (color o.val + weight o.val + old) + correction +
        (anchorSum + anchorSum) := by rw [BooleanRing.add_self, add_zero]
    _ = _ := by abel

/-- Sum of the weighted crossings with the edges incident to the dart's vertex. -/
private noncomputable def incidentCrossingSum (weight : Dart G → Bool) (d : Dart G) : Bool :=
  ∑ b : {b : Dart G // b.vertex = d.vertex}, weight b.val * D.edgeCrossingBit d.1 b.val.1

open Classical in
/-- Adding the incident crossing sums to the dart colors transfers the sector
equations to the rotation defined by the corrected ranks. Even incidence
parity supplies the wraparound equation at each vertex. -/
private theorem color_add_rotate_of_crossingParity_rank {r : RotationSystem G}
    (rank : ∀ v, {d : Dart G // d.vertex = v} ≃
      Fin (Fintype.card {d : Dart G // d.vertex = v}))
    (horder : ∀ v, Nonempty {d : Dart G // d.vertex = v} →
      ∃ o : {d : Dart G // d.vertex = v}, ∀ a b, rank v a < rank v b ↔
        decide (r.rotationDistance o.val a.val < r.rotationDistance o.val b.val) +
          D.anchoredCrossingParity o.val a.val b.val = true)
    (hindex : ∀ v, Function.Injective fun d : {d : Dart G // d.vertex = v} => d.val.1)
    (color : Dart G → Bool) (x : Fin G.edges.length → Bool) (hx : G.VertexEven x)
    (hsector : ∀ d, color d + color (r.rotate.symm d) = x d.1)
    (d : Dart G) :
    let corrected := fun b : Dart G => color b + D.incidentCrossingSum (fun a => x a.1) b
    let next := (RotationSystem.ofFiberEquiv rank).rotate d
    corrected next + corrected d = x next.1 := by
  let weight : Dart G → Bool := fun d => x d.1
  let corrected : Dart G → Bool := fun d => color d + D.incidentCrossingSum weight d
  have hweight (v : ℕ) : (∑ b : {d : Dart G // d.vertex = v}, weight b.val) = 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun b : Dart G => b.vertex = v)
      (fun b => by simp) weight, Finset.sum_filter]
    exact hx v
  have hoffset (v : ℕ) : ∃ offset : Bool, ∀ a : {d : Dart G // d.vertex = v},
      corrected a.val = offset +
        ∑ b : {d : Dart G // d.vertex = v}, if rank v b ≤ rank v a then weight b.val else 0 := by
    by_cases hv : Nonempty {d : Dart G // d.vertex = v}
    · obtain ⟨o, ho⟩ := horder v hv
      obtain ⟨offset, hoffset⟩ := D.exists_corrected_prefix_colors o (fun a => (rank v a).val)
        ho (hindex v) color weight hsector (hweight v)
      refine ⟨offset, ?_⟩
      rintro ⟨a, rfl⟩
      exact hoffset ⟨a, rfl⟩
    · exact ⟨0, fun a => (hv ⟨a⟩).elim⟩
  choose offset hprefix using hoffset
  exact RotationSystem.color_add_rotate_of_prefix rank corrected weight offset hprefix hweight d

open Classical in
/-- In an independently even drawing without loops or parallel occurrences,
the two incident crossing sums recover the total off-diagonal crossing sum
along an edge. A nonzero term shares exactly one endpoint with the edge. -/
private theorem incidentCrossingSum_add_reverse
    (heven : D.EvenCrossings (fun _ => False))
    (haway : ∀ d : Dart G, d.reverse.vertex ≠ d.vertex)
    (hopposite : ∀ a b : Dart G, a.vertex = b.vertex → a.reverse.vertex = b.reverse.vertex →
      a = b)
    (x : Fin G.edges.length → Bool) (e : Fin G.edges.length) :
    D.incidentCrossingSum (fun a => x a.1) (e, false) +
      D.incidentCrossingSum (fun a => x a.1) (e, true) =
        ∑ f, x f * D.edgeCrossingBit e f := by
  let term (f : Fin G.edges.length) := x f * D.edgeCrossingBit e f
  let sharedEnd (f : Fin G.edges.length) (ports : Bool × Bool) :=
    Dart.vertex (G := G) (f, ports.2) = Dart.vertex (e, ports.1)
  have atEnd (t : Bool) :
      D.incidentCrossingSum (fun a => x a.1) (e, t) =
        ∑ f : Fin G.edges.length, ∑ s : Bool,
          if sharedEnd f (t, s) then term f else 0 := by
    unfold incidentCrossingSum
    rw [← Finset.sum_subtype
      (Finset.univ.filter fun d : Dart G => d.vertex = Dart.vertex (e, t))
      (fun d => by simp) (fun d => term d.1), Finset.sum_filter]
    exact Fintype.sum_prod_type _
  rw [atEnd false, atEnd true, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro f _
  calc
    _ = ∑ ports : Bool × Bool, if sharedEnd f ports then term f else 0 := by
      rw [Fintype.sum_prod_type,
        Fintype.sum_bool (fun t => ∑ s : Bool, if sharedEnd f (t, s) then term f else 0)]
      exact add_comm _ _
    _ = term f := by
      by_cases hfe : f = e
      · simp [term, edgeCrossingBit, hfe]
      have reverse_eq (g : Fin G.edges.length) {s t : Bool} (hne : s ≠ t) :
          Dart.reverse (G := G) (g, s) = (g, t) := by
        cases s <;> cases t <;> simp_all [Dart.reverse]
      have hterm_unique {p q : Bool × Bool} (hp : sharedEnd f p) (hq : sharedEnd f q) : p = q := by
        change Dart.vertex (f, p.2) = Dart.vertex (e, p.1) at hp
        change Dart.vertex (f, q.2) = Dart.vertex (e, q.1) at hq
        by_cases hleft : p.1 = q.1
        · have hright : p.2 = q.2 := by
            by_contra hdiff
            apply haway (f, q.2)
            rw [reverse_eq f (Ne.symm hdiff)]
            exact hp.trans (by simpa only [← hleft] using hq.symm)
          exact Prod.ext hleft hright
        · have hright : p.2 ≠ q.2 := by
            intro hsame
            apply haway (e, p.1)
            rw [reverse_eq e hleft]
            exact hq.symm.trans (by simpa only [hsame] using hp)
          exact (hfe (congrArg Prod.fst (hopposite (f, p.2) (e, p.1) hp
            (by rw [reverse_eq e hleft, reverse_eq f hright]; exact hq)))).elim
      by_cases hshared : ∃ p, sharedEnd f p
      · obtain ⟨p, hp⟩ := hshared
        rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p), ite_eq_left hp]
        intro q _ hqp
        exact ite_eq_right (fun hq => hqp (hterm_unique hq hp))
      · have hi : ∀ s t : Bool, Dart.vertex (G := G) (f, s) ≠ Dart.vertex (e, t) :=
          fun s t h => hshared ⟨(t, s), h⟩
        simp [fun p => not_exists.mp hshared p, term, edgeCrossingBit, hfe,
          heven f e hfe (.inl hi), ← Bool.zero_eq_false]

open Classical in
/-- A regular, independently even drawing of a finite 3-connected graph with
simple routes, without loops or parallel occurrences, yields a genus-zero rotation.
The construction orders the darts by anchored crossing parity and corrects the
colors of each vertex-even edge selection in that order. At marked vertices,
where incident edge pairs also cross evenly, it preserves every successor. -/
theorem HasRegularContacts.exists_numericalGenusZero_of_isVertexConnected
    {D : PolygonalDrawing G} (hreg : D.HasRegularContacts)
    {r : RotationSystem G} (hR : D.Realizes r)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {marked : ℕ → Prop} (heven : D.EvenCrossings marked)
    (hconn : G.induced.IsVertexConnected 3)
    (hopposite : ∀ v, Function.Injective fun d : {d : Dart G // d.vertex = v} =>
      d.val.reverse.vertex) :
    ∃ r' : RotationSystem G, r'.NumericalGenusZero ∧
      ∀ d : Dart G, marked d.vertex → r'.rotate d = r.rotate d := by
  have hindependent : D.EvenCrossings (fun _ => False) := by
    intro e f hne h
    rcases h with hind | ⟨_, _, _, hfalse⟩
    · exact heven e f hne (.inl hind)
    · exact hfalse.elim
  have hindex (v : ℕ) := Dart.edge_injective_on_vertex (v := v) fun d _ => hreg.reverse_vertex_ne d
  have hsame (a b : Dart G) (hv : a.vertex = b.vertex)
      (hr : a.reverse.vertex = b.reverse.vertex) : a = b := by
    have eq : (⟨a, hv⟩ : {d : Dart G // d.vertex = b.vertex}) = ⟨b, rfl⟩ :=
      hopposite b.vertex hr
    exact congrArg Subtype.val eq
  have chooseRank (v : ℕ) :
      ∃ rank : {d : Dart G // d.vertex = v} ≃ Fin (Fintype.card {d : Dart G // d.vertex = v}),
        Nonempty {d : Dart G // d.vertex = v} →
          ∃ o : {d : Dart G // d.vertex = v}, ∀ a b, rank a < rank b ↔
            decide (r.rotationDistance o.val a.val < r.rotationDistance o.val b.val) +
              D.anchoredCrossingParity o.val a.val b.val = true := by
    by_cases hv : Nonempty {d : Dart G // d.vertex = v}
    · let o := Classical.choice hv
      obtain ⟨rank, hcompare⟩ := D.exists_crossingParity_rank_of_isVertexConnected hR hreg
        hsimple hvertices (RotationSystem.vertex_mem hG) hindependent hconn (hopposite v) o
      exact ⟨rank, fun _ => ⟨o, hcompare⟩⟩
    · exact ⟨Fintype.equivFin _, fun hempty => (hv hempty).elim⟩
  choose rank horder using chooseRank
  let r' := RotationSystem.ofFiberEquiv rank
  refine ⟨r', r'.numericalGenusZero_of_vertexEven_faceBoundary hG fun x hx => ?_, ?_⟩
  swap
  · intro a ha
    let u : {d : Dart G // d.vertex = a.vertex} := ⟨a, rfl⟩
    obtain ⟨o, ho⟩ := horder a.vertex ⟨u⟩
    have parity_zero (p q : {d : Dart G // d.vertex = a.vertex}) (hne : p.val ≠ q.val) :
        (D.route p.val.1).intersectionParity (D.route q.val.1) = false :=
      heven p.val.1 q.val.1
        ((hindex a.vertex).ne fun eq => hne (congrArg Subtype.val eq))
        (.inr ⟨p.val.2, q.val.2, p.property.trans q.property.symm, p.property.symm ▸ ha⟩)
    have order_same (p q : {d : Dart G // d.vertex = a.vertex}) :
        rank a.vertex p < rank a.vertex q ↔
          r.rotationDistance o.val p.val < r.rotationDistance o.val q.val := by
      have hzero : D.anchoredCrossingParity o.val p.val q.val = false := by
        rw [anchoredCrossingParity]
        split
        · rfl
        · rename_i h
          obtain ⟨hpq, hpo, hqo⟩ := (not_or.mp h).imp_right not_or.mp
          simp only [parity_zero p q hpq, parity_zero o p (Ne.symm hpo),
            parity_zero o q (Ne.symm hqo), Bool.add_eq_xor, Bool.false_xor]
      rw [ho p q, hzero, ← Bool.zero_eq_false, add_zero, decide_eq_true_eq]
    symm
    apply r.rotate_eq_of_same_incident_intervals r' a
    intro b c hab hbc hneab hnebc hneac
    let v : {d : Dart G // d.vertex = a.vertex} := ⟨b, hab.symm⟩
    let w : {d : Dart G // d.vertex = a.vertex} := ⟨c, (hab.trans hbc).symm⟩
    change b ∈ r.rotationInterval a c ↔
      b ∈ (RotationSystem.ofFiberEquiv rank).rotationInterval a c
    rw [r.mem_rotationInterval_iff_ranks o.val a b c o.property
      (o.property.trans hab) (o.property.trans (hab.trans hbc)) hneab hnebc hneac,
      RotationSystem.mem_rotationInterval_ofFiberEquiv_iff rank a.vertex u v w
        (fun h => hneab (congrArg Subtype.val h))
        (fun h => hnebc (congrArg Subtype.val h))
        (fun h => hneac (congrArg Subtype.val h))]
    simp only [order_same, u, v, w]
  obtain ⟨color, hroute, hsector⟩ := hreg.exists_dart_colors hsimple hR hG x hx
  let corrected (d : Dart G) := color d + D.incidentCrossingSum (fun b => x b.1) d
  apply r'.exists_faceColors_of_route_and_sector_colors x corrected
  · intro e
    have hsum : (∑ f, (if f = e then 0 else x f) *
        (D.route f).intersectionParity (D.route e)) = ∑ f, x f * D.edgeCrossingBit e f := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases h : f = e <;> simp [edgeCrossingBit, h]
    calc
      _ = (color (e, false) + color (e, true)) +
          (D.incidentCrossingSum (fun b => x b.1) (e, false) +
            D.incidentCrossingSum (fun b => x b.1) (e, true)) := by
        dsimp only [corrected]
        abel
      _ = x e := by
        rw [hroute, hsum,
          D.incidentCrossingSum_add_reverse hindependent hreg.reverse_vertex_ne hsame,
          add_assoc, BooleanRing.add_self, add_zero]
  · intro d
    have h := D.color_add_rotate_of_crossingParity_rank rank horder hindex color x hx
      hsector (r'.rotate.symm d)
    simpa only [r', Equiv.apply_symm_apply] using h

end Cslib.Complexity.Graph.PolygonalDrawing
