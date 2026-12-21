/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Numbering
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.OriginalFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import CslibFrontier.Foundations.Topology.RelativeComponents
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Finite embeddings of stars capped by circles

A finite star of proper arms from a circle's center can be completed to an
embedded graph by subdividing the circle at the arm endpoints.
`IsEmbedding.exists_finite_local_components` uses this cap to bound the number
of local complement components that meet a smaller concentric ball.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Metric Set
open Cslib.ForMathlib.IsOpen (joinedIn_iff_connectedComponentIn_eq)

private theorem exists_circle_breakpoints {ι : Type*} [Finite ι]
    {c : ℂ} {r : ℝ} (hr : 0 < r) (x : ι → ℂ) (hx : ∀ d, x d ∈ sphere c r) :
    ∃ (n : ℕ) (_ : 0 < n) (θ : Fin (n + 1) → ℝ),
      StrictMono θ ∧ θ 0 = 0 ∧ θ (Fin.last n) = 2 * Real.pi ∧
      ∀ d, ∃ i : Fin n, circleMap c r (θ i.castSucc) = x d := by
  classical
  let := Fintype.ofFinite ι
  have hlift (d : ι) : ∃ a ∈ Ioc (0 : ℝ) (2 * Real.pi), circleMap c r a = x d := by
    have h := hx d
    rwa [← abs_of_pos hr, ← image_circleMap_Ioc] at h
  choose α hα hαeval using hlift
  let A := insert 0 (insert (2 * Real.pi) (Finset.univ.image α))
  have ha₀ : 0 ∈ A := Finset.mem_insert_self _ _
  have ha₁ : 2 * Real.pi ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hcard : 0 < A.card := Finset.card_pos.mpr ⟨0, ha₀⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard.ne'
  let θ : Fin (n + 1) ↪o ℝ := A.orderEmbOfFin hn
  have hA {a : ℝ} (h : a ∈ A) : a ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨le_rfl, Real.two_pi_pos.le⟩
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨Real.two_pi_pos.le, le_rfl⟩
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
    exact ⟨(hα d).1.le, (hα d).2⟩
  have hrange : range θ = A := Finset.range_orderEmbOfFin A hn
  have hθ₀ : θ 0 = 0 := by
    change A.orderEmbOfFin hn ⟨0, n.succ_pos⟩ = 0
    rw [Finset.orderEmbOfFin_zero hn n.succ_pos]
    exact le_antisymm (Finset.min'_le _ _ ha₀) (hA (Finset.min'_mem _ _)).1
  have hθ₁ : θ (Fin.last n) = 2 * Real.pi := by
    change A.orderEmbOfFin hn ⟨n + 1 - 1, _⟩ = 2 * Real.pi
    rw [Finset.orderEmbOfFin_last hn n.succ_pos]
    exact le_antisymm (hA (Finset.max'_mem _ _)).2 (Finset.le_max' _ _ ha₁)
  have hn₀ : 0 < n := by
    by_contra! h
    have he : Fin.last n = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
    exact Real.two_pi_pos.ne' (hθ₁.symm.trans ((congrArg θ he).trans hθ₀))
  refine ⟨n, hn₀, θ, θ.strictMono, hθ₀, hθ₁, fun d => ?_⟩
  have hm : α d ∈ range θ := by
    rw [hrange]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨d, Finset.mem_univ _, rfl⟩))
  obtain ⟨i, hi⟩ := hm
  by_cases h : i.val < n
  · exact ⟨⟨i.val, h⟩, (congrArg (circleMap c r) hi).trans (hαeval d)⟩
  · have he : i = Fin.last n := Fin.ext (by change i.val = n; have := i.isLt; omega)
    refine ⟨⟨0, hn₀⟩, ?_⟩
    have h0 : (⟨0, hn₀⟩ : Fin n).castSucc = 0 := rfl
    rw [h0, hθ₀, ← periodic_circleMap c r 0, zero_add, ← hθ₁, ← he, hi, hαeval]

private theorem mem_consecutive_interval {n : ℕ} (hn : 0 < n) {θ : Fin (n + 1) → ℝ}
    (hθ : Monotone θ) {a : ℝ} (ha : a ∈ Icc (θ 0) (θ (Fin.last n))) :
    ∃ i : Fin n, a ∈ Icc (θ i.castSucc) (θ i.succ) := by
  by_cases h0 : a ≤ θ 0
  · exact ⟨⟨0, hn⟩, ha.1, h0.trans (hθ (Fin.zero_le _))⟩
  · obtain ⟨k, -, hkn, hk0, hk1⟩ := Nat.exists_not_and_succ
      (P := fun k => ∃ hk : k < n + 1, a ≤ θ ⟨k, hk⟩)
      (Nat.zero_le n) (fun ⟨_, h⟩ => h0 h) ⟨Nat.lt_succ_self n, ha.2⟩
    exact ⟨⟨k, hkn⟩, (not_le.mp fun h => hk0 ⟨Nat.lt_succ_of_lt hkn, h⟩).le, hk1.2⟩

private theorem exists_circle_subdivision {ι : Type*} [Finite ι] {c : ℂ} {r : ℝ}
    (hr : 0 < r) (x : ι → ℂ) (hs : ∀ d, x d ∈ sphere c r) :
    ∃ (n : ℕ) (_ : 0 < n) (point : Fin n → ℂ) (next : Fin n → Fin n)
      (rim : ∀ i, Path (point i) (point (next i))),
      Function.Injective point ∧ (∀ d, ∃ i, point i = x d) ∧
      (⋃ i, range (rim i)) = sphere c r ∧
      (∀ i, InjOn (rim i) (Ioo 0 1)) ∧
      (∀ i k t, t ∈ Ioo 0 1 → rim i t ≠ point k) ∧
      (∀ i k, i ≠ k → ∀ t u, t ∈ Ioo 0 1 → u ∈ Ioo 0 1 → rim i t ≠ rim k u) := by
  classical
  obtain ⟨n, hn, θ, hθ, hθ₀, hθ₁, hx⟩ := exists_circle_breakpoints hr x hs
  let point (i : Fin n) := circleMap c r (θ i.castSucc)
  let next (i : Fin n) := if h : i.val + 1 < n then (⟨i.val + 1, h⟩ : Fin n) else ⟨0, hn⟩
  have hθmem (i : Fin (n + 1)) : θ i ∈ Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨hθ₀ ▸ hθ.monotone (Fin.zero_le i), hθ₁ ▸ hθ.monotone (Fin.le_last i)⟩
  have hpoint (i : Fin n) : θ i.castSucc ∈ Ico 0 (2 * Real.pi) :=
    ⟨(hθmem _).1, (hθ (show i.castSucc < Fin.last n from i.isLt)).trans_eq hθ₁⟩
  have hcirc : InjOn (circleMap c r) (Ico 0 (2 * Real.pi)) :=
    injOn_circleMap_of_abs_sub_le' hr.ne' (by rw [sub_zero])
  have hnext (i : Fin n) : circleMap c r (θ i.succ) = point (next i) := by
    by_cases h : i.val + 1 < n
    · simp only [next, dite_eq_left h, point]
      rfl
    · have hev : i.succ = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
      have hz : (⟨0, hn⟩ : Fin n).castSucc = 0 := rfl
      simp only [next, dite_eq_right h, point, hz, hev, hθ₁, hθ₀]
      exact (zero_add (2 * Real.pi) ▸ periodic_circleMap c r 0)
  let time (i : Fin n) : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (θ i.castSucc) (θ i.succ)
  have hstep (i : Fin n) : θ i.castSucc < θ i.succ := hθ Fin.castSucc_lt_succ
  have htime (i : Fin n) : StrictMono (time i : ℝ → ℝ) := fun _ _ h =>
    (lineMap_lt_lineMap_iff_of_lt' (hstep i)).mpr h
  have ht₀ (i : Fin n) : time i 0 = θ i.castSucc := AffineMap.lineMap_apply_zero _ _
  have ht₁ (i : Fin n) : time i 1 = θ i.succ := AffineMap.lineMap_apply_one _ _
  have htime_in (i : Fin n) {t : unitInterval} (ht : t ∈ Ioo 0 1) :
      time i t ∈ Ioo (θ i.castSucc) (θ i.succ) :=
    ⟨(ht₀ i).symm.trans_lt (htime i (show (0 : ℝ) < t from ht.1)),
      (htime i (show (t : ℝ) < 1 from ht.2)).trans_eq (ht₁ i)⟩
  have htime_half (i : Fin n) {t : unitInterval} (ht : t ∈ Ioo 0 1) :
      time i t ∈ Ico 0 (2 * Real.pi) :=
    ⟨(hθmem _).1.trans (htime_in i ht).1.le, (htime_in i ht).2.trans_le (hθmem _).2⟩
  let rim (i : Fin n) : Path (point i) (point (next i)) := {
    toFun := fun t => circleMap c r (time i t)
    continuous_toFun := by
      dsimp [circleMap]
      fun_prop
    source' := by change circleMap c r (time i 0) = point i; rw [ht₀]
    target' := by change circleMap c r (time i 1) = point (next i); rw [ht₁, hnext] }
  have hgap {i k : Fin n} (hle : i < k) : θ i.succ ≤ θ k.castSucc :=
    hθ.monotone (show i.succ ≤ k.castSucc from hle)
  have hvertices : Function.Injective point := by
    intro i k h
    have he := hθ.injective (hcirc (hpoint i) (hpoint k) h)
    exact Fin.castSucc_injective _ he
  have hnovertex (i k : Fin n) (t : unitInterval) (ht : t ∈ Ioo 0 1) :
      rim i t ≠ point k := by
    intro he
    have h := hcirc (htime_half i ht) (hpoint k) he
    rcases lt_or_ge i k with hlt | hle
    · exact ((htime_in i ht).2.trans_le (hgap hlt)).ne h
    · exact ((hθ.monotone (show k.castSucc ≤ i.castSucc from hle)).trans_lt
        (htime_in i ht).1).ne' h
  have hrim_disj {i k : Fin n} (hik : i < k) {t u : unitInterval}
      (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) : rim i t ≠ rim k u := by
    intro h
    have he := hcirc (htime_half i ht) (htime_half k hu) h
    exact ((htime_in i ht).2.trans_le (hgap hik) |>.trans (htime_in k hu).1).ne he
  have hsimple (i : Fin n) : InjOn (rim i) (Ioo 0 1) := by
    intro t ht u hu h
    exact Subtype.ext ((htime i).injective (hcirc (htime_half i ht) (htime_half i hu) h))
  refine ⟨n, hn, point, next, rim, hvertices, hx, ?_, hsimple, hnovertex, ?_⟩
  · refine subset_antisymm ?_ ?_
    · rintro z hz
      obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hz
      exact circleMap_mem_sphere c hr.le (time i t)
    · intro z hz
      rw [← abs_of_pos hr, ← image_circleMap_Ioc] at hz
      obtain ⟨a, ha, rfl⟩ := hz
      have ha' : a ∈ Icc (θ 0) (θ (Fin.last n)) := by
        rw [hθ₀, hθ₁]
        exact Ioc_subset_Icc_self ha
      obtain ⟨i, hi⟩ := mem_consecutive_interval hn hθ.monotone ha'
      rw [← segment_eq_Icc (hstep i).le, segment_eq_image_lineMap] at hi
      obtain ⟨t, ht, he⟩ := hi
      exact mem_iUnion.mpr ⟨i, ⟨t, ht⟩, congrArg (circleMap c r) he⟩
  · intro i k hne t u ht hu
    rcases lt_or_gt_of_ne hne with hik | hki
    · exact hrim_disj hik ht hu
    · exact fun he => hrim_disj hki hu ht he.symm

/-- A star of finitely many proper, disjoint arms inside a disk and the boundary
circle together form a finite embedded graph. Boundary vertices include every
arm endpoint. This construction also works with no arms or with one arm. -/
private theorem exists_embedding_of_capped_star {ι : Type*} [Finite ι] {c : ℂ} {r : ℝ}
    (hr : 0 < r) (x : ι → ℂ) (p : ∀ d, Path c (x d))
    (hs : ∀ d, x d ∈ sphere c r) (hi : ∀ d, Function.Injective (p d))
    (hinside : ∀ d (t : unitInterval), t ≠ 1 → p d t ∈ ball c r)
    (hmeet : ∀ d e, d ≠ e → ∀ t u, p d t = p e u → p d t = c) :
    ∃ G : Graph, ∃ D : ContinuousDrawing G, D.IsEmbedding ∧
      (∀ v ∈ G.incidenceVertices, v ∈ G.vertices) ∧ G.edges ≠ [] ∧
      D.support = insert c (⋃ d, range (p d)) ∪ sphere c r := by
  classical
  obtain ⟨n, hn, point, next, rim, hpoint, hx, hcover, hrim_simple, hnovertex, hrim_disj⟩ :=
    exists_circle_subdivision hr x hs
  choose j hj using hx
  have hrim (i : Fin n) (t : unitInterval) : rim i t ∈ sphere c r := by
    rw [← hcover]
    exact mem_iUnion.mpr ⟨i, mem_range_self t⟩
  have hcp (i : Fin n) : point i ∈ sphere c r := (rim i).source ▸ hrim i 0
  have hseparate {a : ℂ} (ha : a ∈ ball c r) (hs : a ∈ sphere c r) : False :=
    (mem_ball.mp ha).ne (mem_sphere.mp hs)
  let vertex : Unit ⊕ Fin n → ℂ := Sum.elim (fun _ => c) point
  let ends : ι ⊕ Fin n → Bool → Unit ⊕ Fin n :=
    Sum.elim (fun d b => if b then .inr (j d) else .inl ())
      (fun i b => .inr (if b then next i else i))
  let route (e : ι ⊕ Fin n) : Path (vertex (ends e false)) (vertex (ends e true)) :=
    match e with
    | .inl d => (p d).cast rfl (hj d)
    | .inr i => rim i
  have hvinj : Function.Injective vertex :=
    Function.Injective.sumElim (fun _ _ _ => Subsingleton.elim _ _) hpoint
      (fun _ i he => hseparate (mem_ball_self hr) (he.symm ▸ hcp i))
  have hsimple (e : ι ⊕ Fin n) : InjOn (route e) (Ioo 0 1) := by
    rcases e with d | i
    · exact (hi d).injOn
    · exact hrim_simple i
  have hvertex (e : ι ⊕ Fin n) (t : unitInterval) (ht : t ∈ Ioo 0 1) (v : Unit ⊕ Fin n) :
      route e t ≠ vertex v := by
    rcases e with d | i <;> rcases v with v | k
    · exact fun h => ht.1.ne' (hi d (h.trans (p d).source.symm))
    · exact fun h => hseparate (hinside d t ht.2.ne) (h.symm ▸ hcp k)
    · exact fun (h : rim i t = c) => hseparate (mem_ball_self hr) (h ▸ hrim i t)
    · exact hnovertex i k t ht
  have hedge (e f : ι ⊕ Fin n) (hef : e ≠ f) (t u : unitInterval)
      (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1) : route e t ≠ route f u := by
    rcases e with d | i <;> rcases f with e | k
    · exact fun he => ht.1.ne' (hi d ((hmeet d e (fun h => hef (congrArg Sum.inl h)) t u he).trans
        (p d).source.symm))
    · exact fun he => hseparate (hinside d t ht.2.ne) (he.symm ▸ hrim k u)
    · exact fun he => hseparate (hinside e u hu.2.ne) (he ▸ hrim i t)
    · exact hrim_disj i k (fun h => hef (congrArg Sum.inr h)) t u ht hu
  obtain ⟨G, D, _, ei, hD, hdecl, _, _, _, _, hsupport⟩ :=
    exists_numbered_embedding vertex ends route hvinj hsimple hvertex hedge
  have hlen : G.edges.length = Nat.card (ι ⊕ Fin n) := by
    simpa only [Nat.card_fin] using (Nat.card_congr ei).symm
  have hE : G.edges ≠ [] := by
    intro h
    have : Nonempty (ι ⊕ Fin n) := ⟨.inr ⟨0, hn⟩⟩
    exact (Nat.card_pos (α := ι ⊕ Fin n)).ne' (hlen.symm.trans (congrArg List.length h))
  refine ⟨G, D, hD, hdecl, hE, hsupport.trans ?_⟩
  rw [iUnion_sum]
  change range vertex ∪ ((⋃ d, range (p d)) ∪ ⋃ i, range (rim i)) = _
  rw [hcover, ← union_assoc]
  apply subset_antisymm
  · rintro z ((⟨v | i, rfl⟩ | hz) | hz)
    · exact Or.inl (mem_insert _ _)
    · exact Or.inr (hcp i)
    · exact Or.inl (mem_insert_of_mem _ hz)
    · exact Or.inr hz
  · rintro z ((rfl | hz) | hz)
    · exact Or.inl (Or.inl ⟨.inl (), rfl⟩)
    · exact Or.inl (Or.inr hz)
    · exact Or.inr hz

/-- In a sufficiently small ball about an embedded vertex, only finitely many
components of the drawing complement meet a suitably smaller concentric ball.
Finiteness follows by enclosing the cropped incident arms with the outer circle. -/
theorem IsEmbedding.exists_finite_local_components {G : Graph} {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {v : ℕ} (hv : v ∈ G.vertices) :
    ∃ R > (0 : ℝ), ∀ r ∈ Ioc 0 R, ∃ δ ∈ Ioc 0 r,
      Finite {C : Set ℂ | ∃ z ∈ ball (D.vertex v) δ \ D.support,
        connectedComponentIn (ball (D.vertex v) r \ D.support) z = C} := by
  obtain ⟨R, hR, hcrop⟩ := h.exists_cropped_vertex_star hG hv
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨δ, x, p, hδ, hs, hinj, hinside, hmeet, hjoin⟩ := hcrop r hr
  obtain ⟨H, Q, hQ, hH, hE, hsupport⟩ :=
    exists_embedding_of_capped_star hr.1 x p hs hinj hinside hmeet
  obtain ⟨_, _, face, _, _, _, _, _, _, hsurj, _, _, _, _⟩ :=
    hQ.exists_face_map_complement hH hE zero_lt_one (ι := Fin 0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  let Comp := {C : Set ℂ | ∃ z ∉ Q.support, connectedComponentIn Q.supportᶜ z = C}
  have : Finite Comp := Finite.of_surjective face hsurj
  let U := ball (D.vertex v) r \ D.support
  let Local := {C : Set ℂ | ∃ z ∈ ball (D.vertex v) δ \ D.support,
    connectedComponentIn U z = C}
  choose rep hrep hcomp using fun C : Local => C.property
  have horiginal (C : Local) : rep C ∈ U :=
    ⟨ball_subset_ball hδ.2 (hrep C).1, (hrep C).2⟩
  have hf (C C' : Local) : JoinedIn U (rep C) (rep C') ↔
      JoinedIn Q.supportᶜ (rep C) (rep C') := by
    rw [hsupport]
    exact (hjoin _ (hrep C).1 _ (hrep C').1).trans
      (joinedIn_ball_sdiff_iff_compl_union_sphere (horiginal C).1)
  have hrepQ (C : Local) : rep C ∉ Q.support :=
    ((hf C C).mp (.refl (horiginal C))).source_mem
  let f (C : Local) : Comp := ⟨_, rep C, hrepQ C, rfl⟩
  refine ⟨δ, hδ, Finite.of_injective f fun C C' he => ?_⟩
  have hj := (joinedIn_iff_connectedComponentIn_eq Q.isCompact_support.isClosed.isOpen_compl
    (hrepQ C) (hrepQ C')).mpr (congrArg Subtype.val he)
  exact Subtype.ext ((hcomp C).symm.trans
    ((Cslib.ForMathlib.JoinedIn.connectedComponentIn_eq ((hf C C').mpr hj)).trans (hcomp C')))

end Cslib.Complexity.Graph.ContinuousDrawing
