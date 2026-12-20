/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceStar
public import Mathlib.Topology.Homeomorph.Defs
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.GetD

/-!
# The actual frozen part of the reference drawing

Only stored frozen segments are retained, in their existing occurrence order. All subdivision
vertices remain declared, including unused leaves and isolated original centers. The retained
routes are literal routes of the reference drawing, with the same endpoint tags and germs.

Different center blocks have disjoint real-coordinate intervals. At one center, a contact
away from the center would identify two positive outgoing rays, contradicting the internally
proved fixed-word direction injectivity. Thus the frozen part is a genuine embedding although
the full reference drawing intentionally has crossings.

This concrete embedding supplies no ambient placement or isotopy, generic-position
regularization, move parity, Hanani–Tutte or query-completeness theorem; the unfinished
recognition and source-model objective is tracked in
[#3091](https://github.com/cslib-community/cslib-frontier/issues/3091).

## Main definitions

* `Cslib.Complexity.Graph.RotationRecognition.frozenReferenceDrawing`: literal retained routes
  on the existing spanning frozen graph. `frozenReferenceDrawing_vertex` gives its coordinates.
* `Cslib.Complexity.Graph.RotationRecognition.frozenReferenceDart`: the retained indexed end
  selected by a literal stored word. `frozenReferenceDart_endpoints` specifies its tag
  and neighbors.

## Main results

* `Cslib.Complexity.Graph.RotationRecognition.referenceDrawing_frozen_edge_contacts`: actual
  flagged indexed routes meet only at common original endpoints.
* `Cslib.Complexity.Graph.RotationRecognition.frozenReferenceDrawing_isEmbedding`: the
  actual frozen restriction is a genuine embedding with all frame vertices retained.

## Retained-end interface

* `Cslib.Complexity.Graph.RotationRecognition.frozenReferenceDrawing_germ_frozenReferenceDart`:
  retaining an original fixed end preserves its actual outgoing germ.
* `Cslib.Complexity.Graph.RotationRecognition.frozenReferenceDrawing_fixedWord_clockwise_iff`:
  the retained fixed ends have their literal prescribed clockwise order.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Polygonal
open scoped BigOperators

private abbrev centerBlock (I : FixedRotationInput) (v : ℕ) : List ℕ :=
  v :: ((fixedWord I v).reverse.map fun d => I.graph.vertices.length + d)

private theorem centerBlocks_pairwise {I : FixedRotationInput} (hI : Valid I) :
    (centerBlocks I).Pairwise
      (fun x y => (referenceOrder I).idxOf x < (referenceOrder I).idxOf y) :=
  (List.pairwise_append.mp (show (referenceOrder I).Pairwise _ from
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      have hn := (referenceOrder_enumerates hI).1
      simpa only [hn.idxOf_getElem i hi, hn.idxOf_getElem j hj] using hij)).1

private theorem centerBlocks_separated {I : FixedRotationInput} (hI : Valid I) {u v x y : ℕ}
    (hu : u < I.graph.vertices.length) (hv : v < I.graph.vertices.length) (huv : u < v)
    (hx : x ∈ centerBlock I u) (hy : y ∈ centerBlock I v) :
    (referenceOrder I).idxOf x < (referenceOrder I).idxOf y :=
  ((List.pairwise_flatMap.mp (centerBlocks_pairwise hI)).2.rel_getElem_of_lt
    (List.length_range.symm ▸ hu) (List.length_range.symm ▸ hv) huv)
    x (by simpa only [List.getElem_range] using hx) y (by simpa only [List.getElem_range] using hy)

private theorem fixed_end_word {I : FixedRotationInput} (hI : Valid I) (d : Dart I.graph)
    (hd : (I.orders.getD d.vertex none).isSome = true) :
    ∃ word, I.orders.getD d.vertex none = some word ∧ d.index ∈ word := by
  obtain ⟨word, hw⟩ := Option.isSome_iff_exists.mp hd
  exact ⟨word, hw, ((hI.2.2.2 d.vertex word hw).2 d.index).mpr (index_mem_fiber d)⟩

private theorem fixed_end_reference_spec {I : FixedRotationInput} (hI : Valid I)
    (d : Dart I.graph) (hd : (I.orders.getD d.vertex none).isSome = true) :
    d.vertex < I.graph.vertices.length ∧
      I.graph.vertices.length + d.index ∈ centerBlock I d.vertex ∧
      (referenceOrder I).idxOf d.vertex <
        (referenceOrder I).idxOf (I.graph.vertices.length + d.index) := by
  obtain ⟨word, hw, hm⟩ := fixed_end_word hI d hd
  have hv : d.vertex < I.graph.vertices.length :=
    by_contra fun hn => Option.some_ne_none word
      (hw.symm.trans (List.getD_eq_default _ _ (hI.2.2.1 ▸ not_lt.mp hn)))
  have hleaf : I.graph.vertices.length + d.index ∈
      (fixedWord I d.vertex).reverse.map (I.graph.vertices.length + ·) :=
    List.mem_map.mpr ⟨d.index, List.mem_reverse.mpr
      (by simpa only [fixedWord, hw, Option.getD_some] using hm), rfl⟩
  exact ⟨hv, List.mem_cons_of_mem _ hleaf,
    (List.pairwise_cons.mp ((List.pairwise_flatMap.mp (centerBlocks_pairwise hI)).1 _
      (List.mem_range.mpr hv))).1 _ hleaf⟩

private theorem eval_from_original_end (I : FixedRotationInput) (d : Dart I.graph)
    (i : Fin ((referenceDrawing I).route (subdivisionDart I d).1).segments) (t : ℝ) :
    ((referenceDrawing I).route (subdivisionDart I d).1).eval i t =
      (referenceDrawing I).vertex d.vertex + Route.endTime d.2 t •
        (referenceDrawing I).germ (subdivisionDart I d) := by
  let p := (referenceDrawing I).route (subdivisionDart I d).1
  have h := p.eval_near_end d.2 (Route.endTime d.2 t)
  rw [show Route.endTime d.2 (Route.endTime d.2 t) = t by cases d.2 <;> simp [Route.endTime],
    (referenceDrawing I).endpoint_eq] at h
  rw [Subsingleton.elim (α := Fin 1) i (p.endSegment d.2), h,
    show Dart.vertex ((subdivisionDart I d).1, d.2) = d.vertex from
      (subdivisionDart_endpoints I d).1]
  rfl

private theorem at_original_end_of_outgoing_zero (I : FixedRotationInput) (d : Dart I.graph)
    (i : Fin ((referenceDrawing I).route (subdivisionDart I d).1).segments) {t : ℝ}
    (ht : Route.endTime d.2 t = 0) :
    ((referenceDrawing I).route (subdivisionDart I d).1).AtEnd i t d.2 :=
  (Route.atEnd_line_iff _ _ i t d.2).mpr (by
    cases hb : d.2 <;>
      simp only [Route.endTime, hb, Bool.false_eq_true, ↓reduceIte] at ht ⊢ <;>
      linarith)

/-- Every original center has a right bound strictly beyond its whole frozen star.
The bounds leave a positive gap before the next center, even when either center is
isolated. The support condition includes both orientations and all segment parameters. -/
theorem exists_frozen_reference_strips {I : FixedRotationInput} (hI : Valid I) :
    ∃ right : ℕ → ℝ,
      (∀ v ∈ I.graph.vertices, (referencePoint I v).re < right v) ∧
      (∀ u ∈ I.graph.vertices, ∀ v ∈ I.graph.vertices, u < v →
        right u + 1 / 4 < (referencePoint I v).re) ∧
      ∀ d : Dart I.graph, (I.orders.getD d.vertex none).isSome →
        ∀ z ∈ ((referenceDrawing I).route (subdivisionDart I d).1).support,
          z.re ∈ Set.Ico (referencePoint I d.vertex).re (right d.vertex) := by
  let right (v : ℕ) : ℝ := if v + 1 < I.graph.vertices.length then
    (referencePoint I (v + 1)).re - 1 / 2 else (referenceOrder I).length
  have hname {v : ℕ} (hv : v ∈ I.graph.vertices) : v < I.graph.vertices.length :=
    List.mem_range.mp (hI.1 ▸ hv)
  have hbound {v x : ℕ} (hv : v < I.graph.vertices.length) (hx : x ∈ centerBlock I v) :
      (referencePoint I x).re < right v := by
    simp only [right, referencePoint, parabolaPoint]
    split_ifs with hn
    · cast_linarith only
        [centerBlocks_separated hI hv hn (Nat.lt_succ_self v) hx List.mem_cons_self]
    · exact Nat.cast_lt.mpr (List.idxOf_lt_length_of_mem
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_range.mpr hv, hx⟩)))
  refine ⟨right, fun _ hv => hbound (hname hv) List.mem_cons_self,
    fun u _ v hv huv => ?_, fun d hd z hz => ?_⟩
  · have hn := (Nat.succ_le_of_lt huv).trans_lt (hname hv)
    simp only [right, ite_eq_left hn, referencePoint, parabolaPoint]
    cast_linarith only [(eq_or_lt_of_le (Nat.succ_le_of_lt huv)).elim (· ▸ le_rfl) fun h =>
      (centerBlocks_separated hI hn (hname hv) h List.mem_cons_self List.mem_cons_self).le]
  · obtain ⟨i, t, ht, rfl⟩ := (Route.mem_support_iff _ _).mp hz
    obtain ⟨hv, hmem, hr⟩ := fixed_end_reference_spec hI d hd
    have hσ := Route.endTime_mem d.2 ht
    rw [eval_from_original_end, referenceDrawing_subdivisionDart_germ]
    simp only [referenceDrawing, Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
    have hle : (referencePoint I d.vertex).re ≤
        (referencePoint I (I.graph.vertices.length + d.index)).re := Nat.cast_le.mpr hr.le
    exact ⟨by nlinarith [hσ.1, hσ.2],
      (by nlinarith [hσ.1, hσ.2] : _ ≤ (referencePoint I _).re).trans_lt (hbound hv hmem)⟩

/-- A plane homeomorphism fixes all original reference centers and shrinks each full
frozen spoke about its center by the same positive factor. The supplied real coordinates
are the cut lines in the compressed plane. The inverse sends segments to straight segments
with the same parameter whenever no cut line lies strictly between the endpoint real
coordinates. Segments on a cut line and endpoints on a cut line are allowed. -/
theorem exists_frozen_reference_compression {I : FixedRotationInput} (hI : Valid I)
    {s : ℝ} (hs : s ∈ Set.Ioc 0 1) :
    ∃ (F : ℂ ≃ₜ ℂ) (cuts : Finset ℝ),
      (∀ v ∈ I.graph.vertices, F (referencePoint I v) = referencePoint I v) ∧
      (∀ d : Dart I.graph, (I.orders.getD d.vertex none).isSome →
        ∀ z ∈ ((referenceDrawing I).route (subdivisionDart I d).1).support,
          F z = referencePoint I d.vertex + s • (z - referencePoint I d.vertex)) ∧
      ∀ z w : ℂ, (∀ x ∈ cuts, x ∉ Set.Ioo (min z.re w.re) (max z.re w.re)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          F.symm (AffineMap.lineMap z w t) = AffineMap.lineMap (F.symm z) (F.symm w) t := by
  rcases hlen : I.graph.vertices.length with _ | m
  · exact ⟨Homeomorph.refl ℂ, ∅, fun _ hv => absurd (List.mem_range.mp (hI.1 ▸ hv)) (by omega),
      fun d hd => absurd (fixed_end_reference_spec hI d hd).1 (by omega), fun _ _ _ _ _ => rfl⟩
  obtain ⟨right, hright, hsep, hstrip⟩ := exists_frozen_reference_strips hI
  let p (v : ℕ) : ℂ := referencePoint I v
  have hmem {v : ℕ} (hv : v < m + 1) : v ∈ I.graph.vertices := hI.1 ▸ List.mem_range.mpr (hlen ▸ hv)
  have hgap {u v : ℕ} (hu : u < m + 1) (hv : v < m + 1) (huv : u < v) :=
    hsep u (hmem hu) v (hmem hv) huv
  let τ (k : ℕ) (x : ℝ) : ℝ := max 0 (min 1 (4 * (x - right k)))
  have hτ0 {k : ℕ} {x : ℝ} (h : x ≤ right k) : τ k x = 0 :=
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hτ1 {k : ℕ} {x : ℝ} (h : right k + 1 / 4 ≤ x) : τ k x = 1 := by
    simp only [τ, min_eq_left (by linarith : (1 : ℝ) ≤ 4 * (x - right k)), max_eq_right zero_le_one]
  let φ (x : ℝ) : ℂ := p 0 + ∑ k ∈ Finset.range m, τ k x • (p (k + 1) - p k)
  have hφ_eq {v : ℕ} (hv : v < m + 1) {x : ℝ} (hlo : 0 < v → (p v).re ≤ x)
      (hhi : v < m → x ≤ right v) : φ x = p v := by
    have hsum : ∑ k ∈ Finset.range m, τ k x • (p (k + 1) - p k) =
        ∑ k ∈ Finset.range v, (p (k + 1) - p k) :=
      (Finset.sum_subset (Finset.range_mono (Nat.le_of_lt_succ hv)) fun k hk hkv => by
        have := Finset.mem_range.mp hk
        rw [hτ0 ((Nat.le_of_not_lt (Finset.mem_range.not.mp hkv)).eq_or_lt.elim
          (· ▸ hhi (by omega)) fun h =>
          (hhi (by omega)).trans (by linarith [hgap hv (by omega) h, hright k (hmem (by omega))])),
          zero_smul]).symm.trans <|
      Finset.sum_congr rfl fun k hk => by
        have := Finset.mem_range.mp hk
        rw [hτ1 ((hgap (by omega) hv this).le.trans (hlo (by omega))), one_smul]
    rw [show φ x = p 0 + _ from rfl, hsum, Finset.sum_range_sub p v, add_sub_cancel]
  let f (x : ℝ) : ℝ := s * x + (1 - s) * (φ x).re
  have hmono : StrictMono f := fun x y hxy => by
    have hφm : (φ x).re ≤ (φ y).re := by
      simp only [φ, Complex.add_re, Complex.re_sum, Complex.smul_re, Complex.sub_re, smul_eq_mul]
      exact add_le_add_right (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
        (max_le_max le_rfl (min_le_min le_rfl (by linarith))) (by
          have := Finset.mem_range.mp hk
          linarith [hright k (hmem (by omega)), hgap (by omega) (by omega) (Nat.lt_succ_self k)])) _
    nlinarith [hs.1, hs.2]
  have hφ_cont : Continuous φ := by
    unfold φ τ
    fun_prop
  have hsurj : Function.Surjective f := fun y =>
    let a := (y - (1 - s) * (p 0).re) / s
    let b := (y - (1 - s) * (p m).re) / s
    have hlo : f (min (p 0).re a) ≤ y := by
      rw [show f _ = s * min (p 0).re a + (1 - s) * (p 0).re from
        congrArg (s * _ + (1 - s) * ·.re) (hφ_eq (Nat.zero_lt_succ m) (by omega) fun _ =>
          (min_le_left _ _).trans (hright 0 (hmem (by omega))).le)]
      nlinarith [hs.1, min_le_right (p 0).re a, mul_div_cancel₀ (y - (1 - s) * (p 0).re) hs.1.ne']
    have hhi : y ≤ f (max (p m).re b) := by
      rw [show f _ = s * max (p m).re b + (1 - s) * (p m).re from
        congrArg (s * _ + (1 - s) * ·.re)
          (hφ_eq (Nat.lt_succ_self m) (fun _ => le_max_left _ _) (by omega))]
      nlinarith [hs.1, le_max_right (p m).re b, mul_div_cancel₀ (y - (1 - s) * (p m).re) hs.1.ne']
    let ⟨x, _, hx⟩ := intermediate_value_uIcc
      ((continuous_const.mul continuous_id).add
        (continuous_const.mul (Complex.continuous_re.comp hφ_cont))).continuousOn
      (Set.Icc_subset_uIcc ⟨hlo, hhi⟩)
    ⟨x, hx⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective f hsurj
  let F : ℂ ≃ₜ ℂ := ⟨⟨fun z => s • z + (1 - s) • φ z.re,
    fun z => ⟨e.symm z.re, (z.im - (1 - s) * (φ (e.symm z.re)).im) / s⟩,
    fun z =>
      have hre : (s • z + (1 - s) • φ z.re).re = f z.re := by
        simp only [f, Complex.add_re, Complex.smul_re, smul_eq_mul]
      have he : e.symm (f z.re) = z.re := e.symm_apply_apply z.re
      Complex.ext (by simpa only [hre] using he) (by
        simp only [hre, he, Complex.add_im, Complex.smul_im, smul_eq_mul, add_sub_cancel_right,
          mul_div_cancel_left₀ _ hs.1.ne']),
    fun z => Complex.ext (by simpa only [f, Complex.add_re, Complex.smul_re, smul_eq_mul] using
        (show f (e.symm z.re) = z.re from e.apply_symm_apply z.re))
      (by simp only [Complex.add_im, Complex.smul_im, smul_eq_mul, mul_div_cancel₀ _ hs.1.ne',
        sub_add_cancel])⟩,
    (continuous_id'.const_smul s).add ((hφ_cont.comp Complex.continuous_re).const_smul (1 - s)),
    let he := e.symm.continuous.comp Complex.continuous_re
    Complex.equivRealProdCLM.symm.continuous.comp (he.prodMk ((Complex.continuous_im.sub
      (continuous_const.mul (Complex.continuous_im.comp (hφ_cont.comp he)))).div_const s))⟩
  classical
  let levels := (Finset.range m).biUnion fun k => {right k, right k + 1 / 4}
  refine ⟨F, levels.image f, fun v hv => ?_, fun d hd z hz => ?_, fun z w hz t ht => ?_⟩
  · change s • p v + (1 - s) • φ (p v).re = p v
    rw [hφ_eq (hlen ▸ List.mem_range.mp (hI.1 ▸ hv)) (fun _ => le_rfl) (fun _ => (hright v hv).le)]
    module
  · change s • z + (1 - s) • φ z.re = p d.vertex + s • (z - p d.vertex)
    rw [hφ_eq (hlen ▸ (fixed_end_reference_spec hI d hd).1) (fun _ => (hstrip d hd z hz).1)
      (fun _ => (hstrip d hd z hz).2.le)]
    module
  · let z' := F.symm z
    let w' := F.symm w
    have hz' : f z'.re = z.re := e.apply_symm_apply z.re
    have hw' : f w'.re = w.re := e.apply_symm_apply w.re
    have hcut (c : ℝ) (hc : c ∈ levels) : max z'.re w'.re ≤ c ∨ c ≤ min z'.re w'.re :=
      or_iff_not_imp_left.mpr fun h => le_of_not_gt fun h' =>
        hz (f c) (Finset.mem_image_of_mem f hc)
          ⟨by simpa only [hmono.monotone.map_min, hz', hw'] using hmono h',
           by simpa only [hmono.monotone.map_max, hz', hw'] using hmono (lt_of_not_ge h)⟩
    have hp : AffineMap.lineMap z'.re w'.re t ∈ Set.uIcc z'.re w'.re :=
      segment_eq_uIcc z'.re w'.re ▸ lineMap_mem_segment ℝ z'.re w'.re ht
    have hτ_lin {k : ℕ} (hk : k ∈ Finset.range m) :
        τ k (AffineMap.lineMap z'.re w'.re t) = AffineMap.lineMap (τ k z'.re) (τ k w'.re) t := by
      rcases hcut (right k) (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩) with h | h
      · simp only [hτ0 (hp.2.trans h), hτ0 ((le_max_left _ _).trans h),
          hτ0 ((le_max_right _ _).trans h), AffineMap.lineMap_same, AffineMap.const_apply]
      rcases hcut (right k + 1 / 4) (Finset.mem_biUnion.mpr ⟨k, hk, by simp⟩) with h' | h'
      · have hlin {u : ℝ} (hu : u ∈ Set.uIcc z'.re w'.re) : τ k u = 4 * (u - right k) := by
          simp only [τ, min_eq_right (by linarith [hu.2.trans h'] : 4 * (u - right k) ≤ 1),
            max_eq_right (by linarith [h.trans hu.1] : 0 ≤ 4 * (u - right k))]
        rw [hlin hp, hlin Set.left_mem_uIcc, hlin Set.right_mem_uIcc,
          AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_ring]
        ring
      · simp only [hτ1 (h'.trans hp.1), hτ1 (h'.trans (min_le_left _ _)),
          hτ1 (h'.trans (min_le_right _ _)), AffineMap.lineMap_same, AffineMap.const_apply]
    refine F.injective ?_
    rw [F.apply_symm_apply]
    change AffineMap.lineMap z w t =
      s • AffineMap.lineMap z' w' t + (1 - s) • φ (AffineMap.lineMap z' w' t).re
    rw [← show s • z' + (1 - s) • φ z'.re = z from F.apply_symm_apply z,
      ← show s • w' + (1 - s) • φ w'.re = w from F.apply_symm_apply w,
      show (AffineMap.lineMap z' w' t).re = AffineMap.lineMap z'.re w'.re t from
        AffineMap.apply_lineMap Complex.reCLM.toLinearMap.toAffineMap z' w' t]
    simp only [φ]
    rw [Finset.sum_congr rfl fun k hk => congrArg (· • (p (k + 1) - p k)) (hτ_lin hk)]
    simp only [AffineMap.lineMap_apply_module, add_smul, smul_assoc,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    module

/-- Distinct actual stored frozen routes meet only at a common named endpoint. The two
parameters range over the entire closed unit intervals, including endpoint-zero branches. -/
theorem referenceDrawing_frozen_edge_contacts {I : FixedRotationInput} (hI : Valid I)
    (e f : Fin (subdivisionGraph I).edges.length) (hef : e ≠ f)
    (he : ((subdivide I)[e.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen = true)
    (hf : ((subdivide I)[f.val]'(by
      simpa only [subdivisionGraph, List.length_map] using f.isLt)).frozen = true)
    (i : Fin ((referenceDrawing I).route e).segments)
    (j : Fin ((referenceDrawing I).route f).segments)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : ((referenceDrawing I).route e).eval i s =
      ((referenceDrawing I).route f).eval j t) :
    ∃ b c, ((referenceDrawing I).route e).AtEnd i s b ∧
      ((referenceDrawing I).route f).AtEnd j t c ∧ Dart.vertex (e, b) = Dart.vertex (f, c) := by
  obtain ⟨a, rfl, ha⟩ := (frozen_iff_exists_subdivisionDart I e).mp he
  obtain ⟨b, rfl, hb⟩ := (frozen_iff_exists_subdivisionDart I f).mp hf
  by_cases hv : a.vertex = b.vertex
  · rw [eval_from_original_end, eval_from_original_end, hv] at heq
    have hvec := add_left_cancel heq
    have hsmul {d : Dart I.graph} {r : ℝ}
        (h : r • (referenceDrawing I).germ (subdivisionDart I d) = 0) : r = 0 :=
      (smul_eq_zero.mp h).resolve_right (referenceDrawing_subdivisionDart_germ_ne_zero hI d)
    have hzero : Route.endTime a.2 s = 0 := by_contra fun hza => by
      have hσ := lt_of_le_of_ne (Route.endTime_mem a.2 hs).1 (Ne.symm hza)
      have hτ := lt_of_le_of_ne (Route.endTime_mem b.2 ht).1 fun h =>
        hza (hsmul (by simpa only [← h, zero_smul] using hvec))
      obtain ⟨word, hw, ham⟩ := fixed_end_word hI a ha
      have harg := congrArg Complex.arg hvec
      simp only [Complex.real_smul, Complex.arg_ofReal_mul hσ, Complex.arg_ofReal_mul hτ] at harg
      exact hef (congrArg (fun d => (subdivisionDart I d).1)
        (referenceDrawing_fixedWord_directions_injective hI hw ham
          (((hI.2.2.2 a.vertex word hw).2 b.index).mpr (hv ▸ index_mem_fiber b))
          (congrArg (fun x : ℝ => (x : Real.Angle)) harg)))
    exact ⟨a.2, b.2, at_original_end_of_outgoing_zero I a i hzero,
      at_original_end_of_outgoing_zero I b j
        (hsmul (by simpa only [hzero, zero_smul] using hvec.symm)),
      ((subdivisionDart_endpoints I a).1.trans hv).trans (subdivisionDart_endpoints I b).1.symm⟩
  · obtain ⟨_, _, hsep, hstrip⟩ := exists_frozen_reference_strips hI
    have hmem {d : Dart I.graph} (hd) : d.vertex ∈ I.graph.vertices :=
      hI.1 ▸ List.mem_range.mpr (fixed_end_reference_spec hI d hd).1
    have haS := hstrip a ha _ (((referenceDrawing I).route _).at_mem_support i hs)
    have hbS := hstrip b hb _ (((referenceDrawing I).route _).at_mem_support j ht)
    rcases lt_or_gt_of_ne hv with h | h
    · linarith only [haS.2, hbS.1, hsep _ (hmem ha) _ (hmem hb) h, congrArg Complex.re heq]
    · linarith only [hbS.2, haS.1, hsep _ (hmem hb) _ (hmem ha) h, congrArg Complex.re heq]

private noncomputable def frozenIndexData (I : FixedRotationInput) :
    { f : Fin ((subdivide I).filter Segment.frozen).length ↪o Fin (subdivide I).length //
      ∀ i, ((subdivide I).filter Segment.frozen).get i = (subdivide I).get (f i) } :=
  let h := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
    (List.filter_sublist (p := Segment.frozen) (l := subdivide I))
  ⟨Classical.choose h, Classical.choose_spec h⟩

private noncomputable def frozenIndex (I : FixedRotationInput)
    (e : Fin (frozenGraph I).edges.length) : Fin (subdivisionGraph I).edges.length :=
  let j := (frozenIndexData I).val
    ⟨e.val, by simpa only [frozenGraph, List.length_map] using e.isLt⟩
  ⟨j.val, by simpa only [subdivisionGraph, List.length_map] using j.isLt⟩

private theorem frozenIndex_get (I : FixedRotationInput)
    (e : Fin (frozenGraph I).edges.length) :
    ((subdivide I).filter Segment.frozen)[e.val]'(by
      simpa only [frozenGraph, List.length_map] using e.isLt) =
      (subdivide I)[(frozenIndex I e).val]'(by
        simpa only [subdivisionGraph, List.length_map] using (frozenIndex I e).isLt) :=
  (frozenIndexData I).property ⟨e.val, by simpa only [frozenGraph, List.length_map] using e.isLt⟩

private theorem frozenIndex_injective (I : FixedRotationInput) :
    Function.Injective (frozenIndex I) := fun _ _ h => by
  have hv := congrArg Fin.val h
  exact Fin.ext (congrArg (fun i : Fin ((subdivide I).filter Segment.frozen).length => i.val)
    ((frozenIndexData I).val.injective (Fin.ext hv)))

private theorem frozenIndex_flag (I : FixedRotationInput)
    (e : Fin (frozenGraph I).edges.length) :
    ((subdivide I)[(frozenIndex I e).val]'(by
      simpa only [subdivisionGraph, List.length_map] using
        (frozenIndex I e).isLt)).frozen = true :=
  (List.mem_filter.mp (frozenIndex_get I e ▸ List.getElem_mem _)).2

private theorem frozenIndex_vertex (I : FixedRotationInput)
    (e : Fin (frozenGraph I).edges.length) (b : Bool) :
    Dart.vertex (frozenIndex I e, b) = Dart.vertex (e, b) := by
  have hedge :
      (subdivisionGraph I).edges[(frozenIndex I e).val] = (frozenGraph I).edges[e.val] := by
    simpa only [subdivisionGraph, frozenGraph, List.getElem_map] using
      (congrArg Segment.endpoints (frozenIndex_get I e)).symm
  cases b <;> simp only [Dart.vertex, Graph.edgeEndpoint, Bool.false_eq_true, ↓reduceIte,
    List.getD_eq_getElem _ _ (frozenIndex I e).isLt, List.getD_eq_getElem _ _ e.isLt, hedge]

/-- The literal ordered restriction to stored frozen segments. The vertex function and full
frame declaration range are retained, including every isolated subdivision point. -/
noncomputable def frozenReferenceDrawing (I : FixedRotationInput) :
    PolygonalDrawing (frozenGraph I) where
  vertex := (referenceDrawing I).vertex
  route e := (referenceDrawing I).route (frozenIndex I e)
  endpoint_eq e b := ((referenceDrawing I).endpoint_eq _ _).trans
    (congrArg (referenceDrawing I).vertex (frozenIndex_vertex I e b))

/-- Every declared and undeclared name keeps precisely its existing reference coordinate. -/
@[simp] theorem frozenReferenceDrawing_vertex (I : FixedRotationInput) (v : ℕ) :
    (frozenReferenceDrawing I).vertex v = referencePoint I v := by
  simp only [frozenReferenceDrawing, referenceDrawing]

/-- Retaining only frozen indexed routes gives an actual embedding. All vertex-contact,
simplicity and pair-contact obligations are discharged internally from valid input. -/
theorem frozenReferenceDrawing_isEmbedding {I : FixedRotationInput} (hI : Valid I) :
    (frozenReferenceDrawing I).IsEmbedding where
  vertices_injective := referenceDrawing_vertices_injective hI
  simple e := referenceDrawing_simple hI (frozenIndex I e)
  vertex_contacts e i _ ht _ hv heq :=
    let ⟨b, hb, hvertex⟩ := referenceDrawing_vertex_contacts hI (frozenIndex I e) i ht hv heq
    ⟨b, hb, (frozenIndex_vertex I e b).symm.trans hvertex⟩
  edge_contacts e f hef i j _ _ hs ht heq :=
    let ⟨b, c, hb, hc, hvertex⟩ := referenceDrawing_frozen_edge_contacts hI
      (frozenIndex I e) (frozenIndex I f) (fun h => hef (frozenIndex_injective I h))
      (frozenIndex_flag I e) (frozenIndex_flag I f) i j hs ht heq
    ⟨b, c, hb, hc, (frozenIndex_vertex I e b).symm.trans (hvertex.trans (frozenIndex_vertex I f c))⟩

private theorem frozenIndex_covers {I : FixedRotationInput} (hI : Valid I)
    (e : Fin (subdivisionGraph I).edges.length)
    (he : ((subdivide I)[e.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen = true) :
    ∃ f, frozenIndex I f = e := by
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (List.mem_filter.mpr
    ⟨List.getElem_mem (by simpa only [subdivisionGraph, List.length_map] using e.isLt), he⟩)
  let f : Fin (frozenGraph I).edges.length :=
    ⟨j, by simpa only [frozenGraph, List.length_map] using hj⟩
  refine ⟨f, by_contra fun hne => ?_⟩
  have hroute : (referenceDrawing I).route (frozenIndex I f) = (referenceDrawing I).route e := by
    have hends :
        (subdivisionGraph I).edges[(frozenIndex I f).val] = (subdivisionGraph I).edges[e.val] := by
      simpa only [subdivisionGraph, List.getElem_map] using
        congrArg Segment.endpoints ((frozenIndex_get I f).symm.trans hget)
    simp only [referenceDrawing, Dart.vertex, Graph.edgeEndpoint, Bool.false_eq_true, ↓reduceIte,
      List.getD_eq_getElem _ _ (frozenIndex I f).isLt, List.getD_eq_getElem _ _ e.isLt, hends]
  obtain ⟨b, _, hb, _, _⟩ := referenceDrawing_frozen_edge_contacts hI (frozenIndex I f) e hne
    (frozenIndex_flag I f) he 0 0 (s := 1 / 2) (t := 1 / 2)
    (by norm_num) (by norm_num) (by rw [hroute])
  exact Route.not_atEnd_of_mem_Ioo _ 0 (by norm_num) b hb

private theorem fixed_of_word {I : FixedRotationInput} (hI : Valid I) {v : ℕ} {word : List ℕ}
    (hw : I.orders.getD v none = some word) {d : Dart I.graph} (hd : d.index ∈ word) :
    (I.orders.getD d.vertex none).isSome = true := by
  simpa only [fixedWord_dart_vertex hI hw hd, hw] using Option.isSome_some

/-- The actual retained indexed end selected by a literal complete stored word. Its source
fixedness and coverage by the filtered drawing are derived internally. -/
noncomputable def frozenReferenceDart {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} {word : List ℕ} (hw : I.orders.getD v none = some word)
    (d : Dart I.graph) (hd : d.index ∈ word) : Dart (frozenGraph I) :=
  (Classical.choose (frozenIndex_covers hI (subdivisionDart I d).1
    ((frozen_iff_exists_subdivisionDart I _).mpr ⟨d, rfl, fixed_of_word hI hw hd⟩)), d.2)

private theorem frozenReferenceDart_index {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} {word : List ℕ} (hw : I.orders.getD v none = some word)
    (d : Dart I.graph) (hd : d.index ∈ word) :
    frozenIndex I (frozenReferenceDart hI hw d hd).1 = (subdivisionDart I d).1 :=
  Classical.choose_spec (frozenIndex_covers hI (subdivisionDart I d).1
    ((frozen_iff_exists_subdivisionDart I _).mpr ⟨d, rfl, fixed_of_word hI hw hd⟩))

/-- Retention preserves the original occurrence's end tag, its center and its own leaf. -/
theorem frozenReferenceDart_endpoints {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} {word : List ℕ} (hw : I.orders.getD v none = some word)
    (d : Dart I.graph) (hd : d.index ∈ word) :
    (frozenReferenceDart hI hw d hd).2 = d.2 ∧
      (frozenReferenceDart hI hw d hd).vertex = d.vertex ∧
      (frozenReferenceDart hI hw d hd).reverse.vertex = I.graph.vertices.length + d.index :=
  let hi := frozenReferenceDart_index hI hw d hd
  ⟨rfl, (hi ▸ frozenIndex_vertex I _ d.2).symm.trans (subdivisionDart_endpoints I d).1,
    (hi ▸ frozenIndex_vertex I _ (!d.2)).symm.trans (subdivisionDart_endpoints I d).2⟩

/-- Every retained original fixed end has exactly its old outgoing geometric vector. -/
theorem frozenReferenceDrawing_germ_frozenReferenceDart {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} {word : List ℕ} (hw : I.orders.getD v none = some word)
    (d : Dart I.graph) (hd : d.index ∈ word) :
    (frozenReferenceDrawing I).germ (frozenReferenceDart hI hw d hd) =
      (referenceDrawing I).germ (subdivisionDart I d) :=
  congrArg (fun e => ((referenceDrawing I).route e).germ d.2)
    (frozenReferenceDart_index hI hw d hd)

/-- Restriction retains the complete literal prescribed clockwise order, expressed as the
reversed `c,b,a` angular triple. The fixed-end proofs are derived from the full stored word. -/
theorem frozenReferenceDrawing_fixedWord_clockwise_iff {I : FixedRotationInput} (hI : Valid I)
    {v : ℕ} {word : List ℕ} (hw : I.orders.getD v none = some word)
    {a b c : Dart I.graph} (ha : a.index ∈ word) (hb : b.index ∈ word) (hc : c.index ∈ word)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    sbtw ((frozenReferenceDrawing I).direction (frozenReferenceDart hI hw c hc))
      ((frozenReferenceDrawing I).direction (frozenReferenceDart hI hw b hb))
      ((frozenReferenceDrawing I).direction (frozenReferenceDart hI hw a ha)) ↔
        (word.idxOf a.index < word.idxOf b.index ∧ word.idxOf b.index < word.idxOf c.index) ∨
        (word.idxOf b.index < word.idxOf c.index ∧ word.idxOf c.index < word.idxOf a.index) ∨
        (word.idxOf c.index < word.idxOf a.index ∧ word.idxOf a.index < word.idxOf b.index) := by
  simp only [PolygonalDrawing.direction, frozenReferenceDrawing_germ_frozenReferenceDart]
  exact referenceDrawing_fixedWord_clockwise_iff hI hw ha hb hc hab hbc hac

end Cslib.Complexity.Graph.RotationRecognition
