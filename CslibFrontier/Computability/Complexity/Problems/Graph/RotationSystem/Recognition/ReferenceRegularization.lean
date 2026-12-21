/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferencePatchAssembly

/-!
# Actual global regularization of reference crossings

An internally constructed named-field patch assembly retains its literal free words,
frozen original routes, vertices, endpoints, simple routes, vertex contacts and positive
germs. Exhaustive actual consecutive-node classification separates local pieces from
original gaps. The common horizontal slab excludes incident gaps, including its boundary
endpoints; disjoint neighborhoods exclude distinct patches and nonincident gaps.

## Main results

* `exists_reference_crossing_regularization`: from `Valid I` alone, the actual local
  pair-contact map bijects old common strict-interior points onto ALL global pair support
  contacts away the declared vertex image. These contacts are transverse at actual open
  global segment parameters, and no three distinct supports meet away declared vertices.

The frozen global route remains literally original: its cut is classified locally without
subdividing that route. Multiple supports at declared vertex stars remain permitted.
This is original finite coordinate geometry. Move parity, frozen placement/isotopy,
Hanani–Tutte, the query/source criterion and full recognition remain open under
[#3091](https://github.com/cslib-community/cslib-frontier/issues/3091).

-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Polygonal

-- Read the *actual vectors*, not slopes, from an all-real local/global evaluation
-- equation. The affine-map linear-part API supplies the difference calculation.
private theorem vector_of_reparameterization (p q : Route)
    (i : Fin p.segments) (j : Fin q.segments) (α β : ℝ)
    (heval : ∀ t : ℝ, q.eval j (α + (β - α) * t) = p.eval i t) :
    p.point i.succ - p.point i.castSucc =
      (β - α) • (q.point j.succ - q.point j.castSucc) := by
  have h0 := heval 0
  have h1 := heval 1
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel, Route.eval,
    AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h0 h1
  simpa only [AffineMap.lineMap_linear, LinearMap.smulRight_apply, LinearMap.id_apply,
    vsub_eq_sub, h1, h0] using
    ((AffineMap.lineMap (q.point j.castSucc) (q.point j.succ)).linear_apply_vsub β α).symm

-- Forward transport does not assume global contact classification. Completeness supplies
-- the actual ordinal, and both branches embed the same local route in A.drawing.
private theorem actual_patch_segment_embedding {I : FixedRotationInput}
    (A : ReferencePatchAssembly I) (z : referenceCrossingPoints I)
    (e : ReferencePatchAssembly.IncidentEdge I z) (j : Fin (A.patch z e).segments) :
    ∃ (i : Fin (A.drawing.route e.val).segments) (α β : ℝ),
      0 ≤ α ∧ α < β ∧ β ≤ 1 ∧ ∀ t : ℝ,
        (A.drawing.route e.val).eval i (α + (β - α) * t) = (A.patch z e).eval j t := by
  classical
  obtain ⟨q, hq_lt, hq⟩ := List.getElem_of_mem
    (A.centers_complete e.val ⟨z.val, z.property, e.property⟩)
  have hembed := A.patch_embedding e.val ⟨q, hq_lt⟩
  rw [Fin.getElem_fin, hq] at hembed
  cases hf : ((subdivide I)[e.val.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.val.isLt)).frozen with
  | false =>
    obtain ⟨i, _, hi⟩ := hembed.1 hf j
    exact ⟨i, 0, 1, le_rfl, zero_lt_one, le_rfl,
      fun t => by simpa only [sub_zero, one_mul, zero_add] using hi t⟩
  | true =>
    have hj : j = 0 := Fin.ext <| Nat.lt_one_iff.mp <|
      Eq.mp (congrArg (j.val < ·) (congrArg Route.segments (A.frozen_patch z e hf))) j.isLt
    exact ⟨0, A.startParam z e, A.finishParam z e, (A.cut_bounds z e).1.le, (A.cut_bounds z e).2.1,
      (A.cut_bounds z e).2.2.le, fun t => hj ▸ hembed.2 hf t⟩

-- Each actual local transverse contact is a global transverse nonvertex contact.
-- The converse (excluding extra global contacts) is proved separately below.
private theorem local_contact_global {I : FixedRotationInput}
    (A : ReferencePatchAssembly I) (z : referenceCrossingPoints I)
    (e f : ReferencePatchAssembly.IncidentEdge I z) (hef : e ≠ f)
    {w : ℂ} (he : w ∈ (A.patch z e).support) (hf : w ∈ (A.patch z f).support) :
    w ∈ (A.drawing.route e.val).support ∧ w ∈ (A.drawing.route f.val).support ∧
    (∀ v ∈ (subdivisionGraph I).vertices, w ≠ A.drawing.vertex v) ∧
    ∃ (i : Fin (A.drawing.route e.val).segments)
      (j : Fin (A.drawing.route f.val).segments) (u v : ℝ),
      u ∈ Set.Ioo 0 1 ∧ v ∈ Set.Ioo 0 1 ∧
      (A.drawing.route e.val).eval i u = w ∧ (A.drawing.route f.val).eval j v = w ∧
      let a := (A.drawing.route e.val).point i.succ - (A.drawing.route e.val).point i.castSucc
      let b := (A.drawing.route f.val).point j.succ - (A.drawing.route f.val).point j.castSucc
      a.re * b.im - a.im * b.re ≠ 0 := by
  obtain ⟨i, j, u, v, hu, hv, heu, hfv, hdet⟩ := A.patch_transverse z e f hef w he hf
  obtain ⟨i', α, β, hα, hαβ, hβ, hi⟩ := actual_patch_segment_embedding A z e i
  obtain ⟨j', γ, δ, hγ, hγδ, hδ, hj⟩ := actual_patch_segment_embedding A z f j
  have hu' : α + (β - α) * u ∈ Set.Ioo 0 1 := ⟨by nlinarith [hu.1, hu.2], by nlinarith [hu.1, hu.2]⟩
  have hv' : γ + (δ - γ) * v ∈ Set.Ioo 0 1 := ⟨by nlinarith [hv.1, hv.2], by nlinarith [hv.1, hv.2]⟩
  refine ⟨(hi u).trans heu ▸ (A.drawing.route e.val).at_mem_support i' ⟨hu'.1.le, hu'.2.le⟩,
    (hj v).trans hfv ▸ (A.drawing.route f.val).at_mem_support j' ⟨hv'.1.le, hv'.2.le⟩,
    fun v hv heq => A.avoids_vertices z.val z.property v hv (Metric.ball_subset_closedBall
      (by simpa only [heq, A.vertex_eq] using A.patch_support z e he)),
    i', j', _, _, hu', hv', (hi u).trans heu, (hj v).trans hfv, fun hzero => hdet ?_⟩
  rw [vector_of_reparameterization _ _ i i' α β hi, vector_of_reparameterization _ _ j j' γ δ hj]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [← mul_zero ((β - α) * (δ - γ)), ← hzero]
  ring

private theorem support_foldl_append_line {w : ℂ} (a b : ℂ) (nodes : List ℂ)
    (hw : w ∈ (nodes.foldl Route.append (Route.line a b)).support) :
    w ∈ ((b :: nodes).foldl Route.append (Route.line a a)).support := by
  have go {p q : Route} (hs : p.support = {a} ∪ q.support) (hf : p.finish = q.finish) (L : List ℂ) :
      (L.foldl Route.append p).support = {a} ∪ (L.foldl Route.append q).support := by
    induction L generalizing p q with
    | nil => exact hs
    | cons c _ ih =>
      exact ih (by rw [Route.support_append, Route.support_append, hs, hf, Set.union_assoc])
        ((Route.endpoint_append p c true).trans (Route.endpoint_append q c true).symm)
  rw [List.foldl_cons, go (p := (Route.line a a).append b) (q := Route.line a b)
    (by rw [Route.support_append, Route.support_line, Route.support_line, Route.finish_line,
      segment_same]) (Route.endpoint_append _ _ true)]
  exact .inr hw

-- Any point on an assembled free append word lies either on its prefix route, on an actual
-- local detour piece, or on an original closed gap avoiding every open cut.
private theorem foldl_patch_support {ι : Type*} (L : List ι) (α β : ι → ℝ) (a b : ℂ)
    (mid : ι → ℂ) (hcut : ∀ z ∈ L, 0 < α z ∧ α z < β z ∧ β z < 1)
    (hsorted : L.Pairwise (fun z w => β z < α w)) {u : ℝ} (hu1 : u ≤ 1)
    (huL : ∀ z ∈ L, u ≤ α z) {p : Route} (hfin : p.finish = AffineMap.lineMap a b u)
    {w : ℂ} (hw : w ∈ ((L.flatMap (fun y =>
      [AffineMap.lineMap a b (α y), mid y, AffineMap.lineMap a b (β y)]) ++ [b]).foldl
      Route.append p).support) :
    w ∈ p.support ∨
    (∃ z ∈ L, w ∈ segment ℝ (AffineMap.lineMap a b (α z)) (mid z) ∪
      segment ℝ (mid z) (AffineMap.lineMap a b (β z))) ∨
    (∃ s ∈ Set.Icc u 1, AffineMap.lineMap a b s = w ∧ ∀ z ∈ L, s ∉ Set.Ioo (α z) (β z)) := by
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap a b
  have hseg {x y : ℝ} (hxy : x ≤ y) {v} (hv : v ∈ segment ℝ (f x) (f y)) :
      ∃ s ∈ Set.Icc x y, f s = v := by rwa [← image_segment ℝ f x y, segment_eq_Icc hxy] at hv
  induction L generalizing u p with
  | nil =>
    rw [List.flatMap_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
      Route.support_append, hfin] at hw
    exact hw.imp_right fun h => .inr <| (hseg hu1
      (by simpa only [f, AffineMap.lineMap_apply_one] using h)).imp fun _ h => ⟨h.1, h.2, by simp⟩
  | cons z zs ih =>
    obtain ⟨_, hαβ, hβ1⟩ := hcut z List.mem_cons_self
    obtain ⟨hz_ord, hzs_ord⟩ := List.pairwise_cons.mp hsorted
    have hfa (r : Route) (c : ℂ) : (r.append c).finish = c := Route.endpoint_append r c true
    rcases ih (fun x hx => hcut x (List.mem_cons_of_mem _ hx)) hzs_ord hβ1.le
        (fun x hx => (hz_ord x hx).le) (hfa _ _) hw with
      hp | ⟨x, hx, hw⟩ | ⟨s, hs, rfl, hav⟩
    · simp only [Route.support_append, hfin, hfa, Set.union_assoc, Set.mem_union] at hp
      rcases hp with hp | hseg_w | hw
      · exact .inl hp
      · obtain ⟨s, hs, rfl⟩ := hseg (huL z List.mem_cons_self) hseg_w
        exact .inr (.inr ⟨s, ⟨hs.1, hs.2.trans (hαβ.trans hβ1).le⟩, rfl, fun x hx hioo =>
          (List.mem_cons.mp hx).elim (fun h => hs.2.not_gt (h ▸ hioo.1)) fun hx =>
            by linarith [hs.2, hαβ, hz_ord x hx, hioo.1]⟩)
      · exact .inr (.inl ⟨z, List.mem_cons_self, hw⟩)
    · exact .inr (.inl ⟨x, List.mem_cons_of_mem _ hx, hw⟩)
    · exact .inr (.inr ⟨s, ⟨(huL z List.mem_cons_self).trans (hαβ.le.trans hs.1), hs.2⟩, rfl,
        fun x hx => (List.mem_cons.mp hx).elim (fun h hioo => hs.1.not_gt (h ▸ hioo.2)) (hav x)⟩)

private theorem free_patch_support {I : FixedRotationInput}
    (A : ReferencePatchAssembly I) (z : referenceCrossingPoints I)
    (e : ReferencePatchAssembly.IncidentEdge I z)
    (hf : ((subdivide I)[e.val.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.val.isLt)).frozen = false) :
    let mid : ℂ := z.val + ⟨0, A.height z e⟩
    (A.patch z e).support =
      segment ℝ (A.patch z e).start mid ∪ segment ℝ mid (A.patch z e).finish := by
  have hadd (p q : ℂ) : segment ℝ (z.val + p) (z.val + q) = (z.val + ·) '' segment ℝ p q :=
    (image_segment ℝ (AffineEquiv.constVAdd ℝ ℂ z.val).toAffineMap p q).symm
  rw [A.patch_eq, hf]
  cases decide (((referenceDrawing I).route e.val).finish.re <
      ((referenceDrawing I).route e.val).start.re) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Route.support_translate, Route.support_reverse,
      Route.slopeDetour, Route.support_append, Route.support_line, Route.finish_line,
      Set.image_union, ← hadd]
  · rfl
  · have hsymm {a b c : ℂ} : segment ℝ a c ∪ segment ℝ c b = segment ℝ b c ∪ segment ℝ c a := by
      rw [Set.union_comm, segment_symm (𝕜 := ℝ) a c, segment_symm (𝕜 := ℝ) c b]
    exact hsymm

private theorem assembled_support_cases {I : FixedRotationInput}
    (A : ReferencePatchAssembly I) (e : Fin (subdivisionGraph I).edges.length)
    {w : ℂ} (hw : w ∈ (A.drawing.route e).support) :
    (∃ z : ReferencePatchAssembly.EdgeCenter I e,
      w ∈ (A.patch ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩).support) ∨
    (∃ t ∈ Set.Icc (0 : ℝ) 1, ((referenceDrawing I).route e).eval 0 t = w ∧
      ∀ z : ReferencePatchAssembly.EdgeCenter I e,
        t ∉ Set.Ioo (A.startParam ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩)
          (A.finishParam ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩)) := by
  classical
  let D := (referenceDrawing I).route e
  let f : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap D.start D.finish
  have hcut (z : ReferencePatchAssembly.EdgeCenter I e) :=
    A.cut_bounds ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩
  rw [A.route_eq e] at hw
  cases hf : ((subdivide I)[e.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.isLt)).frozen with
  | true =>
    rw [ite_eq_left hf] at hw
    obtain ⟨i, t, ht, heq⟩ := (D.mem_support_iff w).mp hw
    obtain rfl : i = 0 := Fin.eq_zero i
    refine or_iff_not_imp_left.mpr fun hno => ⟨t, ht, heq, fun z hz => hno ⟨z, ?_⟩⟩
    rw [A.frozen_patch ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩ hf, Route.support_line,
      ← image_segment ℝ f _ _, segment_eq_Icc (hcut z).2.1.le]
    exact ⟨t, ⟨hz.1.le, hz.2.le⟩, heq⟩
  | false =>
    rw [ite_eq_right (by simp [hf])] at hw
    cases hL : A.centers e with
    | nil =>
      rw [hL] at hw
      obtain ⟨i, t, ht, heq⟩ := (D.mem_support_iff w).mp hw
      exact .inr ⟨t, ht, Fin.eq_zero i ▸ heq,
        fun z => (List.not_mem_nil (hL ▸ A.centers_complete e z)).elim⟩
    | cons z zs =>
      rw [hL] at hw
      rcases foldl_patch_support (z :: zs)
          (fun u => A.startParam ⟨u.val, u.property.1⟩ ⟨e, u.property.2⟩)
          (fun u => A.finishParam ⟨u.val, u.property.1⟩ ⟨e, u.property.2⟩) D.start D.finish
          (fun u => u.val + ⟨0, A.height ⟨u.val, u.property.1⟩ ⟨e, u.property.2⟩⟩)
          (fun u _ => hcut u) (hL ▸ A.centers_ordered e) zero_le_one (fun u _ => (hcut u).1.le)
          (Route.finish_line (f 0) (f 0)) (w := w) (by
            simpa only [f, AffineMap.lineMap_apply_zero, List.flatMap_cons, List.append_assoc,
              List.cons_append] using support_foldl_append_line D.start _ _ hw) with
        hp | ⟨u, _, hu⟩ | ⟨s, hs, hsw, hav⟩
      · rw [Route.support_line, segment_same] at hp
        exact .inr ⟨0, ⟨le_rfl, zero_le_one⟩, hp.symm, fun u h => (hcut u).1.not_gt h.1⟩
      · exact .inl ⟨u, by
          simpa only [free_patch_support A ⟨u.val, u.property.1⟩ ⟨e, u.property.2⟩ hf,
            A.patch_start, A.patch_finish] using hu⟩
      · exact .inr ⟨s, hs, hsw, fun u => hav u (hL ▸ A.centers_complete e u)⟩

private theorem patch_real_ends {I : FixedRotationInput}
    (A : ReferencePatchAssembly I) (z : referenceCrossingPoints I)
    (e : ReferencePatchAssembly.IncidentEdge I z) :
    let back := ((referenceDrawing I).route e.val).finish.re <
      ((referenceDrawing I).route e.val).start.re
    ((A.patch z e).start.re = z.val.re + (if back then A.extent z else -A.extent z)) ∧
    ((A.patch z e).finish.re = z.val.re + (if back then -A.extent z else A.extent z)) := by
  simp only [A.patch_eq]
  by_cases hb : ((referenceDrawing I).route e.val).finish.re <
      ((referenceDrawing I).route e.val).start.re <;>
    simp only [hb, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> exact ⟨rfl, rfl⟩

-- Only a local route's two actual endpoints can lie on the boundary of the
-- common horizontal slab. This is stronger than mere containment in its ball.
private theorem patch_strict_slab_or_ends {I : FixedRotationInput}
    (A : ReferencePatchAssembly I) (z : referenceCrossingPoints I)
    (e : ReferencePatchAssembly.IncidentEdge I z) {w : ℂ}
    (hw : w ∈ (A.patch z e).support) :
    w = (A.patch z e).start ∨ w = (A.patch z e).finish ∨
      w.re ∈ Set.Ioo (z.val.re - A.extent z) (z.val.re + A.extent z) := by
  let L := z.val.re - A.extent z
  let U := z.val.re + A.extent z
  have hr := A.extent_pos z
  have hends := patch_real_ends A z e
  have hseg {a b : ℂ} (hab : w ∈ segment ℝ a b) (ha : a.re ∈ Set.Icc L U) (hb : b.re ∈ Set.Icc L U)
      (hne : a.re ≠ b.re) (hl : a = (A.patch z e).start ∨ a.re ∈ Set.Ioo L U)
      (hr' : b = (A.patch z e).finish ∨ b.re ∈ Set.Ioo L U) :=
    (em (w = a)).elim (fun h => h ▸ hl.imp_right Or.inr) fun hwa =>
      (em (w = b)).elim (fun h => h ▸ Or.inr hr') fun hwb => Or.inr <| Or.inr <| by
        obtain ⟨t, ht, htw⟩ := (openSegment_eq_image_lineMap ℝ a b).subset
          (mem_openSegment_of_ne_left_right (Ne.symm hwa) (Ne.symm hwb) hab)
        have hre := congrArg Complex.re htw
        simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.smul_re,
          smul_eq_mul] at hre
        rcases lt_or_gt_of_ne hne with _ | _ <;>
          exact ⟨by nlinarith [ht.1, ht.2, ha.1, hb.1], by nlinarith [ht.1, ht.2, ha.2, hb.2]⟩
  have hmid : (z.val + (⟨0, A.height z e⟩ : ℂ)).re = z.val.re := by simp
  dsimp only at hends
  split_ifs at hends <;> cases hf : ((subdivide I)[e.val.val]'(by
      simpa only [subdivisionGraph, List.length_map] using e.val.isLt)).frozen
  case pos.true | neg.true =>
    rw [A.frozen_patch z e hf, Route.support_line, ← A.patch_start, ← A.patch_finish] at hw
    exact hseg hw ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (.inl rfl)
      (.inl rfl)
  case pos.false | neg.false =>
    have hI : (A.patch z e).start.re ∈ Set.Icc L U ∧ (A.patch z e).finish.re ∈ Set.Icc L U ∧
        (z.val + (⟨0, A.height z e⟩ : ℂ)).re ∈ Set.Ioo L U :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    rw [free_patch_support A z e hf] at hw
    exact hw.elim
      (hseg · hI.1 (Set.Ioo_subset_Icc_self hI.2.2) (by linarith) (.inl rfl) (.inr hI.2.2))
      (hseg · (Set.Ioo_subset_Icc_self hI.2.2) hI.2.1 (by linarith) (.inr hI.2.2) (.inl rfl))

private theorem reference_open_of_support {I : FixedRotationInput} (hI : Valid I)
    (e : Fin (subdivisionGraph I).edges.length) {w : ℂ}
    (hw : w ∈ ((referenceDrawing I).route e).support)
    (hvertex : ∀ v ∈ (subdivisionGraph I).vertices, w ≠ (referenceDrawing I).vertex v) :
    w ∈ openSegment ℝ ((referenceDrawing I).route e).start
      ((referenceDrawing I).route e).finish :=
  have hend (tag : Bool) : w ≠ ((referenceDrawing I).route e).endpoint tag :=
    (referenceDrawing I).endpoint_eq e tag ▸
      hvertex _ (((referenceOrder_enumerates hI).2 _).mp ((subdivision_endpoint_spec hI e).1 tag))
  mem_openSegment_of_ne_left_right (hend false).symm (hend true).symm
    (Route.support_line _ _ ▸ hw)

private theorem old_gap_outside_slab {I : FixedRotationInput}
    (A : ReferencePatchAssembly I) (z : referenceCrossingPoints I)
    (e : ReferencePatchAssembly.IncidentEdge I z) {t : ℝ}
    (ht : t ∉ Set.Ioo (A.startParam z e) (A.finishParam z e)) :
    (((referenceDrawing I).route e.val).eval 0 t).re ≤ z.val.re - A.extent z ∨
      z.val.re + A.extent z ≤ (((referenceDrawing I).route e.val).eval 0 t).re := by
  let D := (referenceDrawing I).route e.val
  obtain ⟨h1, h2⟩ := patch_real_ends A z e
  change (AffineMap.lineMap D.start D.finish t).re ≤ _ ∨
    _ ≤ (AffineMap.lineMap D.start D.finish t).re
  simp only [A.patch_start, A.patch_finish, AffineMap.lineMap_apply_module, Complex.add_re,
    Complex.smul_re, smul_eq_mul] at h1 h2 ⊢
  rcases (not_and_or.mp ht).imp le_of_not_gt le_of_not_gt with ht | ht <;>
    by_cases hb : D.finish.re < D.start.re <;> simp only [D, hb, ↓reduceIte] at h1 h2 <;>
    first | exact .inl (by nlinarith) | exact .inr (by nlinarith)

private theorem incident_gap_excludes_other_patch {I : FixedRotationInput} (hI : Valid I)
    (A : ReferencePatchAssembly I) (z : referenceCrossingPoints I)
    (e f : ReferencePatchAssembly.IncidentEdge I z) (hef : e ≠ f)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1)
    (hgap : t ∉ Set.Ioo (A.startParam z f) (A.finishParam z f)) :
    ((referenceDrawing I).route f.val).eval 0 t ∉ (A.patch z e).support := by
  intro hw
  set w := ((referenceDrawing I).route f.val).eval 0 t
  have hnotend (he : w ∈ ((referenceDrawing I).route e.val).support) (hre : w.re ≠ z.val.re) :=
    have hwv (v) (hv) (h : w = (referenceDrawing I).vertex v) :=
      A.avoids_vertices z.val z.property v hv
        (Metric.ball_subset_closedBall (h ▸ A.patch_support z e hw))
    have hzo (g : ReferencePatchAssembly.IncidentEdge I z) := reference_open_of_support hI g.val
      g.property (fun _ => referenceDrawing_crossing_ne_vertex hI z.property)
    hre <| congrArg Complex.re <| referenceDrawing_open_inter_subsingleton hI e.val f.val
      (fun h => hef (Subtype.ext h))
      ⟨reference_open_of_support hI e.val he hwv, reference_open_of_support hI f.val
        (((referenceDrawing I).route f.val).at_mem_support 0 ht) hwv⟩ ⟨hzo e, hzo f⟩
  have hcb := A.cut_bounds z e
  have hends := patch_real_ends A z e
  dsimp only at hends
  rcases patch_strict_slab_or_ends A z e hw with hwstart | hwfinish | hwslab
  · exact hnotend (hwstart ▸ A.patch_start z e ▸ Route.support_line _ _ ▸
      lineMap_mem_segment ℝ _ _ ⟨hcb.1.le, (hcb.2.1.trans hcb.2.2).le⟩)
      (by split_ifs at hends <;> linarith [congrArg Complex.re hwstart, hends.1, A.extent_pos z])
  · exact hnotend (hwfinish ▸ A.patch_finish z e ▸ Route.support_line _ _ ▸
      lineMap_mem_segment ℝ _ _ ⟨(hcb.1.trans hcb.2.1).le, hcb.2.2.le⟩)
      (by split_ifs at hends <;> linarith [congrArg Complex.re hwfinish, hends.2, A.extent_pos z])
  · exact (old_gap_outside_slab A z f hgap).elim (not_lt_of_ge · hwslab.1) (not_lt_of_ge · hwslab.2)

private theorem patch_center_eq {I : FixedRotationInput} (A : ReferencePatchAssembly I)
    {z q : referenceCrossingPoints I} {e : ReferencePatchAssembly.IncidentEdge I z}
    {f : ReferencePatchAssembly.IncidentEdge I q} {w : ℂ}
    (hz : w ∈ (A.patch z e).support) (hq : w ∈ (A.patch q f).support) : z = q :=
  Subtype.ext <| Classical.byContradiction fun hne =>
    Set.disjoint_left.mp (A.balls_disjoint z.property q.property hne)
      (Metric.ball_subset_closedBall (A.patch_support z e hz))
      (Metric.ball_subset_closedBall (A.patch_support q f hq))

-- The frozen original line is partitioned semantically into its literal local cuts
-- and retained gaps as well. It is NOT globally subdivided or altered by this proof.
private theorem global_contact_same_patch {I : FixedRotationInput} (hI : Valid I)
    (A : ReferencePatchAssembly I) (e f : Fin (subdivisionGraph I).edges.length)
    (hef : e ≠ f) {w : ℂ}
    (he : w ∈ (A.drawing.route e).support) (hf : w ∈ (A.drawing.route f).support)
    (hvertex : ∀ v ∈ (subdivisionGraph I).vertices, w ≠ A.drawing.vertex v) :
    ∃ (z : referenceCrossingPoints I)
      (hez : z.val ∈ ((referenceDrawing I).route e).support)
      (hfz : z.val ∈ ((referenceDrawing I).route f).support),
      w ∈ (A.patch z ⟨e, hez⟩).support ∧ w ∈ (A.patch z ⟨f, hfz⟩).support := by
  have patch_gap {e f} (hef : e ≠ f) (z : ReferencePatchAssembly.EdgeCenter I e)
      (hp : w ∈ (A.patch ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩).support) {t}
      (ht : t ∈ Set.Icc 0 1) (hew : ((referenceDrawing I).route f).eval 0 t = w)
      (hg : ∀ c : ReferencePatchAssembly.EdgeCenter I f,
        t ∉ Set.Ioo (A.startParam ⟨c.val, c.property.1⟩ ⟨f, c.property.2⟩)
          (A.finishParam ⟨c.val, c.property.1⟩ ⟨f, c.property.2⟩)) : False :=
    (em (z.val ∈ ((referenceDrawing I).route f).support)).elim
      (fun hz => incident_gap_excludes_other_patch hI A ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩
        ⟨f, hz⟩ (ne_of_apply_ne Subtype.val hef) ht (hg ⟨z.val, z.property.1, hz⟩) (hew.symm ▸ hp))
      (fun hz => Set.disjoint_left.mp (A.avoids_nonincident z.val z.property.1 f hz)
        (Metric.ball_subset_closedBall (A.patch_support ⟨z.val, z.property.1⟩ ⟨e, z.property.2⟩ hp))
        (hew ▸ ((referenceDrawing I).route f).at_mem_support 0 ht))
  rcases assembled_support_cases A e he with ⟨⟨z, hzc, hze⟩, hp⟩ | ⟨t, ht, hte, htg⟩ <;>
    rcases assembled_support_cases A f hf with ⟨⟨c, hcc, hcf⟩, hq⟩ | ⟨u, hu, hue, hug⟩
  · obtain rfl : z = c := congrArg Subtype.val (patch_center_eq A hp hq)
    exact ⟨⟨z, hzc⟩, hze, hcf, hp, hq⟩
  · exact (patch_gap hef ⟨z, hzc, hze⟩ hp hu hue hug).elim
  · exact (patch_gap hef.symm ⟨c, hcc, hcf⟩ hq ht hte htg).elim
  · have heold := hte ▸ ((referenceDrawing I).route e).at_mem_support 0 ht
    let z : referenceCrossingPoints I := ⟨w, e, f, hef,
      reference_open_of_support hI e heold (A.vertex_eq ▸ hvertex),
      reference_open_of_support hI f (hue ▸ ((referenceDrawing I).route f).at_mem_support 0 hu)
        (A.vertex_eq ▸ hvertex)⟩
    rcases hte ▸ old_gap_outside_slab A z ⟨e, heold⟩ (htg ⟨w, z.property, heold⟩) with h | h <;>
      linarith [A.extent_pos z]

/-- Construct an actual global reference crossing regularization from valid input alone.
The output assembly retains its literal route construction and all named preservation
properties. The map on each old pair crossing is its actual corresponding local contact;
it bijects onto ALL global common support points away the declared vertex image.
Every such point is transverse at actual open global segment parameters, and no three
indexed supports meet away declared vertices. This does not assert move parity or HT. -/
theorem exists_reference_crossing_regularization {I : FixedRotationInput} (hI : Valid I) :
    let E := Fin (subdivisionGraph I).edges.length
    let old : E → E → Set ℂ := fun e f =>
      openSegment ℝ ((referenceDrawing I).route e).start ((referenceDrawing I).route e).finish ∩
      openSegment ℝ ((referenceDrawing I).route f).start ((referenceDrawing I).route f).finish
    ∃ A : ReferencePatchAssembly I, ∃ κ : E → E → ℂ → ℂ,
      let target : E → E → Set ℂ := fun e f => {w |
        w ∈ (A.drawing.route e).support ∧ w ∈ (A.drawing.route f).support ∧
        ∀ v ∈ (subdivisionGraph I).vertices, w ≠ A.drawing.vertex v}
      (∀ e f : E, e ≠ f →
        Set.BijOn (κ e f) (old e f) (target e f) ∧
        (∀ z ∈ old e f,
          ∃ (hz : z ∈ referenceCrossingPoints I)
            (he : z ∈ ((referenceDrawing I).route e).support)
            (hf : z ∈ ((referenceDrawing I).route f).support),
            κ e f z ∈ (A.patch ⟨z, hz⟩ ⟨e, he⟩).support ∧
            κ e f z ∈ (A.patch ⟨z, hz⟩ ⟨f, hf⟩).support) ∧
        (∀ w ∈ target e f,
          ∃ (i : Fin (A.drawing.route e).segments) (j : Fin (A.drawing.route f).segments)
            (u v : ℝ), u ∈ Set.Ioo 0 1 ∧ v ∈ Set.Ioo 0 1 ∧
            (A.drawing.route e).eval i u = w ∧ (A.drawing.route f).eval j v = w ∧
            let a := (A.drawing.route e).point i.succ - (A.drawing.route e).point i.castSucc
            let b := (A.drawing.route f).point j.succ - (A.drawing.route f).point j.castSucc
            a.re * b.im - a.im * b.re ≠ 0)) ∧
      (∀ e f g : E, e ≠ f → e ≠ g → f ≠ g → ∀ w : ℂ,
        (∀ v ∈ (subdivisionGraph I).vertices, w ≠ A.drawing.vertex v) →
        w ∈ (A.drawing.route e).support → w ∈ (A.drawing.route f).support →
        w ∉ (A.drawing.route g).support) := by
  classical
  intro E old
  obtain ⟨A⟩ := exists_reference_patch_assembly hI
  have hsup {e f : E} {z : ℂ} (hz : z ∈ old e f) :
      z ∈ ((referenceDrawing I).route e).support ∧ z ∈ ((referenceDrawing I).route f).support :=
    ⟨Route.support_line _ _ ▸ openSegment_subset_segment ℝ _ _ hz.1,
      Route.support_line _ _ ▸ openSegment_subset_segment ℝ _ _ hz.2⟩
  let κ (e f : E) (z : ℂ) :=
    if h : e ≠ f ∧ z ∈ old e f then
      Classical.choose (A.patch_pair_unique ⟨z, e, f, h.1, h.2.1, h.2.2⟩
        ⟨e, (hsup h.2).1⟩ ⟨f, (hsup h.2).2⟩ (ne_of_apply_ne Subtype.val h.1))
    else 0
  have hκ {e f : E} (hef : e ≠ f) {z : ℂ} (hz : z ∈ old e f) :
      κ e f z ∈ (A.patch ⟨z, e, f, hef, hz.1, hz.2⟩ ⟨e, (hsup hz).1⟩).support ∧
      κ e f z ∈ (A.patch ⟨z, e, f, hef, hz.1, hz.2⟩ ⟨f, (hsup hz).2⟩).support := by
    dsimp only [κ]
    rw [dite_eq_left ⟨hef, hz⟩]
    exact (Classical.choose_spec (A.patch_pair_unique _ _ _ (ne_of_apply_ne Subtype.val hef))).1
  refine ⟨A, κ, fun e f hef => ?_, fun e f g hef heg hfg w hvertex he hf hg => ?_⟩
  · refine ⟨⟨fun z hz =>
      let h := local_contact_global A _ _ _ (ne_of_apply_ne Subtype.val hef) (hκ hef hz).1
        (hκ hef hz).2
      ⟨h.1, h.2.1, h.2.2.1⟩,
      fun _ hx _ hy _ => referenceDrawing_open_inter_subsingleton hI e f hef hx hy,
      fun w hw => ?_⟩, fun z hz => ⟨_, _, _, hκ hef hz⟩, fun w hw => ?_⟩
    · obtain ⟨z, hez, hfz, he, hf⟩ := global_contact_same_patch hI A e f hef hw.1 hw.2.1 hw.2.2
      have hz : z.val ∈ old e f := ⟨reference_open_of_support hI e hez
          (fun _ => referenceDrawing_crossing_ne_vertex hI z.property),
        reference_open_of_support hI f hfz
          (fun _ => referenceDrawing_crossing_ne_vertex hI z.property)⟩
      obtain ⟨_, _, huniq⟩ :=
        A.patch_pair_unique z ⟨e, hez⟩ ⟨f, hfz⟩ (ne_of_apply_ne Subtype.val hef)
      exact ⟨z.val, hz, (huniq _ (hκ hef hz)).trans (huniq _ ⟨he, hf⟩).symm⟩
    · obtain ⟨z, h1, h2, he, hf⟩ := global_contact_same_patch hI A e f hef hw.1 hw.2.1 hw.2.2
      exact (local_contact_global A z ⟨e, h1⟩ ⟨f, h2⟩ (ne_of_apply_ne Subtype.val hef) he hf).2.2.2
  · obtain ⟨z, hez, hfz, hpe, hpf⟩ := global_contact_same_patch hI A e f hef he hf hvertex
    obtain ⟨q, _, hgq, hqe, hqg⟩ := global_contact_same_patch hI A e g heg he hg hvertex
    obtain rfl : z = q := patch_center_eq A hpe hqe
    exact A.patch_no_triple z ⟨e, hez⟩ ⟨f, hfz⟩ ⟨g, hgq⟩ (ne_of_apply_ne Subtype.val hef)
      (ne_of_apply_ne Subtype.val heg) (ne_of_apply_ne Subtype.val hfg) w hpe hpf hqg

end Cslib.Complexity.Graph.RotationRecognition
