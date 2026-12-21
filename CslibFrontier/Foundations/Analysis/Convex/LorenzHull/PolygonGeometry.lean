/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Basic
public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.GridHalfplane
import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Inscribed

/-!
# Strict-Slope Probability Lorenz Polygon Geometry

Coalesces collinear generators of any probability Lorenz polygon into a hull-equivalent polygon
with strictly increasing generator slopes (`exists_strictSlope_equiv_lorenzPolygon`), and develops
the cyclic `2 * K`-vertex / `2 * K`-edge geometry, outward-normal half-plane characterization,
boundary-face coefficient uniqueness, and directional normal-cone decomposition supporting
piecewise-affine Euclidean projections ([SteinbergerZhang2026], Section 5, Lemma 4, pp. 4–5).

## Main definitions

* `Cslib.Analysis.Convex.LorenzHull.AffineFun`: planar affine functional `a * t.1 + b * t.2 + c`.
* `Cslib.Analysis.Convex.LorenzHull.polyVCoeff`, `polyNext`, `polyPrev`, `polyVert`, `polyEdge`,
  `polyNormOut`: cyclic boundary vertices, edge vectors, and outward normals of a strict-slope
  Lorenz polygon.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_strictSlope_equiv_lorenzPolygon`: reduction of any
  probability Lorenz polygon to a hull-equivalent strictly slope-ordered polygon and generator
  classification map.
* `Cslib.Analysis.Convex.LorenzHull.polyVert_mem_hull`, `polyVert_next_sub_eq`,
  `polyNormOut_dot_sub_nonpos`, `polyNormOut_center_pos`, `polyEdge_dot_self_pos`,
  `polyEdge_prev_det2_pos`: cyclic boundary, outward-normal, and strict corner-turn invariants.
* `Cslib.Analysis.Convex.LorenzHull.poly_boundary_exists_seg`, `poly_boundary_coeff_unique`:
  boundary-edge segment representation and coefficient uniqueness.
* `Cslib.Analysis.Convex.LorenzHull.poly_dir_region`, `poly_hull_iff_normOut`: directional
  normal-cone partition and outward-normal half-plane characterization of the hull.

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 5, Lemma 4, pp. 4–5.
-/

public section

open scoped BigOperators

namespace Cslib.Analysis.Convex.LorenzHull

private theorem det2_symm (a b : ℝ × ℝ) : det2 a b = -det2 b a := by
  simp only [det2_def]; ring

private theorem det2_nonneg_of_slopeLe {a b : ℝ × ℝ} (h : slopeLe a b) : 0 ≤ det2 a b := by
  simp only [slopeLe, det2_def] at h ⊢; linarith

private theorem sum_coords_pos {v : ℝ × ℝ} (hv : 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) :
    0 < v.1 + v.2 := by
  by_contra hle
  have h1 : v.1 = 0 := by linarith [hv.1, hv.2.1]
  have h2 : v.2 = 0 := by linarith [hv.1, hv.2.1]
  exact hv.2.2 (Prod.ext h1 h2)

private theorem exists_pos_smul_of_det2_eq_zero {a b : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a ≠ (0, 0)) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hdet : det2 a b = 0) : ∃ c : ℝ, 0 < c ∧ b = c • a := by
  have haS := sum_coords_pos ha
  have hbS := sum_coords_pos hb
  refine ⟨(b.1 + b.2) / (a.1 + a.2), div_pos hbS haS, Prod.ext ?_ ?_⟩ <;>
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    simp only [det2_def] at hdet <;>
    field_simp [haS.ne'] <;> linarith

private theorem det2_eq_zero_dot2_sign {a b u : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a ≠ (0, 0)) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hdet : det2 a b = 0) :
    max 0 (dot2 u (a + b)) = max 0 (dot2 u a) + max 0 (dot2 u b) := by
  obtain ⟨c, hc, rfl⟩ := exists_pos_smul_of_det2_eq_zero ha hb hdet
  rw [dot2_add_right, dot2_smul_right]
  rcases le_total 0 (dot2 u a) with h | h
  · rw [max_eq_right (by nlinarith), max_eq_right h, max_eq_right (by nlinarith)]
  · rw [max_eq_left (by nlinarith), max_eq_left h, max_eq_left (by nlinarith), add_zero]

private theorem det2_pos_of_det2_eq_zero_left {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2 ∧ a ≠ (0, 0)) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hab : det2 a b = 0) (hbc : 0 < det2 b c) : 0 < det2 a c := by
  obtain ⟨t, ht, rfl⟩ := exists_pos_smul_of_det2_eq_zero ha hb hab
  have h : det2 (t • a) c = t * det2 a c := by
    simp only [det2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [h] at hbc
  exact pos_of_mul_pos_right hbc ht.le

private theorem det2_pos_trans_le {a b c : ℝ × ℝ}
    (ha : 0 ≤ a.1 ∧ 0 ≤ a.2) (hb : 0 ≤ b.1 ∧ 0 ≤ b.2 ∧ b ≠ (0, 0))
    (hc : 0 ≤ c.1 ∧ 0 ≤ c.2 ∧ c ≠ (0, 0))
    (hab : 0 < det2 a b) (hbc : 0 ≤ det2 b c) : 0 < det2 a c := by
  have hbS := sum_coords_pos hb
  have hcS := sum_coords_pos hc
  have hid : (b.1 + b.2) * det2 a c = (c.1 + c.2) * det2 a b + (a.1 + a.2) * det2 b c := by
    simp only [det2_def]; ring
  have hpos : 0 < (b.1 + b.2) * det2 a c := by rw [hid]; nlinarith [ha.1, ha.2]
  exact pos_of_mul_pos_right hpos hbS.le

private theorem det2_eq_zero_of_collinear_right {a b rep : ℝ × ℝ}
    (hrep : 0 ≤ rep.1 ∧ 0 ≤ rep.2 ∧ rep ≠ (0, 0))
    (ha : det2 a rep = 0) (hb : det2 b rep = 0) : det2 a b = 0 := by
  have hrS := sum_coords_pos hrep
  have hid : (rep.1 + rep.2) * det2 a b = (b.1 + b.2) * det2 a rep - (a.1 + a.2) * det2 b rep := by
    simp only [det2_def]; ring
  rw [ha, hb, mul_zero, mul_zero, sub_self] at hid
  exact (mul_eq_zero.mp hid).resolve_left hrS.ne'

private noncomputable def mergeSlopeGroupsGo (rep : ℝ × ℝ) (cur : List (ℝ × ℝ)) :
    List (ℝ × ℝ) → List (List (ℝ × ℝ))
  | [] => [cur]
  | v :: vs =>
    open scoped Classical in
    if det2 rep v = 0 then mergeSlopeGroupsGo rep (cur ++ [v]) vs
    else cur :: mergeSlopeGroupsGo v [v] vs

private noncomputable def mergeSlopeGroups : List (ℝ × ℝ) → List (List (ℝ × ℝ))
  | [] => []
  | v :: vs => mergeSlopeGroupsGo v [v] vs

private theorem mergeSlopeGroupsGo_flatten (rep : ℝ × ℝ) (cur vs : List (ℝ × ℝ)) :
    (mergeSlopeGroupsGo rep cur vs).flatten = cur ++ vs := by
  classical
  induction vs generalizing rep cur with
  | nil => simp only [mergeSlopeGroupsGo, List.flatten_singleton, List.append_nil]
  | cons v vs ih =>
    unfold mergeSlopeGroupsGo; split_ifs
    · rw [ih, List.append_assoc, List.singleton_append]
    · simp only [List.flatten_cons, ih, List.singleton_append]

private theorem mergeSlopeGroupsGo_length_le (rep : ℝ × ℝ) (cur vs : List (ℝ × ℝ)) :
    (mergeSlopeGroupsGo rep cur vs).length ≤ vs.length + 1 := by
  classical
  induction vs generalizing rep cur with
  | nil => simp only [mergeSlopeGroupsGo, List.length_singleton, List.length_nil, le_rfl]
  | cons v vs ih =>
    unfold mergeSlopeGroupsGo; split_ifs
    · exact (ih rep (cur ++ [v])).trans (by simp only [List.length_cons]; omega)
    · have := ih v [v]; simp only [List.length_cons]; omega

private theorem list_sum_nonneg_nonzero {l : List (ℝ × ℝ)} (hne : l ≠ [])
    (hmem : ∀ v ∈ l, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) :
    0 ≤ l.sum.1 ∧ 0 ≤ l.sum.2 ∧ l.sum ≠ (0, 0) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha := hmem a (List.mem_cons_self ..)
    cases t with
    | nil => simpa only [List.sum_cons, List.sum_nil, add_zero] using ha
    | cons b t' =>
      have ht := ih (List.cons_ne_nil _ _) fun w hw => hmem w (List.mem_cons_of_mem a hw)
      simp only [List.sum_cons, Prod.fst_add, Prod.snd_add]
      refine ⟨add_nonneg ha.1 ht.1, add_nonneg ha.2.1 ht.2.1, fun h0 => ?_⟩
      have h1 : a.1 + (b :: t').sum.1 = 0 := by
        simpa only [List.sum_cons, Prod.fst_add] using congrArg Prod.fst h0
      have h2 : a.2 + (b :: t').sum.2 = 0 := by
        simpa only [List.sum_cons, Prod.snd_add] using congrArg Prod.snd h0
      exact ha.2.2 (Prod.ext (by linarith [ha.1, ht.1]) (by linarith [ha.2.1, ht.2.1]))

private def det2RightHom (a : ℝ × ℝ) : (ℝ × ℝ) →+ ℝ where
  toFun := det2 a
  map_zero' := by simp only [det2_def, Prod.fst_zero, Prod.snd_zero, mul_zero, sub_self]
  map_add' x y := by simp only [det2_def, Prod.fst_add, Prod.snd_add]; ring

private def det2LeftHom (b : ℝ × ℝ) : (ℝ × ℝ) →+ ℝ where
  toFun a := det2 a b
  map_zero' := by simp only [det2_def, Prod.fst_zero, Prod.snd_zero, zero_mul, sub_self]
  map_add' x y := by simp only [det2_def, Prod.fst_add, Prod.snd_add]; ring

private theorem det2_sum_right {a : ℝ × ℝ} (l : List (ℝ × ℝ)) :
    det2 a l.sum = (l.map fun b => det2 a b).sum := by
  simpa only [det2RightHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, List.map_id, Function.comp_def,
    id_eq] using (List.sum_map_hom l id (det2RightHom a)).symm

private theorem det2_sum_left (l : List (ℝ × ℝ)) (b : ℝ × ℝ) :
    det2 l.sum b = (l.map fun a => det2 a b).sum := by
  simpa only [det2LeftHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, List.map_id, Function.comp_def,
    id_eq] using (List.sum_map_hom l id (det2LeftHom b)).symm

private theorem list_sum_pos_of_pos {l : List ℝ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    0 < l.sum := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    have ha := hpos a (List.mem_cons_self ..)
    cases t with
    | nil => simpa only [List.sum_cons, List.sum_nil, add_zero] using ha
    | cons b t' =>
      rw [List.sum_cons]
      exact add_pos ha (ih (List.cons_ne_nil _ _) fun x hx => hpos x (List.mem_cons_of_mem a hx))

private theorem mergeSlopeGroupsGo_props (rep : ℝ × ℝ) (cur vs : List (ℝ × ℝ))
    (hrep : 0 ≤ rep.1 ∧ 0 ≤ rep.2 ∧ rep ≠ (0, 0)) (hcur_ne : cur ≠ [])
    (hcur : ∀ w ∈ cur, (0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0)) ∧ det2 w rep = 0)
    (hvs : ∀ v ∈ vs, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0))
    (hrep_vs : ∀ v ∈ vs, slopeLe rep v) (hvs_pw : vs.Pairwise slopeLe) :
    (∀ G ∈ mergeSlopeGroupsGo rep cur vs,
      G ≠ [] ∧ (∀ v ∈ G, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) ∧
        (∀ v ∈ G, ∀ w ∈ G, det2 v w = 0)) ∧
    ((mergeSlopeGroupsGo rep cur vs).Pairwise fun G₁ G₂ =>
      ∀ v ∈ G₁, ∀ w ∈ G₂, 0 < det2 v w) := by
  classical
  induction vs generalizing rep cur with
  | nil => exact ⟨fun G hG => (List.mem_singleton.mp hG) ▸ ⟨hcur_ne, fun v hv => (hcur v hv).1,
      fun a ha b hb => det2_eq_zero_of_collinear_right hrep (hcur a ha).2 (hcur b hb).2⟩,
    List.pairwise_singleton _ _⟩
  | cons v vs ih =>
    have hv := hvs v (List.mem_cons_self ..)
    have hvs' := fun w hw => hvs w (List.mem_cons_of_mem v hw)
    rcases List.pairwise_cons.mp hvs_pw with ⟨hv_vs, hvs_pw'⟩
    unfold mergeSlopeGroupsGo; split_ifs with hdet
    · exact ih rep (cur ++ [v]) hrep (List.append_ne_nil_of_left_ne_nil hcur_ne _)
        (fun w hw => (List.mem_append.mp hw).elim (hcur w) fun hw2 => (List.mem_singleton.mp hw2) ▸
          ⟨hv, by simp only [det2_def] at hdet ⊢; linarith⟩)
        hvs' (fun w hw => hrep_vs w (List.mem_cons_of_mem v hw)) hvs_pw'
    · have hlt_rv : 0 < det2 rep v :=
        lt_of_le_of_ne (det2_nonneg_of_slopeLe (hrep_vs v (List.mem_cons_self ..))) (Ne.symm hdet)
      have hrec := ih v [v] hv (List.cons_ne_nil _ _)
        (fun w hw => (List.mem_singleton.mp hw).symm ▸ ⟨hv, det2_self _⟩) hvs' hv_vs hvs_pw'
      refine ⟨fun G hG => (List.mem_cons.mp hG).elim (· ▸ ⟨hcur_ne, fun w hw => (hcur w hw).1,
          fun a ha b hb => det2_eq_zero_of_collinear_right hrep (hcur a ha).2 (hcur b hb).2⟩)
          (hrec.1 G), List.pairwise_cons.mpr ⟨fun G hG a ha b hb => ?_, hrec.2⟩⟩
      have hlt_av := det2_pos_of_det2_eq_zero_left (hcur a ha).1 hrep (hcur a ha).2 hlt_rv
      exact (List.mem_cons.mp (show b ∈ [v] ++ vs from
          mergeSlopeGroupsGo_flatten v [v] vs ▸ List.mem_flatten.mpr ⟨G, hG, hb⟩)).elim (· ▸ hlt_av)
        fun hb_vs => det2_pos_trans_le ⟨(hcur a ha).1.1, (hcur a ha).1.2.1⟩ hv (hvs' b hb_vs) hlt_av
          (det2_nonneg_of_slopeLe (hv_vs b hb_vs))

private theorem collinear_group_supportFn_eq (u : ℝ × ℝ) :
    ∀ {G : List (ℝ × ℝ)}, G ≠ [] → (∀ v ∈ G, 0 ≤ v.1 ∧ 0 ≤ v.2 ∧ v ≠ (0, 0)) →
      (∀ v ∈ G, ∀ w ∈ G, det2 v w = 0) →
      (G.map fun v => max 0 (dot2 u v)).sum = max 0 (dot2 u G.sum)
  | [], hne, _, _ => absurd rfl hne
  | [a], _, _, _ => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  | a :: b :: t', _, hmem, hdet0 => by
    have ht : ∀ w ∈ b :: t', 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w ≠ (0, 0) :=
      fun w hw => hmem w (List.mem_cons_of_mem a hw)
    rw [List.map_cons, List.sum_cons, List.sum_cons,
      collinear_group_supportFn_eq u (List.cons_ne_nil _ _) ht fun x hx y hy =>
        hdet0 x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)]
    refine (det2_eq_zero_dot2_sign (hmem a (List.mem_cons_self ..))
      (list_sum_nonneg_nonzero (List.cons_ne_nil _ _) ht) ?_).symm
    rw [det2_sum_right]
    exact List.sum_eq_zero fun _ hz =>
      let ⟨y, hy, hyEq⟩ := List.mem_map.mp hz
      hyEq ▸ hdet0 a (List.mem_cons_self ..) y (List.mem_cons_of_mem a hy)

private theorem det2_sum_pos {G₁ G₂ : List (ℝ × ℝ)} (h1 : G₁ ≠ []) (h2 : G₂ ≠ [])
    (hlt : ∀ v ∈ G₁, ∀ w ∈ G₂, 0 < det2 v w) : 0 < det2 G₁.sum G₂.sum := by
  rw [det2_sum_left]
  refine list_sum_pos_of_pos (mt List.map_eq_nil_iff.mp h1) fun _ hx => ?_
  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  rw [det2_sum_right]
  exact list_sum_pos_of_pos (mt List.map_eq_nil_iff.mp h2) fun _ hy => by
    rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
    exact hlt a ha b hb

private theorem sum_fin_ite_eq_filter_sum (l : List (ℝ × ℝ)) (p : ℝ × ℝ → Bool) :
    (∑ j : Fin l.length, if p l[j] then l[j] else (0, 0)) = (l.filter p).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [show (∑ j : Fin (a :: t).length, if p (a :: t)[j] then (a :: t)[j] else (0, 0)) =
        (if p a then a else (0, 0)) + ∑ j : Fin t.length, if p t[j] then t[j] else (0, 0) from
      Fin.sum_univ_succ fun j : Fin (t.length + 1) =>
        if p (a :: t)[j] then (a :: t)[j] else (0, 0), List.filter_cons]
    cases h : p a
    · simpa only [Bool.false_eq_true, ↓reduceIte, Prod.mk_zero_zero, zero_add] using ih
    · simpa only [↓reduceIte, List.sum_cons, add_right_inj] using ih

/-- Every probability Lorenz polygon `L` admits a hull-equivalent polygon `W` with at most
`L.gens.length` strictly slope-ordered nonzero generators and a generator classification map `cls`
grouping the nonzero generators of `L` onto those of `W`. -/
theorem exists_strictSlope_equiv_lorenzPolygon (L : LorenzPolygon) :
    ∃ (W : LorenzPolygon) (cls : Fin L.gens.length → Option (Fin W.gens.length)),
      W.gens.length ≤ L.gens.length ∧
      W.hull = L.hull ∧
      (∀ i : Fin W.gens.length, W.gens[i] ≠ (0, 0)) ∧
      (∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) ∧
      (∀ j : Fin L.gens.length, cls j = none → L.gens[j] = (0, 0)) ∧
      (∀ k : Fin W.gens.length,
        ∑ j : Fin L.gens.length, (if cls j = some k then L.gens[j] else (0, 0)) = W.gens[k]) := by
  classical
  obtain ⟨s, hs_len, hs_prop, hs_mem, hs_sum, hs_pw, hs_supp, hs_filt⟩ :=
    exists_slopeSorted_nonzero_gens L
  cases hs_eq : s with
  | nil => exact absurd (congrArg Prod.fst (hs_eq ▸ hs_sum)) zero_ne_one
  | cons v₀ vs =>
    let groups := mergeSlopeGroups (v₀ :: vs)
    have hflat : groups.flatten = v₀ :: vs := mergeSlopeGroupsGo_flatten v₀ [v₀] vs
    have hv₀ := hs_prop v₀ (hs_eq ▸ List.mem_cons_self ..)
    have hprops := mergeSlopeGroupsGo_props v₀ [v₀] vs hv₀ (List.cons_ne_nil _ _)
      (fun w hw => (List.mem_singleton.mp hw).symm ▸ ⟨hv₀, det2_self _⟩)
      (fun w hw => hs_prop w (hs_eq ▸ List.mem_cons_of_mem v₀ hw))
      (List.pairwise_cons.mp (hs_eq ▸ hs_pw)).1 (List.pairwise_cons.mp (hs_eq ▸ hs_pw)).2
    have hG_sum : ∀ G ∈ groups, 0 ≤ G.sum.1 ∧ 0 ≤ G.sum.2 ∧ G.sum ≠ (0, 0) := fun G hG =>
      list_sum_nonneg_nonzero (hprops.1 G hG).1 (hprops.1 G hG).2.1
    let W : LorenzPolygon := ⟨groups.map List.sum,
      fun _ hw => (List.mem_map.mp hw).elim fun G ⟨hG, hEq⟩ =>
        hEq ▸ ⟨(hG_sum G hG).1, (hG_sum G hG).2.1⟩,
      by rw [← List.sum_flatten, hflat, ← hs_eq, hs_sum]⟩
    have hG_lt : ∀ {i j : Fin groups.length}, i < j → 0 < det2 groups[i].sum groups[j].sum :=
      fun hij => det2_sum_pos (hprops.1 _ (List.getElem_mem _)).1
        (hprops.1 _ (List.getElem_mem _)).1 (List.pairwise_iff_getElem.mp hprops.2 _ _ _ _ hij)
    have hdet_iff : ∀ (i k : Fin groups.length) {v}, v ∈ groups[i] →
        (det2 v groups[k].sum = 0 ↔ i = k) := fun i k v hv => by
      have h0 : det2 v groups[i].sum = 0 := (det2_sum_right _).trans <|
        List.sum_eq_zero fun _ hz => (List.mem_map.mp hz).elim fun _ ⟨hw, hEq⟩ =>
          hEq ▸ (hprops.1 _ (List.getElem_mem i.isLt)).2.2 v hv _ hw
      refine ⟨fun hk => by_contra fun hne => ?_, (· ▸ h0)⟩
      have hcol := det2_eq_zero_of_collinear_right ((hprops.1 _ (List.getElem_mem i.isLt)).2.1 v hv)
        (by rw [det2_symm, h0, neg_zero]) (by rw [det2_symm, hk, neg_zero])
      exact (lt_or_gt_of_ne hne).elim (fun h => (hG_lt h).ne' hcol)
        (fun h => (hG_lt h).ne' (by rw [det2_symm, hcol, neg_zero]))
    have hex : ∀ v ∈ L.gens, v ≠ (0, 0) → ∃ i : Fin groups.length, v ∈ groups[i] := fun v hv hne =>
      let ⟨_, hG, hvG⟩ := List.mem_flatten.mp (hflat.symm ▸ hs_eq ▸ hs_mem v hv hne)
      let ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hG; ⟨⟨idx, hidx⟩, hEq.symm ▸ hvG⟩
    let cls : Fin L.gens.length → Option (Fin W.gens.length) := fun j =>
      if h : L.gens[j] = (0, 0) then none
      else some ((hex L.gens[j] (List.getElem_mem j.isLt) h).choose.cast (List.length_map _).symm)
    refine ⟨W, cls, (List.length_map _).trans_le ((mergeSlopeGroupsGo_length_le v₀ [v₀] vs).trans
        (by simpa [hs_eq] using hs_len)), ?_,
      fun i => (List.getElem_map _ : W.gens[i] = _).symm ▸ (hG_sum _ (List.getElem_mem _)).2.2,
      fun i j hij => (by
        simpa only [W, Fin.getElem_fin, List.getElem_map, Fin.val_cast] using
          hG_lt (i := i.cast (List.length_map _)) (j := j.cast (List.length_map _)) hij),
      fun j hnone => by simpa [cls] using hnone, fun k => ?_⟩
    · exact (LorenzPolygon.hull_eq_iff_supportFn_eq W L).mpr fun u => by
        rw [LorenzPolygon.supportFn_eq_list_sum, ← hs_supp u, hs_eq, ← hflat,
          List.map_flatten, List.sum_flatten]
        simpa only [W, List.map_map, Function.comp_def, groups, mergeSlopeGroups] using
          congrArg List.sum (List.map_congr_left fun G hG => (collinear_group_supportFn_eq u
            (hprops.1 G hG).1 (hprops.1 G hG).2.1 (hprops.1 G hG).2.2).symm)
    · let kf : Fin groups.length := k.cast (List.length_map _)
      let q : ℝ × ℝ → Bool := fun v => decide (det2 v groups[kf].sum = 0)
      have hcongr : (∑ j : Fin L.gens.length, if cls j = some k then L.gens[j] else (0, 0)) =
          ∑ j : Fin L.gens.length, if q L.gens[j] then L.gens[j] else (0, 0) :=
        Finset.sum_congr rfl fun j _ => by
          by_cases h0 : L.gens[j] = (0, 0)
          · simp only [cls, h0, ↓reduceDIte, reduceCtorEq, ↓reduceIte, ite_self]
          · simp only [cls, q, h0, ↓reduceDIte, Option.some.injEq, decide_eq_true_eq,
              hdet_iff _ kf (hex L.gens[j] (List.getElem_mem j.isLt) h0).choose_spec,
              Fin.ext_iff, kf, Fin.val_cast]
      have hgs : ∀ p : ℝ × ℝ → Bool, ((groups.map (List.filter p)).map List.sum).sum =
          ∑ i : Fin groups.length, (groups[i].filter p).sum := fun p => by
        conv_lhs => rw [← List.ofFn_getElem (xs := groups)]
        rw [List.map_ofFn, List.map_ofFn, List.sum_ofFn]; rfl
      rw [hcongr, sum_fin_ite_eq_filter_sum L.gens q, ← hs_filt q,
        congrArg (List.filter q) (hs_eq.trans hflat.symm), List.filter_flatten, List.sum_flatten,
        hgs q, Finset.sum_eq_single kf, show W.gens[k] = groups[kf].sum from List.getElem_map _,
        List.filter_eq_self.mpr fun v hv => decide_eq_true ((hdet_iff kf kf hv).mpr rfl)]
      · exact fun i _ hi => (List.filter_eq_nil_iff.mpr fun v hv h =>
          hi ((hdet_iff i kf hv).mp (of_decide_eq_true h))) ▸ rfl
      · exact fun h => absurd (Finset.mem_univ kf) h

/-- An affine function `t ↦ a * t.1 + b * t.2 + c` on `ℝ²`. -/
structure AffineFun where
  /-- First coordinate coefficient. -/
  a : ℝ
  /-- Second coordinate coefficient. -/
  b : ℝ
  /-- Constant term. -/
  c : ℝ

/-- Evaluate an `AffineFun` at a point `t : ℝ × ℝ`. -/
@[expose] def AffineFun.eval (f : AffineFun) (t : ℝ × ℝ) : ℝ :=
  f.a * t.1 + f.b * t.2 + f.c

/-- Convert `f ≥ 0` to an `AffineHalfplane`. -/
@[expose] def AffineFun.toHalfplane (f : AffineFun) : AffineHalfplane :=
  ⟨f.a, f.b, f.c⟩

/-- Convert `f ≥ u` to an `AffineHalfplane`. -/
@[expose] def AffineFun.geHalfplane (f : AffineFun) (u : ℝ) : AffineHalfplane :=
  ⟨f.a, f.b, f.c - u⟩

/-- Membership characterization for `AffineFun.geHalfplane`. -/
@[simp, scoped grind =]
theorem AffineFun.mem_geHalfplane (f : AffineFun) (u : ℝ) (t : ℝ × ℝ) :
    (f.geHalfplane u).mem t ↔ u ≤ f.eval t := by
  simp only [AffineHalfplane.mem, geHalfplane, eval]
  constructor <;> intro h <;> linarith

/-- Constant affine functional `t ↦ c`. -/
@[expose] def AffineFun.const (c : ℝ) : AffineFun := ⟨0, 0, c⟩

/-- Three-term linear combination of affine functionals. -/
@[expose] def AffineFun.linComb3 (f₁ f₂ f₃ : AffineFun) (c₁ c₂ c₃ : ℝ) : AffineFun :=
  ⟨c₁ * f₁.a + c₂ * f₂.a + c₃ * f₃.a, c₁ * f₁.b + c₂ * f₂.b + c₃ * f₃.b,
   c₁ * f₁.c + c₂ * f₂.c + c₃ * f₃.c⟩

/-- Evaluation identity for `AffineFun.linComb3`. -/
theorem AffineFun.linComb3_eval (f₁ f₂ f₃ : AffineFun) (c₁ c₂ c₃ : ℝ) (t : ℝ × ℝ) :
    (AffineFun.linComb3 f₁ f₂ f₃ c₁ c₂ c₃).eval t =
      c₁ * f₁.eval t + c₂ * f₂.eval t + c₃ * f₃.eval t := by
  simp only [AffineFun.linComb3, AffineFun.eval]; ring

/-- Binary vertex coefficient vector for boundary vertex `m : Fin (2 * K)` of a strict-slope
Lorenz polygon with `K` generators. -/
@[expose] def polyVCoeff (K : ℕ) (m : Fin (2 * K)) (i : Fin K) : ℝ :=
  if m.val < K then (if i.val < m.val then 1 else 0)
  else (if m.val - K ≤ i.val then 1 else 0)

/-- Each `polyVCoeff` entry lies in `[0, 1]`. -/
theorem polyVCoeff_mem_Icc (K : ℕ) (m : Fin (2 * K)) (i : Fin K) :
    0 ≤ polyVCoeff K m i ∧ polyVCoeff K m i ≤ 1 := by
  unfold polyVCoeff; split_ifs <;> constructor <;> norm_num

/-- Next cyclic boundary index modulo `2 * K`. -/
@[expose] def polyNext (K : ℕ) (m : Fin (2 * K)) : Fin (2 * K) :=
  ⟨(m.val + 1) % (2 * K), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) m.isLt)⟩

/-- Previous cyclic boundary index modulo `2 * K`. -/
@[expose] def polyPrev (K : ℕ) (m : Fin (2 * K)) : Fin (2 * K) :=
  ⟨(m.val + 2 * K - 1) % (2 * K), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) m.isLt)⟩

private theorem polyPrev_val_zero {K : ℕ} (hK : 0 < K) :
    (polyPrev K ⟨0, by omega⟩).val = 2 * K - 1 := by
  simp only [polyPrev, zero_add]; exact Nat.mod_eq_of_lt (by omega)

private theorem polyPrev_val_pos {K : ℕ} {m : Fin (2 * K)} (hm : 0 < m.val) :
    (polyPrev K m).val = m.val - 1 := by
  simp only [polyPrev]
  rw [show m.val + 2 * K - 1 = (m.val - 1) + 2 * K by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private theorem polyNext_polyPrev (K : ℕ) (m : Fin (2 * K)) :
    polyNext K (polyPrev K m) = m := by
  have hK : 0 < K := by have := m.isLt; omega
  ext
  simp only [polyNext]
  by_cases hm0 : m.val = 0
  · have hm : m = ⟨0, by omega⟩ := Fin.ext hm0
    rw [hm, polyPrev_val_zero hK, show 2 * K - 1 + 1 = 2 * K by omega, Nat.mod_self]
  · rw [polyPrev_val_pos (by omega), show m.val - 1 + 1 = m.val by omega,
      Nat.mod_eq_of_lt m.isLt]

/-- Boundary vertex `m` of a strict-slope Lorenz polygon `W`. -/
@[expose] def polyVert (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ × ℝ :=
  ∑ i : Fin W.gens.length, polyVCoeff W.gens.length m i • W.gens[i]

/-- Oriented cyclic boundary edge vector `m` of `W`. -/
@[expose] def polyEdge (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ × ℝ :=
  if h : m.val < W.gens.length then W.gens[m.val] else -(W.gens[m.val - W.gens.length]'(by omega))

/-- Outward normal vector `(e.2, -e.1)` to boundary edge `m` of `W`. -/
@[expose] def polyNormOut (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) : ℝ × ℝ :=
  ((polyEdge W m).2, -(polyEdge W m).1)

private theorem polyEdge_add_length (W : LorenzPolygon) (k : Fin W.gens.length) :
    polyEdge W ⟨W.gens.length + k.val, by omega⟩ = -W.gens[k] := by
  unfold polyEdge
  have hnot : ¬(W.gens.length + k.val < W.gens.length) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 2; omega

/-- Opposite outward normal `K + k` equals the negation of outward normal `k`. -/
theorem polyNormOut_add_length (W : LorenzPolygon) (k : Fin W.gens.length) :
    polyNormOut W ⟨W.gens.length + k.val, by omega⟩ = -polyNormOut W ⟨k.val, by omega⟩ := by
  unfold polyNormOut
  rw [polyEdge_add_length]
  unfold polyEdge
  simp only [k.isLt, ↓reduceDIte]
  ext <;> simp only [Prod.fst_neg, Prod.snd_neg, neg_neg, Fin.getElem_fin]

private theorem polyEdge_prev_zero (W : LorenzPolygon) (hK : 0 < W.gens.length) :
    polyEdge W (polyPrev W.gens.length ⟨0, by omega⟩) =
      -(W.gens[W.gens.length - 1]'(by omega)) := by
  have hval := polyPrev_val_zero hK
  unfold polyEdge
  split_ifs with h
  · omega
  · congr 2; omega

private theorem polyEdge_prev_lt (W : LorenzPolygon) {n : ℕ} (hn0 : 0 < n)
    (hnK : n ≤ W.gens.length) :
    polyEdge W (polyPrev W.gens.length ⟨n, by omega⟩) = W.gens[n - 1]'(by omega) := by
  have hval := polyPrev_val_pos (K := W.gens.length) (m := ⟨n, by omega⟩) hn0
  dsimp only at hval
  unfold polyEdge
  split_ifs with h
  · congr 1
  · omega

private theorem polyEdge_prev_gt (W : LorenzPolygon) {n : ℕ} (hnK : W.gens.length < n)
    (hn2 : n < 2 * W.gens.length) :
    polyEdge W (polyPrev W.gens.length ⟨n, hn2⟩) =
      -(W.gens[n - 1 - W.gens.length]'(by omega)) := by
  have hval := polyPrev_val_pos (K := W.gens.length) (m := ⟨n, hn2⟩)
    (by change 0 < n; omega)
  dsimp only at hval
  unfold polyEdge
  split_ifs with h
  · omega
  · congr 2; omega

private theorem gen_ne_zero_of_strictSlope (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (i : Fin W.gens.length) : W.gens[i] ≠ (0, 0) := by
  intro h0
  have h1 := W.one_le_gens_length
  by_cases hlen : W.gens.length = 1
  · have hsum := W.sum_fin_gens
    rw [Finset.sum_eq_single i (fun j _ hj => absurd (Fin.ext (by omega)) hj)
        (fun h => absurd (Finset.mem_univ i) h), h0] at hsum
    exact zero_ne_one (congrArg Prod.fst hsum)
  · by_cases hi : i.val = 0
    · have h := hW_lt i ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
      rw [h0] at h; simp only [det2_def, zero_mul, sub_self, lt_self_iff_false] at h
    · have h := hW_lt ⟨0, by omega⟩ i (Fin.mk_lt_mk.mpr (by omega))
      rw [h0] at h; simp only [det2_def, mul_zero, sub_self, lt_self_iff_false] at h

private theorem polyNormOut_dot_gen (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (i : Fin W.gens.length) :
    dot2 (polyNormOut W m) W.gens[i] =
      if h : m.val < W.gens.length then det2 W.gens[i] W.gens[m.val]
      else det2 (W.gens[m.val - W.gens.length]'(by omega)) W.gens[i] := by
  unfold polyNormOut polyEdge
  split_ifs <;> simp only [dot2_def, det2_def, Prod.fst_neg, Prod.snd_neg] <;> ring

private theorem polyNormOut_coeff_term_nonpos (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) (i : Fin W.gens.length) {ci : ℝ} (hci : 0 ≤ ci ∧ ci ≤ 1) :
    dot2 (polyNormOut W m) ((ci - polyVCoeff W.gens.length m i) • W.gens[i]) ≤ 0 := by
  rw [dot2_smul_right, polyNormOut_dot_gen W m i]
  unfold polyVCoeff
  by_cases hm : m.val < W.gens.length
  · simp only [hm, ↓reduceIte, ↓reduceDIte]
    let jm : Fin W.gens.length := ⟨m.val, hm⟩
    by_cases hi : i.val < m.val
    · simp only [hi, ↓reduceIte]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hci.2]) (hW_lt i jm hi).le
    · simp only [hi, ↓reduceIte, sub_zero]
      rcases eq_or_lt_of_le (not_lt.mp hi) with heq | hgt
      · rw [show W.gens[i] = W.gens[m.val] by rw [Fin.getElem_fin]; congr 1; exact heq.symm,
          det2_self, mul_zero]
      · have hpos := hW_lt jm i hgt
        exact mul_nonpos_of_nonneg_of_nonpos hci.1
          (by simp only [det2_def, jm, Fin.getElem_fin] at hpos ⊢; linarith)
  · simp only [hm, ↓reduceIte, ↓reduceDIte]
    let jm : Fin W.gens.length := ⟨m.val - W.gens.length, by omega⟩
    by_cases hi : m.val - W.gens.length ≤ i.val
    · simp only [hi, ↓reduceIte]
      rcases eq_or_lt_of_le hi with heq | hgt
      · rw [show (W.gens[m.val - W.gens.length]'(by omega)) = W.gens[i] by congr 1,
          det2_self, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hci.2]) (hW_lt jm i hgt).le
    · simp only [hi, ↓reduceIte, sub_zero]
      have hpos := hW_lt i jm (not_le.mp hi)
      exact mul_nonpos_of_nonneg_of_nonpos hci.1
        (by simp only [det2_def, jm, Fin.getElem_fin] at hpos ⊢; linarith)

private theorem polyVCoeff_next_eq_of_ne {K : ℕ} (m : Fin (2 * K)) (i : Fin K)
    (hine : i.val ≠ (if m.val < K then m.val else m.val - K)) :
    polyVCoeff K (polyNext K m) i = polyVCoeff K m i := by
  have hK : 0 < K := by have := m.isLt; omega
  unfold polyVCoeff
  by_cases hm : m.val < K
  · simp only [hm, ↓reduceIte] at hine ⊢
    rw [show (polyNext K m).val = m.val + 1 from Nat.mod_eq_of_lt (by omega)]
    by_cases h2 : m.val + 1 < K
    · simp only [h2, show i.val < m.val + 1 ↔ i.val < m.val by omega, ↓reduceIte]
    · simp only [show m.val + 1 = K by omega, Nat.sub_self, Nat.zero_le,
        show i.val < m.val by omega, lt_irrefl, ↓reduceIte]
  · simp only [hm, ↓reduceIte] at hine ⊢
    by_cases hwrap : m.val + 1 = 2 * K
    · rw [show (polyNext K m).val = 0 by simp only [polyNext, hwrap, Nat.mod_self]]
      simp only [hK, Nat.not_lt_zero, show ¬(m.val - K ≤ i.val) by omega, ↓reduceIte]
    · rw [show (polyNext K m).val = m.val + 1 from Nat.mod_eq_of_lt (by omega)]
      simp only [show ¬(m.val + 1 < K) by omega,
        show m.val + 1 - K ≤ i.val ↔ m.val - K ≤ i.val by omega, ↓reduceIte]

private theorem polyVCoeff_next_at_edge {K : ℕ} (m : Fin (2 * K)) :
    let k : Fin K := ⟨if m.val < K then m.val else m.val - K, by split_ifs <;> omega⟩
    polyVCoeff K m k = (if m.val < K then 0 else 1) ∧
    polyVCoeff K (polyNext K m) k = (if m.val < K then 1 else 0) := by
  have hK : 0 < K := by have := m.isLt; omega
  intro k
  unfold polyVCoeff
  by_cases hm : m.val < K
  · refine ⟨by simp only [hm, k, ↓reduceIte, lt_irrefl], ?_⟩
    rw [show (polyNext K m).val = m.val + 1 from Nat.mod_eq_of_lt (by omega)]
    by_cases h2 : m.val + 1 < K
    · simp only [hm, h2, k, Nat.lt_succ_self, ↓reduceIte]
    · simp only [hm, show m.val + 1 = K by omega, Nat.sub_self, Nat.zero_le, k, lt_irrefl,
        ↓reduceIte]
  · refine ⟨by simp only [hm, k, ↓reduceIte, le_rfl], ?_⟩
    by_cases hwrap : m.val + 1 = 2 * K
    · rw [show (polyNext K m).val = 0 by simp only [polyNext, hwrap, Nat.mod_self]]
      simp only [hm, hK, Nat.not_lt_zero, ↓reduceIte]
    · rw [show (polyNext K m).val = m.val + 1 from Nat.mod_eq_of_lt (by omega)]
      simp only [hm, show ¬(m.val + 1 < K) by omega, k, show ¬(m.val + 1 - K ≤ m.val - K) by omega,
        ↓reduceIte]

/-- Every cyclic boundary vertex `polyVert W m` belongs to `W.hull`. -/
theorem polyVert_mem_hull (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    polyVert W m ∈ W.hull :=
  W.sum_smul_mem_hull (polyVCoeff_mem_Icc W.gens.length m)

/-- Consecutive cyclic boundary vertices differ by `polyEdge W m`. -/
theorem polyVert_next_sub_eq (W : LorenzPolygon) (m : Fin (2 * W.gens.length)) :
    polyVert W (polyNext W.gens.length m) - polyVert W m = polyEdge W m := by
  let K := W.gens.length
  let k : Fin K := ⟨if m.val < K then m.val else m.val - K, by split_ifs <;> omega⟩
  have hne : ∀ i : Fin K, i ≠ k →
      polyVCoeff K (polyNext K m) i • W.gens[i] - polyVCoeff K m i • W.gens[i] = 0 :=
    fun i hi => by
      rw [polyVCoeff_next_eq_of_ne m i (fun h => hi (Fin.ext h)), sub_self]
  unfold polyVert
  rw [← Finset.sum_sub_distrib,
    Finset.sum_eq_single k (fun i _ hi => hne i hi) (fun h => absurd (Finset.mem_univ k) h)]
  obtain ⟨h0, h1⟩ := polyVCoeff_next_at_edge m
  rw [h0, h1]
  unfold polyEdge
  by_cases hm : m.val < W.gens.length
  · simp only [hm, K, k, ↓reduceIte, ↓reduceDIte, one_smul, zero_smul, sub_zero, Fin.getElem_fin]
  · simp only [hm, K, k, ↓reduceIte, ↓reduceDIte, zero_smul, one_smul, zero_sub, Fin.getElem_fin]

/-- Outward edge normals support `W.hull` at the corresponding boundary vertex. -/
theorem polyNormOut_dot_sub_nonpos (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {r : ℝ × ℝ} (hr : r ∈ W.hull) :
    dot2 (polyNormOut W m) (r - polyVert W m) ≤ 0 := by
  rcases hr with ⟨c, hc, rfl⟩
  have hsub : (∑ i : Fin W.gens.length, c i • W.gens[i]) - polyVert W m =
      ∑ i : Fin W.gens.length, (c i - polyVCoeff W.gens.length m i) • W.gens[i] := by
    unfold polyVert; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hsub, dot2_sum_right]
  exact Finset.sum_nonpos fun i _ => polyNormOut_coeff_term_nonpos W hW_lt m i (hc i)

/-- The center `(1/2, 1/2)` lies strictly in the interior of every outward-normal half-plane. -/
theorem polyNormOut_center_pos (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    0 < dot2 (polyNormOut W m) (polyVert W m - (1 / 2, 1 / 2)) := by
  have hKpos : 0 < W.gens.length := by omega
  have ho : ((1 / 2 : ℝ), (1 / 2 : ℝ)) = ∑ i : Fin W.gens.length, (1 / 2 : ℝ) • W.gens[i] := by
    rw [← Finset.smul_sum, W.sum_fin_gens]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one]
  have hdiff : polyVert W m - (1 / 2, 1 / 2) =
      ∑ i : Fin W.gens.length, (polyVCoeff W.gens.length m i - 1 / 2) • W.gens[i] := by
    rw [ho]; unfold polyVert; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [hdiff, dot2_sum_right]
  refine Finset.sum_pos' (fun i _ => ?_) ?_
  · have hnp := polyNormOut_coeff_term_nonpos W hW_lt m i (ci := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [dot2_smul_right] at hnp ⊢; linarith
  · let idx : Fin W.gens.length := ⟨if m.val < W.gens.length then m.val else m.val - W.gens.length,
      by split_ifs <;> omega⟩
    let i₀ : Fin W.gens.length := if idx.val = 0 then ⟨1, by omega⟩ else ⟨0, hKpos⟩
    refine ⟨i₀, Finset.mem_univ i₀, ?_⟩
    rw [dot2_smul_right, polyNormOut_dot_gen W m i₀]
    unfold polyVCoeff
    by_cases hm : m.val < W.gens.length
    · by_cases hm0 : m.val = 0
      · have hi₀ : i₀ = ⟨1, by omega⟩ := by simp only [i₀, idx, hm0, hKpos, ↓reduceIte]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        rw [hi₀]
        simp only [hm0, hKpos, ↓reduceIte, ↓reduceDIte, show ¬(1 < 0) by omega,
          det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith
      · have hi₀ : i₀ = ⟨0, hKpos⟩ := by simp only [i₀, idx, hm, hm0, ↓reduceIte]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨m.val, hm⟩ (Fin.mk_lt_mk.mpr (by omega))
        rw [hi₀]
        simp only [hm, ↓reduceIte, ↓reduceDIte, show 0 < m.val by omega,
          det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith
    · by_cases hmk : m.val - W.gens.length = 0
      · have hi₀ : i₀ = ⟨1, by omega⟩ := by simp only [i₀, idx, hm, hmk, ↓reduceIte]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        rw [hi₀]
        simp only [hm, hmk, Nat.zero_le, ↓reduceIte, ↓reduceDIte,
          det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith
      · have hi₀ : i₀ = ⟨0, hKpos⟩ := by simp only [i₀, idx, hm, hmk, ↓reduceIte]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨m.val - W.gens.length, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        rw [hi₀]
        simp only [hm, ↓reduceIte, ↓reduceDIte,
          show ¬(m.val - W.gens.length ≤ 0) by omega, det2_def, Fin.getElem_fin] at hpos ⊢
        nlinarith

/-- Every boundary edge of a strict-slope polygon has strictly positive squared Euclidean
length. -/
theorem polyEdge_dot_self_pos (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    0 < dot2 (polyEdge W m) (polyEdge W m) := by
  have hpos_nz : ∀ v : ℝ × ℝ, v ≠ (0, 0) → 0 < dot2 v v := fun v hnz => by
    simp only [dot2_def]
    by_contra hle
    have h0 : v.1 * v.1 + v.2 * v.2 = 0 := le_antisymm (not_lt.mp hle) (by nlinarith)
    exact hnz (Prod.ext (by nlinarith) (by nlinarith))
  unfold polyEdge; split_ifs with hm
  · exact hpos_nz _ (gen_ne_zero_of_strictSlope W hW_lt ⟨m.val, hm⟩)
  · exact hpos_nz _ fun hneg => gen_ne_zero_of_strictSlope W hW_lt
      ⟨m.val - W.gens.length, by omega⟩
      (Prod.ext (neg_eq_zero.mp (congrArg Prod.fst hneg))
        (neg_eq_zero.mp (congrArg Prod.snd hneg)))

/-- Adjacent boundary edges make a strictly positive counterclockwise turn. -/
theorem polyEdge_prev_det2_pos (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) :
    0 < det2 (polyEdge W (polyPrev W.gens.length m)) (polyEdge W m) := by
  have hKpos : 0 < W.gens.length := by omega
  by_cases hm0 : m.val = 0
  · have hm : m = ⟨0, by omega⟩ := Fin.ext hm0
    rw [hm, polyEdge_prev_zero W hKpos]
    unfold polyEdge; simp only [hKpos, ↓reduceDIte, det2_def, Prod.fst_neg, Prod.snd_neg]
    have hpos := hW_lt ⟨0, hKpos⟩ ⟨W.gens.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
    simp only [det2_def, Fin.getElem_fin] at hpos; linarith
  · by_cases hmK : m.val < W.gens.length
    · rw [show m = ⟨m.val, m.isLt⟩ from rfl, polyEdge_prev_lt W (by omega) hmK.le]
      unfold polyEdge; simp only [hmK, ↓reduceDIte]
      exact hW_lt ⟨m.val - 1, by omega⟩ ⟨m.val, hmK⟩ (Fin.mk_lt_mk.mpr (by omega))
    · by_cases hmeq : m.val = W.gens.length
      · rw [show m = ⟨W.gens.length, by omega⟩ from Fin.ext hmeq,
          polyEdge_prev_lt W hKpos le_rfl]
        unfold polyEdge
        simp only [lt_irrefl, ↓reduceDIte, Nat.sub_self, det2_def, Prod.fst_neg, Prod.snd_neg]
        have hpos := hW_lt ⟨0, hKpos⟩ ⟨W.gens.length - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        simp only [det2_def, Fin.getElem_fin] at hpos; linarith
      · rw [show m = ⟨m.val, m.isLt⟩ from rfl, polyEdge_prev_gt W (by omega) m.isLt]
        unfold polyEdge; simp only [hmK, ↓reduceDIte, det2_def, Prod.fst_neg, Prod.snd_neg]
        have hpos := hW_lt ⟨m.val - 1 - W.gens.length, by omega⟩ ⟨m.val - W.gens.length, by omega⟩
          (Fin.mk_lt_mk.mpr (by omega))
        simp only [det2_def, Fin.getElem_fin] at hpos; linarith

/-- Shifting an outward-normal dot product from `polyPrev` to vertex `m`: since `polyNormOut` is
orthogonal to the previous edge, `⟨n_{prev}, r - v_m⟩ = ⟨n_{prev}, r - v_{prev}⟩`. -/
theorem polyNormOut_prev_sub_vert_eq (W : LorenzPolygon) (m : Fin (2 * W.gens.length))
    (r : ℝ × ℝ) :
    dot2 (polyNormOut W (polyPrev W.gens.length m)) (r - polyVert W m) =
      dot2 (polyNormOut W (polyPrev W.gens.length m))
        (r - polyVert W (polyPrev W.gens.length m)) := by
  have hvp : polyVert W m - polyVert W (polyPrev W.gens.length m) =
      polyEdge W (polyPrev W.gens.length m) := by
    have := polyVert_next_sub_eq W (polyPrev W.gens.length m)
    rwa [polyNext_polyPrev W.gens.length m] at this
  have hdiff : r - polyVert W (polyPrev W.gens.length m) =
      (r - polyVert W m) + polyEdge W (polyPrev W.gens.length m) := by
    ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      ← congrArg Prod.fst hvp, ← congrArg Prod.snd hvp] <;> ring
  have horth : dot2 (polyNormOut W (polyPrev W.gens.length m))
      (polyEdge W (polyPrev W.gens.length m)) = 0 := by
    unfold polyNormOut; simp only [dot2_def]; ring
  rw [hdiff, dot2_add_right, horth, add_zero]

private theorem poly_boundary_coeff_eq_of_ne (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {d : Fin W.gens.length → ℝ}
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1)
    (h0 : dot2 (polyNormOut W m) ((∑ i, d i • W.gens[i]) - polyVert W m) = 0)
    (i : Fin W.gens.length)
    (hi_ne : i.val ≠ (if m.val < W.gens.length then m.val else m.val - W.gens.length)) :
    d i = polyVCoeff W.gens.length m i := by
  let K := W.gens.length
  have hsub : (∑ j : Fin K, d j • W.gens[j]) - polyVert W m =
      ∑ j : Fin K, (d j - polyVCoeff K m j) • W.gens[j] := by
    unfold polyVert; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_smul _ _ _).symm
  rw [hsub, dot2_sum_right] at h0
  have hsum_neg : ∑ j : Fin K, -(dot2 (polyNormOut W m) ((d j - polyVCoeff K m j) • W.gens[j])) =
      0 := by rw [Finset.sum_neg_distrib, h0, neg_zero]
  have hi_zero : dot2 (polyNormOut W m) ((d i - polyVCoeff K m i) • W.gens[i]) = 0 := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      neg_nonneg.mpr (polyNormOut_coeff_term_nonpos W hW_lt m j (hd j))).mp hsum_neg i
      (Finset.mem_univ i)
    linarith
  rw [dot2_smul_right, polyNormOut_dot_gen W m i] at hi_zero
  have hdet_ne : (if h : m.val < W.gens.length then det2 W.gens[i] W.gens[m.val]
      else det2 (W.gens[m.val - W.gens.length]'(by omega)) W.gens[i]) ≠ 0 := by
    split_ifs with hm
    · simp only [hm, ↓reduceIte] at hi_ne
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · exact (hW_lt i ⟨m.val, hm⟩ hlt).ne'
      · have hpos := hW_lt ⟨m.val, hm⟩ i hgt
        simp only [det2_def, Fin.getElem_fin] at hpos ⊢
        linarith
    · simp only [hm, ↓reduceIte] at hi_ne
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · have hpos := hW_lt i ⟨m.val - W.gens.length, by omega⟩ hlt
        simp only [det2_def, Fin.getElem_fin] at hpos ⊢
        linarith
      · exact (hW_lt ⟨m.val - W.gens.length, by omega⟩ i hgt).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hi_zero).resolve_right hdet_ne)

/-- Every point on boundary edge `m` of a strict-slope Lorenz polygon `W` has its generator
coefficients interpolating linearly between vertex `m` and vertex `polyNext m`. -/
theorem poly_boundary_exists_seg (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {c : Fin W.gens.length → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (hbd : dot2 (polyNormOut W m) ((∑ i, c i • W.gens[i]) - polyVert W m) = 0) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      ∀ i, c i = (1 - s) * polyVCoeff W.gens.length m i +
        s * polyVCoeff W.gens.length (polyNext W.gens.length m) i := by
  let K := W.gens.length
  let kIdx : Fin K := ⟨if m.val < K then m.val else m.val - K, by split_ifs <;> omega⟩
  refine ⟨if m.val < K then c kIdx else 1 - c kIdx,
    by split_ifs <;> linarith [(hc kIdx).1, (hc kIdx).2],
    by split_ifs <;> linarith [(hc kIdx).1, (hc kIdx).2], fun i => ?_⟩
  by_cases hi : i = kIdx
  · subst hi
    obtain ⟨h0, h1⟩ := polyVCoeff_next_at_edge m
    rw [h0, h1]; split_ifs <;> ring
  · have hine : i.val ≠ (if m.val < K then m.val else m.val - K) := fun h => hi (Fin.ext h)
    rw [polyVCoeff_next_eq_of_ne m i hine,
      poly_boundary_coeff_eq_of_ne W hW_lt m hc hbd i hine]
    ring

/-- Every point on boundary edge `m` of a strict-slope Lorenz polygon `W` has a unique `[0, 1]`
generator-coefficient vector. -/
theorem poly_boundary_coeff_unique (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    (m : Fin (2 * W.gens.length)) {c c' : Fin W.gens.length → ℝ}
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (hc' : ∀ i, 0 ≤ c' i ∧ c' i ≤ 1)
    (hbd : dot2 (polyNormOut W m) ((∑ i, c i • W.gens[i]) - polyVert W m) = 0)
    (hsum_eq : (∑ i, c' i • W.gens[i]) = (∑ i, c i • W.gens[i])) : c' = c := by
  let K := W.gens.length
  let kIdx : Fin K := ⟨if m.val < K then m.val else m.val - K, by split_ifs <;> omega⟩
  have hfc := poly_boundary_coeff_eq_of_ne W hW_lt m hc hbd
  have hfc' := poly_boundary_coeff_eq_of_ne W hW_lt m hc' (hsum_eq ▸ hbd)
  ext i
  by_cases hi : i = kIdx
  · subst hi
    have hdiff0 : (c' kIdx - c kIdx) • W.gens[kIdx] = 0 := by
      have hsum_sub : ∑ j : Fin K, (c' j - c j) • W.gens[j] = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      rw [← hsum_sub]
      symm
      refine Finset.sum_eq_single kIdx (fun j _ hjk => ?_)
        (fun h => absurd (Finset.mem_univ _) h)
      have hjne : j.val ≠ (if m.val < K then m.val else m.val - K) := fun h => hjk (Fin.ext h)
      rw [hfc j hjne, hfc' j hjne, sub_self, zero_smul]
    by_contra hne
    have hsub_ne : c' kIdx - c kIdx ≠ 0 := sub_ne_zero.mpr hne
    exact gen_ne_zero_of_strictSlope W hW_lt kIdx (Prod.ext
      ((mul_eq_zero.mp (congrArg Prod.fst hdiff0)).resolve_left hsub_ne)
      ((mul_eq_zero.mp (congrArg Prod.snd hdiff0)).resolve_left hsub_ne))
  · exact (hfc' i fun h => hi (Fin.ext h)).trans (hfc i fun h => hi (Fin.ext h)).symm

/-- Cramer decomposition of any planar vector `u` in the rotated basis of two edges `e₁, e₂`. -/
theorem poly_cone_decomp (e₁ e₂ u : ℝ × ℝ) :
    det2 e₁ e₂ • u = dot2 u e₁ • (e₂.2, -e₂.1) + (-dot2 u e₂) • (e₁.2, -e₁.1) := by
  ext <;> simp only [det2_def, dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] <;> ring

private theorem poly_dir_zero_case (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {u : ℝ × ℝ} (hu : u ≠ (0, 0)) (i : Fin W.gens.length) (hi0 : dot2 u W.gens[i] = 0) :
    ∃ (m : Fin (2 * W.gens.length)) (c : ℝ), 0 < c ∧ u = c • polyNormOut W m := by
  have hnorm_pos : 0 < W.gens[i].1 ^ 2 + W.gens[i].2 ^ 2 := by
    by_contra hle
    exact gen_ne_zero_of_strictSlope W hW_lt i (Prod.ext (by nlinarith) (by nlinarith))
  let c : ℝ := det2 u W.gens[i] / (W.gens[i].1 ^ 2 + W.gens[i].2 ^ 2)
  have huc : u = c • polyNormOut W ⟨i.val, by omega⟩ := by
    simp only [dot2_def, Fin.getElem_fin] at hi0 hnorm_pos
    unfold polyNormOut polyEdge
    simp only [i.isLt, ↓reduceDIte]
    ext <;> simp only [c, det2_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Fin.getElem_fin] <;>
      field_simp [hnorm_pos.ne']
    · linear_combination W.gens[i.val].1 * hi0
    · linear_combination W.gens[i.val].2 * hi0
  rcases lt_or_gt_of_ne (fun h0 => hu (by rw [huc, h0, zero_smul]; rfl) : c ≠ 0) with hneg | hpos
  · exact ⟨⟨W.gens.length + i.val, by omega⟩, -c, by linarith, by
      rw [polyNormOut_add_length W i, neg_smul, smul_neg, neg_neg, huc]⟩
  · exact ⟨⟨i.val, by omega⟩, c, hpos, huc⟩

private theorem poly_dir_mono_pos (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {u : ℝ × ℝ} (hu : u.1 < 0 ∧ 0 < u.2) {i j : Fin W.gens.length} (hij : i < j)
    (hipos : 0 < dot2 u W.gens[i]) : 0 < dot2 u W.gens[j] := by
  have hlt := hW_lt i j hij
  have hid : W.gens[i].1 * dot2 u W.gens[j] - W.gens[j].1 * dot2 u W.gens[i] =
      u.2 * det2 W.gens[i] W.gens[j] := by simp only [dot2_def, det2_def]; ring
  by_cases hi10 : W.gens[i].1 = 0
  · have hj10 : W.gens[j].1 = 0 := by
      simp only [det2_def, hi10, zero_mul, zero_sub] at hlt
      nlinarith [W.gen_snd_nonneg i, W.gen_fst_nonneg j]
    have hj2p : 0 < W.gens[j].2 := lt_of_le_of_ne (W.gen_snd_nonneg j)
      fun h0 => gen_ne_zero_of_strictSlope W hW_lt j (Prod.ext hj10 h0.symm)
    simp only [dot2_def, hj10, mul_zero, zero_add]; exact mul_pos hu.2 hj2p
  · have hi1p : 0 < W.gens[i].1 := lt_of_le_of_ne (W.gen_fst_nonneg i) (Ne.symm hi10)
    nlinarith [W.gen_fst_nonneg j]

/-- Directional normal-cone partition of `ℝ² \ {0}` for a strict-slope Lorenz polygon: every
nonzero direction `u` either is a positive multiple of some outward edge normal `polyNormOut W m`
or lies strictly inside the open normal cone of some vertex `m`. -/
theorem poly_dir_region (W : LorenzPolygon)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j])
    {u : ℝ × ℝ} (hu : u ≠ (0, 0)) :
    (∃ (m : Fin (2 * W.gens.length)) (c : ℝ), 0 < c ∧ u = c • polyNormOut W m) ∨
    (∃ m : Fin (2 * W.gens.length),
      0 < dot2 u (polyEdge W (polyPrev W.gens.length m)) ∧
      dot2 u (polyEdge W m) < 0) := by
  set K := W.gens.length
  have hKpos : 0 < K := W.one_le_gens_length
  by_cases hzero : ∃ i : Fin K, dot2 u W.gens[i] = 0
  · obtain ⟨i, hi0⟩ := hzero; exact Or.inl (poly_dir_zero_case W hW_lt hu i hi0)
  push Not at hzero; right
  by_cases hall_neg : ∀ i : Fin K, dot2 u W.gens[i] < 0
  · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
    · rw [polyEdge_prev_zero W hKpos]
      have h := hall_neg ⟨K - 1, by omega⟩
      simp only [dot2_def, Prod.fst_neg, Prod.snd_neg, Fin.getElem_fin] at h ⊢
      linarith
    · unfold polyEdge
      simp only [show 0 < W.gens.length from hKpos, ↓reduceDIte]
      exact hall_neg ⟨0, hKpos⟩
  by_cases hall_pos : ∀ i : Fin K, 0 < dot2 u W.gens[i]
  · refine ⟨⟨K, by omega⟩, ?_, ?_⟩
    · rw [polyEdge_prev_lt W hKpos le_rfl]
      exact hall_pos ⟨K - 1, by omega⟩
    · have h := hall_pos ⟨0, hKpos⟩
      have he := polyEdge_add_length W ⟨0, hKpos⟩
      simp only [add_zero] at he
      rw [he]
      simp only [dot2_def, Prod.fst_neg, Prod.snd_neg, Fin.getElem_fin] at h ⊢
      linarith
  push Not at hall_neg hall_pos
  obtain ⟨iPos, hiPos⟩ := hall_neg
  obtain ⟨iNeg, hiNeg⟩ := hall_pos
  have hiPos' : 0 < dot2 u W.gens[iPos] := lt_of_le_of_ne hiPos (Ne.symm (hzero iPos))
  have hiNeg' : dot2 u W.gens[iNeg] < 0 := lt_of_le_of_ne hiNeg (hzero iNeg)
  have hfind : ∀ (v : ℝ × ℝ), (v.1 < 0 ∧ 0 < v.2) → (∀ i : Fin K, dot2 v W.gens[i] ≠ 0) →
      (∃ i : Fin K, 0 < dot2 v W.gens[i]) → (∃ i : Fin K, dot2 v W.gens[i] < 0) →
      ∃ k : Fin K, 0 < k.val ∧ dot2 v W.gens[(⟨k.val - 1, by omega⟩ : Fin K)] < 0 ∧
        0 < dot2 v W.gens[k] := fun v hv hv0 ⟨ip, hip⟩ ⟨in_, hin⟩ => by
    have hne : (Finset.univ.filter fun i : Fin K => 0 < dot2 v W.gens[i]).Nonempty :=
      ⟨ip, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip⟩⟩
    let k := (Finset.univ.filter fun i : Fin K => 0 < dot2 v W.gens[i]).min' hne
    have hk_pos : 0 < dot2 v W.gens[k] := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    have hk_gt0 : 0 < k.val := by
      by_contra h0
      have hk0 : k.val = 0 := by omega
      by_cases heq : in_ = k
      · rw [heq] at hin
        linarith
      · have hin0 : in_.val ≠ 0 := fun h => heq (Fin.ext (h.trans hk0.symm))
        have hlt : k < in_ := Fin.lt_def.mpr (by omega)
        linarith [poly_dir_mono_pos W hW_lt hv hlt hk_pos]
    refine ⟨k, hk_gt0, ?_, hk_pos⟩
    let km1 : Fin K := ⟨k.val - 1, by omega⟩
    by_contra hge
    have hpos' : 0 < dot2 v W.gens[km1] := lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (hv0 km1))
    have hle : k ≤ km1 := Finset.min'_le _ km1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos'⟩)
    have : k.val ≤ k.val - 1 := hle
    omega
  rcases opp_sign_of_dot2_pos_neg ⟨W.gen_fst_nonneg iPos, W.gen_snd_nonneg iPos⟩
      ⟨W.gen_fst_nonneg iNeg, W.gen_snd_nonneg iNeg⟩ hiPos' hiNeg' with hu_mix | hu_mix
  · obtain ⟨k, hk0, hprev_neg, hk_pos⟩ := hfind u hu_mix hzero ⟨iPos, hiPos'⟩ ⟨iNeg, hiNeg'⟩
    refine ⟨⟨K + k.val, by omega⟩, ?_, ?_⟩
    · rw [polyEdge_prev_gt W (by omega) (by omega)]
      have hidx : K + k.val - 1 - W.gens.length = k.val - 1 := by omega
      simp only [hidx, dot2_def, Prod.fst_neg, Prod.snd_neg, Fin.getElem_fin] at hprev_neg ⊢
      linarith
    · rw [polyEdge_add_length W k]
      simp only [dot2_def, Prod.fst_neg, Prod.snd_neg] at hk_pos ⊢
      linarith
  · obtain ⟨k, hk0, hprev_neg, hk_pos⟩ := hfind (-u.1, -u.2) ⟨by linarith, by linarith⟩
      (fun i h => hzero i (by simp only [dot2_def] at h ⊢; linarith))
      ⟨iNeg, by simp only [dot2_def] at hiNeg' ⊢; linarith⟩
      ⟨iPos, by simp only [dot2_def] at hiPos' ⊢; linarith⟩
    refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
    · rw [polyEdge_prev_lt W hk0 k.isLt.le]
      simp only [dot2_def, Fin.getElem_fin] at hprev_neg ⊢
      linarith
    · unfold polyEdge
      simp only [show k.val < W.gens.length from k.isLt, ↓reduceDIte, dot2_def,
        Fin.getElem_fin] at hk_pos ⊢
      linarith

/-- Outward-normal half-plane characterization of the hull of a strictly slope-ordered Lorenz
polygon with at least two generators. -/
theorem poly_hull_iff_normOut (W : LorenzPolygon) (hK : 2 ≤ W.gens.length)
    (hW_lt : ∀ i j : Fin W.gens.length, i < j → 0 < det2 W.gens[i] W.gens[j]) (p : ℝ × ℝ) :
    p ∈ W.hull ↔ ∀ m : Fin (2 * W.gens.length), dot2 (polyNormOut W m) (p - polyVert W m) ≤ 0 := by
  constructor
  · exact fun hp m => polyNormOut_dot_sub_nonpos W hW_lt m hp
  · intro hall
    rw [W.mem_hull_iff_forall_dot2_le]
    intro u
    by_cases hu : u = (0, 0)
    · rw [hu]; simp only [dot2_def, zero_mul, add_zero]
      exact Finset.sum_nonneg fun _ _ => le_max_left _ _
    · rcases poly_dir_region W hW_lt hu with ⟨m, c, hc, rfl⟩ | ⟨m, h1, h2⟩
      · have hle := hall m
        have hv := W.dot2_le_supportFn (polyVert_mem_hull W m) (c • polyNormOut W m)
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at hle hv ⊢
        nlinarith
      · have hdet_pos := polyEdge_prev_det2_pos W hK hW_lt m
        have hdec := poly_cone_decomp (polyEdge W (polyPrev W.gens.length m)) (polyEdge W m) u
        have hle_p : dot2 (polyNormOut W (polyPrev W.gens.length m))
            (p - polyVert W m) ≤ 0 := by
          rw [polyNormOut_prev_sub_vert_eq W m p]
          exact hall (polyPrev W.gens.length m)
        have hdot_le_v : dot2 u (p - polyVert W m) ≤ 0 := by
          have hmul : det2 (polyEdge W (polyPrev W.gens.length m)) (polyEdge W m) *
              dot2 u (p - polyVert W m) =
              dot2 u (polyEdge W (polyPrev W.gens.length m)) *
                dot2 (polyNormOut W m) (p - polyVert W m) +
              (-dot2 u (polyEdge W m)) *
                dot2 (polyNormOut W (polyPrev W.gens.length m)) (p - polyVert W m) := by
            have hfst := congrArg Prod.fst hdec; have hsnd := congrArg Prod.snd hdec
            unfold polyNormOut
            simp only [dot2_def, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
              smul_eq_mul] at hfst hsnd ⊢
            linear_combination (p - polyVert W m).1 * hfst + (p - polyVert W m).2 * hsnd
          refine nonpos_of_mul_nonpos_right ?_ hdet_pos
          rw [hmul]
          nlinarith [hall m]
        have hv := W.dot2_le_supportFn (polyVert_mem_hull W m) u
        simp only [dot2_def, Prod.fst_sub, Prod.snd_sub] at hdot_le_v hv ⊢; linarith

end Cslib.Analysis.Convex.LorenzHull
