/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Barycentric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unoriented Triangles, Visibility Descent, and Unblocked Midpoint Rays

Internal ray-visibility machinery for the planar straight-line Euler bound in
`CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`: defines orientation-free
closed triangles (`triSet`), proves sub-triangle exclusion and midpoint splitting, and runs a
finite-vertex visibility descent from the midpoint of an edge to construct a vertex strictly in the
left half-plane whose segment from the midpoint crosses neither vertices nor edges
(`exists_unblocked_ray_from_mid`).

## Main definitions

* `Cslib.Incidence.PlanarEuler.triSet`: closed triangle `a, b, c` normalized to positive
  orientation.

## Main results

* `Cslib.Incidence.PlanarEuler.exists_unblocked_ray_from_mid`: given an edge `(u, v)` and any
  vertex strictly to its left, there is a vertex `w` strictly to the left whose open segment from
  `midC (p u) (p v)` avoids all vertices and graph edges.
* `Cslib.Incidence.PlanarEuler.triSet_split_mid`: splitting a triangle along the median from `w` to
  the midpoint of `(u, v)` covers `triSet u v w`.
* `Cslib.Incidence.PlanarEuler.tri_strict_inter_vertex_mem`: an edge meeting the strict interior of
  a triangle without crossing sides `ab` or `bc` has an endpoint in `closedTri a b c \ {a, b, c}`.
* `Cslib.Incidence.PlanarEuler.tri_boundary_ac_no_cross`: an edge cannot cross side `ac` of an
  empty triangle without crossing sides `ab` or `bc`.

## Implementation notes

* The visibility descent (`exists_unblocked_ray_in_tri`) inducts on the number of vertices inside
  the current wedge `triSet m r (p a)`, maintaining an unobstructed prefix `openSegC m r` and
  shrinking the wedge strictly at every blocking edge.
-/

namespace Cslib.Incidence.PlanarEuler

/-! ### Unoriented triangles (`triSet`) and sub-triangle exclusion -/

/-- Closed triangle on `a, b, c : ℂ`, automatically oriented positively. -/
@[expose] public noncomputable def triSet (a b c : ℂ) : Set ℂ :=
  if 0 ≤ zcross (b - a) (c - a) then closedTri a b c else closedTri a c b

private theorem zcross_swap_pos {a b c : ℂ} (h : ¬ 0 ≤ zcross (b - a) (c - a)) :
    0 < zcross (c - a) (b - a) := by
  rw [zcross_antisymm]
  linarith only [not_le.mp h]

private theorem a_mem_triSet {a b c : ℂ} : a ∈ triSet a b c := by
  dsimp only [triSet]
  split_ifs with h
  · exact left_mem_closedTri h
  · exact left_mem_closedTri (zcross_swap_pos h).le

private theorem c_mem_triSet {a b c : ℂ} : c ∈ triSet a b c := by
  dsimp only [triSet]
  split_ifs with h
  · exact right_mem_closedTri h
  · exact mid_mem_closedTri (zcross_swap_pos h).le

private theorem triSet_convex {a b c x y : ℂ} (hx : x ∈ triSet a b c) (hy : y ∈ triSet a b c)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y ∈ triSet a b c := by
  dsimp only [triSet] at hx hy ⊢
  split_ifs at hx hy ⊢ <;> exact closedTri_convex hx hy ht0 ht1

/-- Any nondegenerate sub-triangle with vertices in `triSet a b c` is contained in
`triSet a b c`. -/
public theorem triSet_subset_of_vertices {a b c x y z : ℂ} (hΔ : zcross (y - x) (z - x) ≠ 0)
    (hx : x ∈ triSet a b c) (hy : y ∈ triSet a b c) (hz : z ∈ triSet a b c) :
    triSet x y z ⊆ triSet a b c := by
  have sub_tri {u v : ℂ} (huv : 0 < zcross (u - x) (v - x))
      (hu : u ∈ triSet a b c) (hv : v ∈ triSet a b c) : closedTri x u v ⊆ triSet a b c := by
    dsimp only [triSet] at hx hu hv ⊢
    split_ifs at hx hu hv ⊢ <;> exact closedTri_subset_of_vertices huv hx hu hv
  dsimp only [triSet]
  by_cases h2 : 0 ≤ zcross (y - x) (z - x)
  · rw [ite_eq_left h2]
    exact sub_tri (lt_of_le_of_ne h2 hΔ.symm) hy hz
  · rw [ite_eq_right h2]
    exact sub_tri (zcross_swap_pos h2) hz hy

/-- Swapping `b` and `c` leaves a nondegenerate `triSet a b c` unchanged. -/
public theorem triSet_swap_bc {a b c : ℂ} (h : zcross (b - a) (c - a) ≠ 0) :
    triSet a c b = triSet a b c := by
  dsimp only [triSet]
  by_cases h1 : 0 ≤ zcross (b - a) (c - a)
  · have h2 : ¬ 0 ≤ zcross (c - a) (b - a) := by
      rw [zcross_antisymm]
      linarith only [lt_of_le_of_ne h1 h.symm]
    rw [ite_eq_right h2, ite_eq_left h1]
  · rw [ite_eq_left (zcross_swap_pos h1).le, ite_eq_right h1]

/-- If `x, y ∈ triSet a b c` are distinct from `c`, then `c ∉ triSet a x y`. -/
public theorem not_c_mem_triSet_of_sub {a b c x y : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hxy : zcross (x - a) (y - a) ≠ 0)
    (hx : x ∈ triSet a b c) (hy : y ∈ triSet a b c) (hxc : x ≠ c) (hyc : y ≠ c) :
    c ∉ triSet a x y := by
  wlog hpos_xy : 0 ≤ zcross (x - a) (y - a) generalizing x y with hW
  · rw [← triSet_swap_bc hxy]
    exact hW (zcross_antisymm (x - a) (y - a) ▸ neg_ne_zero.mpr hxy) hy hx hyc hxc
      (zcross_swap_pos hpos_xy).le
  have lt1_of_triSet {p : ℂ} (hp : p ∈ triSet a b c) (hpc : p ≠ c) : baryC a b c p < 1 := by
    dsimp only [triSet] at hp
    split_ifs at hp with h1
    · obtain ⟨hA, hB, _⟩ := (mem_closedTri_iff_bary (lt_of_le_of_ne h1 hΔ.symm)).mp hp
      have hsum : baryA a b c p + baryB a b c p + baryC a b c p = 1 := by
        dsimp only [baryA]
        ring
      refine lt_of_le_of_ne (by linarith only [hA, hB, hsum]) fun heq =>
        hpc (bary_eq_c hΔ (by linarith only [hA, hB, hsum, heq])
          (by linarith only [hA, hB, hsum, heq]))
    · have hpos := zcross_swap_pos h1
      obtain ⟨hA, _, hC⟩ := (mem_closedTri_iff_bary hpos).mp hp
      have hsum : baryA a c b p + baryB a c b p + baryC a c b p = 1 := by
        dsimp only [baryA]
        ring
      have heq_bc : baryB a c b p = baryC a b c p := by
        dsimp only [baryB, baryC]
        rw [zcross_antisymm (b - a) (p - a), zcross_antisymm (b - a) (c - a), neg_div_neg_eq]
      refine lt_of_le_of_ne (by linarith only [hA, hC, hsum, heq_bc]) fun heq =>
        hpc (bary_eq_b hpos.ne' (by linarith only [hA, hC, hsum, heq_bc, heq])
          (by linarith only [hA, hC, hsum, heq_bc, heq]))
  have hxy_pos : 0 < zcross (x - a) (y - a) := lt_of_le_of_ne hpos_xy hxy.symm
  intro hc
  rw [triSet, ite_eq_left hpos_xy] at hc
  obtain ⟨hA, hB, hC⟩ := (mem_closedTri_iff_bary hxy_pos).mp hc
  have hnum := zcross_bary_sub hxy_pos.ne' (b - a) a c
  simp only [sub_self, zcross_zero_right, mul_zero, zero_add] at hnum
  have hlin : 1 = baryB a x y c * baryC a b c x + baryC a x y c * baryC a b c y := by
    have h1 := congrArg (· / zcross (b - a) (c - a)) hnum
    rw [div_self hΔ, add_div, mul_div_assoc, mul_div_assoc] at h1
    exact h1
  have hsum : baryA a x y c + baryB a x y c + baryC a x y c = 1 := by
    dsimp only [baryA]
    ring
  have hxlt := lt1_of_triSet hx hxc
  have hylt := lt1_of_triSet hy hyc
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · rcases eq_or_lt_of_le hC with hC0 | hCpos
    · rw [← hB0, ← hC0, zero_mul, zero_mul, add_zero] at hlin
      linarith only [hlin]
    · have h1 := mul_lt_mul_of_pos_left hylt hCpos
      rw [mul_one] at h1
      rw [← hB0, zero_mul, zero_add] at hlin
      linarith only [h1, hlin, hsum, hA, hB0]
  · have h1 := mul_lt_mul_of_pos_left hxlt hBpos
    have h2 := mul_le_mul_of_nonneg_left hylt.le hC
    rw [mul_one] at h1 h2
    linarith only [h1, h2, hlin, hsum, hA]

/-- If `r ∈ openSegC a z` and `(a, r, c)` is nondegenerate, then `z ∉ triSet a r c`. -/
public theorem not_z_mem_triSet_of_subseg {a r c z : ℂ} (hrc : zcross (r - a) (c - a) ≠ 0)
    (hr : r ∈ openSegC a z) : z ∉ triSet a r c := by
  rcases hr with ⟨t, ht0, ht1, hr_eq⟩
  have hz1 : z - r = (((1 - t) / t : ℝ) : ℂ) * (r - a) := by
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ht0.ne')
    have hmul : (t : ℂ) * (((1 - t) / t : ℝ) : ℂ) = ((1 - t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, mul_div_cancel₀ _ ht0.ne']
    rw [← mul_assoc, hmul, hr_eq]
    push_cast
    ring
  have hzc_eq : zcross (c - r) (z - r) = -((1 - t) / t) * zcross (r - a) (c - a) := by
    rw [hz1, show c - r = (c - a) - (r - a) by ring, zcross_real_mul_right, zcross_sub_left,
      zcross_self, sub_zero, zcross_antisymm (r - a) (c - a)]
    ring
  have hfac : 0 < (1 - t) / t := div_pos (sub_pos.mpr ht1) ht0
  intro hz
  dsimp only [triSet] at hz
  split_ifs at hz with hpos
  · have hpos' : 0 < zcross (r - a) (c - a) := lt_of_le_of_ne hpos hrc.symm
    nlinarith only [hfac, hpos', hz.2.1, hzc_eq]
  · have hneg' : zcross (r - a) (c - a) < 0 := lt_of_not_ge hpos
    have hle := hz.2.1
    rw [zcross_sub_swap, hzc_eq] at hle
    nlinarith only [hfac, hneg', hle]

private theorem triSet_cross_endpoints {a b c x y q z : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hxy : x ≠ y)
    (hz : z ∈ triSet a b c) (hza : z ≠ a) (hzb : z ≠ b) (hz_not_ab : z ∉ openSegC a b)
    (hqaz : q ∈ openSegC a z) (hqxy : q ∈ openSegC x y)
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ triSet a b c \ {a, b, c})
    (hy_not : y ∉ triSet a b c \ {a, b, c})
    (hxb : x ≠ b) (hyb : y ≠ b) :
    x = a ∨ y = a ∨ x = c ∨ y = c := by
  have hseg_bary {a' b' c' v : ℂ} (hpos : 0 < zcross (b' - a') (c' - a'))
      (hz' : z ∈ closedTri a' b' c') (hqv : q ∈ openSegC v z)
      (hvc : (v = a' ∧ 0 < baryC a' b' c' z) ∨ (v = c' ∧ 0 < baryA a' b' c' z)) :
      q ∈ closedTri a' b' c' ∧ 0 < baryA a' b' c' q ∧ 0 < baryC a' b' c' q := by
    rcases hqv with ⟨t, ht0, ht1, rfl⟩
    obtain ⟨hzA, hzB, hzC⟩ := (mem_closedTri_iff_bary hpos).mp hz'
    have hqA : 0 < baryA a' b' c' (((1 - t : ℝ) : ℂ) * v + (t : ℂ) * z) := by
      rw [baryA_combo]
      rcases hvc with ⟨rfl, _⟩ | ⟨rfl, hzAp⟩
      · rw [baryA_self_a, mul_one]
        nlinarith only [ht0, ht1, hzA]
      · rw [baryA_self_c hpos.ne', mul_zero, zero_add]
        exact mul_pos ht0 hzAp
    have hqB : 0 ≤ baryB a' b' c' (((1 - t : ℝ) : ℂ) * v + (t : ℂ) * z) := by
      have hvB : baryB a' b' c' v = 0 := by
        rcases hvc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      rw [baryB_combo, hvB, mul_zero, zero_add]
      exact mul_nonneg ht0.le hzB
    have hqC : 0 < baryC a' b' c' (((1 - t : ℝ) : ℂ) * v + (t : ℂ) * z) := by
      rw [baryC_combo]
      rcases hvc with ⟨rfl, hzCp⟩ | ⟨rfl, _⟩
      · rw [baryC_self_a, mul_zero, zero_add]
        exact mul_pos ht0 hzCp
      · rw [baryC_self_c hpos.ne', mul_one]
        nlinarith only [ht0, ht1, hzC]
    exact ⟨(mem_closedTri_iff_bary hpos).mpr ⟨hqA.le, hqB, hqC.le⟩, hqA, hqC⟩
  dsimp only [triSet] at hz hx_not hy_not
  split_ifs at hz hx_not hy_not with hpos
  · have hpos' := lt_of_le_of_ne hpos hΔ.symm
    obtain ⟨hq_tri, hqA, hqC⟩ :=
      hseg_bary hpos' hz hqaz (Or.inl ⟨rfl, baryC_pos_of_not_edge_ab hpos' hz hza hzb hz_not_ab⟩)
    exact tri_cross_endpoints hpos' hxy hdisjAB hdisjBC ha_not hb_not hc_not
      hx_not hy_not hxb hyb hq_tri hqA hqC hqxy
  · have hpos_cba : 0 < zcross (b - c) (a - c) := by
      rw [zcross_tri_rot]
      exact zcross_swap_pos hpos
    rw [closedTri_rot_eq a c b] at hz hx_not hy_not
    obtain ⟨hq_tri, hqA, hqC⟩ := hseg_bary hpos_cba hz hqaz
      (Or.inr ⟨rfl, baryA_pos_of_not_edge_bc hpos_cba hz hzb hza (openSegC_symm a b ▸ hz_not_ab)⟩)
    have hnot_swap {w : ℂ} (hw : w ∉ closedTri c b a \ {a, b, c}) :
        w ∉ closedTri c b a \ {c, b, a} := fun ⟨h1, h2⟩ => hw ⟨h1, by
      rintro (rfl | rfl | rfl) <;> simp at h2⟩
    rcases tri_cross_endpoints hpos_cba hxy
        (openSegC_symm c b ▸ hdisjBC) (openSegC_symm b a ▸ hdisjAB)
        hc_not hb_not ha_not (hnot_swap hx_not) (hnot_swap hy_not) hxb hyb hq_tri hqA hqC hqxy
      with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

private theorem leftHalf_of_mem_triSet {u v m r a q : ℂ}
    (hm : m = midC u v) (hΔ : zcross (r - m) (a - m) ≠ 0)
    (hr : 0 < zcross (v - u) (r - u)) (ha : 0 < zcross (v - u) (a - u))
    (hq : q ∈ triSet m r a) (hqm : q ≠ m) :
    0 < zcross (v - u) (q - u) := by
  wlog hpos : 0 ≤ zcross (r - m) (a - m) generalizing r a with hW
  · rw [← triSet_swap_bc hΔ] at hq
    exact hW (zcross_antisymm (r - m) (a - m) ▸ neg_ne_zero.mpr hΔ) ha hr hq
      (zcross_swap_pos hpos).le
  have hΔ' : 0 < zcross (r - m) (a - m) := lt_of_le_of_ne hpos hΔ.symm
  rw [triSet, ite_eq_left hpos] at hq
  obtain ⟨_, hB, hC⟩ := (mem_closedTri_iff_bary hΔ').mp hq
  have hm0 : zcross (v - u) (m - u) = 0 := hm ▸ zcross_mid_zero u v
  rw [zcross_bary_sub hΔ'.ne' (v - u) u q, hm0, mul_zero, zero_add]
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · rcases eq_or_lt_of_le hC with hC0 | hCpos
    · exact False.elim (hqm (bary_eq_a hΔ'.ne' hB0.symm hC0.symm))
    · rw [← hB0, zero_mul, zero_add]
      exact mul_pos hCpos ha
  · exact add_pos_of_pos_of_nonneg (mul_pos hBpos hr) (mul_nonneg hC ha.le)

private theorem zcross_seg_collinear {m a b q : ℂ}
    (hqma : q ∈ openSegC m a) (hqab : q ∈ openSegC a b) :
    zcross (a - m) (b - m) = 0 := by
  rcases hqma with ⟨t, _, _, hteq⟩
  rcases hqab with ⟨s, hs0, _, hseq⟩
  have hdiff : ((1 - t : ℝ) : ℂ) * (m - a) = (s : ℂ) * (b - a) := by
    have h1 : q - a = ((1 - t : ℝ) : ℂ) * (m - a) := by
      rw [hteq]
      push_cast
      ring
    exact h1.symm.trans (openSegC_sub_left hseq)
  have hz0 : s * zcross (a - m) (b - a) = 0 := by
    have hcon := congrArg (zcross (a - m)) hdiff
    rw [show m - a = -(a - m) by ring] at hcon
    simp only [zcross_real_mul_right, zcross_neg_right, zcross_self, neg_zero, mul_zero] at hcon
    exact hcon.symm
  have hba : zcross (a - m) (b - a) = 0 := (mul_eq_zero.mp hz0).resolve_left hs0.ne'
  rw [show b - m = (b - a) + (a - m) by ring, zcross_add_right, hba, zcross_self, add_zero]

/-! ### Disjoint-edge ray helpers and visibility descent -/

section DisjointEdges

variable {V : Type*} {H : SimpleGraph V}

/-- Complex-segment form of `HasDisjointEdges`. -/
public theorem openSegC_disjoint_of_adj (D : StraightLineDrawing V H) (hdisj : HasDisjointEdges D)
    {c₁ d₁ c₂ d₂ : V} (h1 : H.Adj c₁ d₁) (h2 : H.Adj c₂ d₂) (hne : s(c₁, d₁) ≠ s(c₂, d₂)) :
    Disjoint (openSegC (zpos D.pos c₁) (zpos D.pos d₁))
      (openSegC (zpos D.pos c₂) (zpos D.pos d₂)) :=
  Set.disjoint_left.mpr fun _ hq1 hq2 =>
    Set.disjoint_left.mp (hdisj c₁ d₁ c₂ d₂ h1 h2 hne)
      ((mem_openSegC_iff_openSegment _ _ _).mp hq1) ((mem_openSegC_iff_openSegment _ _ _).mp hq2)

/-- Every edge distinct from `(u, v)` is disjoint from either half-edge `(u, midC)` or
`(v, midC)`. -/
public theorem openSegC_disjoint_mid_side (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v a' c d : V} (huv : H.Adj u v) (ha' : a' = u ∨ a' = v)
    (hcd : H.Adj c d) (hsne : s(c, d) ≠ s(u, v)) :
    Disjoint (openSegC (zpos D.pos c) (zpos D.pos d))
      (openSegC (zpos D.pos a') (midC (zpos D.pos u) (zpos D.pos v))) := by
  have hm_seg := midC_mem_openSegC (zpos D.pos u) (zpos D.pos v)
  rcases ha' with ha'u | ha'v
  · rw [ha'u]
    exact (openSegC_disjoint_of_adj D hdisj hcd huv hsne).mono_right (openSegC_left_sub hm_seg)
  · rw [ha'v]
    exact (openSegC_symm (zpos D.pos u) (zpos D.pos v) ▸
      openSegC_disjoint_of_adj D hdisj hcd huv hsne).mono_right
      (openSegC_left_sub (openSegC_symm (zpos D.pos u) (zpos D.pos v) ▸ hm_seg))

/-- If a ray from `m ∈ openSegC (p u) (p v)` into the strict left half-plane meets an edge `(c, d)`,
then `m` cannot lie on `openSegC (p c) (p d)`. -/
public theorem notMem_openSegC_of_mid_ray (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v c d : V} {m b : ℂ} (huv : H.Adj u v)
    (hm_seg : m ∈ openSegC (zpos D.pos u) (zpos D.pos v))
    (hb : 0 < zcross (zpos D.pos v - zpos D.pos u) (b - zpos D.pos u))
    (hcd : H.Adj c d) (hnd : ¬ Disjoint (openSegC m b) (openSegC (zpos D.pos c) (zpos D.pos d))) :
    m ∉ openSegC (zpos D.pos c) (zpos D.pos d) := by
  let p := zpos D.pos
  intro hmcd
  have hsne : s(c, d) ≠ s(u, v) := fun heq => by
    rcases Set.not_disjoint_iff.mp hnd with ⟨q, ⟨t, ht0, _, rfl⟩, hqcd⟩
    have hquv : ((1 - t : ℝ) : ℂ) * m + (t : ℂ) * b ∈ openSegC (p u) (p v) :=
      (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hqcd)
        (fun ⟨h1, h2⟩ => openSegC_symm _ _ ▸ h1 ▸ h2 ▸ hqcd)
    have hz0 := zcross_of_mem_openSegC hquv
    rw [zcross_sub_combo, zcross_of_mem_openSegC hm_seg, mul_zero, zero_add] at hz0
    exact (mul_pos ht0 hb).ne' hz0
  exact Set.disjoint_left.mp (openSegC_disjoint_of_adj D hdisj hcd huv hsne) hmcd hm_seg

/-- An edge `(c, d)` crossing a vertex-free segment `openSegC m q` at `r` cannot be collinear with
`m` and `r`, so `zcross (r - m) (p a - m) ≠ 0` for either endpoint `a ∈ {c, d}`. -/
public theorem zcross_sub_edge_endpoint_ne_zero (D : StraightLineDrawing V H) {m q r : ℂ}
    {a c d : V} (hcd : H.Adj c d) (ha : a = c ∨ a = d) (hmq : m ≠ q) (hrmq : r ∈ openSegC m q)
    (hrcd : r ∈ openSegC (zpos D.pos c) (zpos D.pos d))
    (hm_not_v : ∀ x : V, m ≠ zpos D.pos x)
    (hno_v : ∀ x : V, zpos D.pos x ∉ openSegC m q)
    (hm_not_edge : m ∉ openSegC (zpos D.pos c) (zpos D.pos d))
    (hq_not_edge : q ∉ openSegC (zpos D.pos c) (zpos D.pos d)) :
    zcross (r - m) (zpos D.pos a - m) ≠ 0 := by
  let p := zpos D.pos
  intro hz0
  have hfa : zcross (q - m) (p a - m) = 0 := by
    rcases hrmq with ⟨t, ht0, _, hreq⟩
    rw [openSegC_sub_left hreq, zcross_real_mul_left] at hz0
    exact (mul_eq_zero.mp hz0).resolve_left ht0.ne'
  have hother {a' b' : V} (hrab : r ∈ openSegC (p a') (p b'))
      (hza : zcross (q - m) (p a' - m) = 0) : zcross (q - m) (p b' - m) = 0 := by
    rcases hrab with ⟨s, hs0, _, hrs⟩
    have hz_r : zcross (q - m) (r - m) = 0 := zcross_of_mem_openSegC hrmq
    rw [hrs, zcross_sub_combo, hza, mul_zero, zero_add] at hz_r
    exact (mul_eq_zero.mp hz_r).resolve_left hs0.ne'
  have ⟨hc_col, hd_col⟩ : zcross (q - m) (p c - m) = 0 ∧ zcross (q - m) (p d - m) = 0 :=
    ha.elim (fun h => ⟨h ▸ hfa, hother hrcd (h ▸ hfa)⟩)
      (fun h => ⟨hother (openSegC_symm _ _ ▸ hrcd) (h ▸ hfa), h ▸ hfa⟩)
  have hne_pair : ¬ ((m = p c ∧ q = p d) ∨ (m = p d ∧ q = p c)) := fun h =>
    h.elim (fun ⟨h1, _⟩ => hm_not_v c h1) (fun ⟨h1, _⟩ => hm_not_v d h1)
  rcases mem_openSegC_or_of_collinear_inter hmq (fun h => hcd.ne (zpos_inj D.inj h))
      hne_pair hc_col hd_col ⟨r, hrmq, hrcd⟩ with h | h | h | h
  · exact hno_v c h
  · exact hno_v d h
  · exact hm_not_edge h
  · exact hq_not_edge h

private theorem openSegC_disjoint_edge_of_mem_triSet {m r a xa ya w : ℂ}
    (hra : a = xa ∨ a = ya) (hr_seg : r ∈ openSegC xa ya)
    (hnoncol : zcross (r - m) (a - m) ≠ 0) (hw : w ∈ triSet m r a) :
    Disjoint (openSegC m w) (openSegC xa ya) := by
  refine Set.disjoint_left.mpr fun q ⟨t, ht0, ht1, hq_eq⟩ hqe => ?_
  have hc0 : zcross (a - r) (q - r) = 0 := by
    rcases hr_seg with ⟨tr, _, _, hr_eq⟩
    rcases hqe with ⟨tq, _, _, hq_eq'⟩
    have hqr : q - r = ((tq - tr : ℝ) : ℂ) * (ya - xa) := by
      rw [hq_eq', hr_eq]
      push_cast
      ring
    rcases hra with rfl | rfl
    · have har : a - r = ((-tr : ℝ) : ℂ) * (ya - a) := by
        rw [hr_eq]
        push_cast
        ring
      rw [har, hqr, zcross_real_mul_left, zcross_real_mul_right, zcross_self, mul_zero, mul_zero]
    · have har : a - r = ((1 - tr : ℝ) : ℂ) * (a - xa) := by
        rw [hr_eq]
        push_cast
        ring
      rw [har, hqr, zcross_real_mul_left, zcross_real_mul_right, zcross_self, mul_zero, mul_zero]
  have hzm : zcross (a - r) (m - r) = zcross (r - m) (a - m) := zcross_tri_rot m r a
  have hzq : zcross (a - r) (q - r) =
      (1 - t) * zcross (a - r) (m - r) + t * zcross (a - r) (w - r) :=
    hq_eq ▸ zcross_sub_combo r (a - r) m w t
  dsimp only [triSet] at hw
  split_ifs at hw with hpos
  · have hpos' : 0 < zcross (a - r) (m - r) := hzm ▸ lt_of_le_of_ne hpos hnoncol.symm
    nlinarith only [hc0, hzq, ht0, ht1, hpos', hw.2.1]
  · have hneg' : zcross (a - r) (m - r) < 0 := hzm ▸ lt_of_not_ge hpos
    have hw0 : zcross (a - r) (w - r) ≤ 0 := by
      linarith only [zcross_sub_swap r a w ▸ hw.2.1]
    nlinarith only [hc0, hzq, ht0, ht1, hneg', hw0]

private theorem exists_endpoint_on_side_ma {m a c d q : ℂ}
    (hma : m ≠ a) (hcd : c ≠ d) (ha_end : a = c ∨ a = d)
    (hm_ne_c : m ≠ c) (hm_ne_d : m ≠ d)
    (hm_nc : m ∉ openSegC c d) (ha_nc : a ∉ openSegC c d)
    (hqma : q ∈ openSegC m a) (hqcd : q ∈ openSegC c d) :
    c ∈ openSegC m a ∨ d ∈ openSegC m a := by
  have ⟨hc_col, hd_col⟩ : zcross (a - m) (c - m) = 0 ∧ zcross (a - m) (d - m) = 0 := by
    rcases ha_end with rfl | rfl
    · exact ⟨zcross_self _, zcross_seg_collinear hqma hqcd⟩
    · exact ⟨zcross_seg_collinear hqma (openSegC_symm c a ▸ hqcd), zcross_self _⟩
  have hne_pair : ¬ ((m = c ∧ a = d) ∨ (m = d ∧ a = c)) := fun h =>
    h.elim (fun ⟨h1, _⟩ => hm_ne_c h1) (fun ⟨h1, _⟩ => hm_ne_d h1)
  rcases mem_openSegC_or_of_collinear_inter hma hcd hne_pair hc_col hd_col ⟨q, hqma, hqcd⟩
      with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (hm_nc h).elim
  · exact (ha_nc h).elim

private theorem openSegC_sub_of_endpoint {r a x y : ℂ} (ha : a = x ∨ a = y)
    (hr : r ∈ openSegC x y) : openSegC r a ⊆ openSegC x y := by
  rcases ha with rfl | rfl
  · rw [openSegC_symm]
    exact openSegC_left_sub hr
  · rw [openSegC_symm x a, openSegC_symm r a]
    exact openSegC_left_sub (openSegC_symm x a ▸ hr)

private theorem triSet_crossing_edge_hits_a (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v a xa ya w c d : V} {r q : ℂ}
    (huv : H.Adj u v) (hxa : H.Adj xa ya) (hra : a = xa ∨ a = ya)
    (hr_seg : r ∈ openSegC (zpos D.pos xa) (zpos D.pos ya))
    (hnoncol : zcross (r - midC (zpos D.pos u) (zpos D.pos v))
      (zpos D.pos a - midC (zpos D.pos u) (zpos D.pos v)) ≠ 0)
    (hmr : ∀ x y : V, H.Adj x y →
      Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) r)
        (openSegC (zpos D.pos x) (zpos D.pos y)))
    (hwT : zpos D.pos w ∈ triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a))
    (hcd : H.Adj c d)
    (hqmw : q ∈ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w))
    (hqcd : q ∈ openSegC (zpos D.pos c) (zpos D.pos d))
    (hm_nc : midC (zpos D.pos u) (zpos D.pos v) ∉ openSegC (zpos D.pos c) (zpos D.pos d))
    (hnot_sdiff_c : zpos D.pos c ∉
      triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a) \
        {midC (zpos D.pos u) (zpos D.pos v), r, zpos D.pos a})
    (hnot_sdiff_d : zpos D.pos d ∉
      triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a) \
        {midC (zpos D.pos u) (zpos D.pos v), r, zpos D.pos a}) :
    a = c ∨ a = d := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hm_not_v : ∀ z : V, midC (p u) (p v) ≠ p z := midC_ne_zpos D huv
  have hr_not_v : ∀ z : V, r ≠ p z := not_eq_zpos_of_mem_openSegC D hxa hr_seg
  have hsne : s(c, d) ≠ s(xa, ya) := fun h =>
    Set.disjoint_left.mp (openSegC_disjoint_edge_of_mem_triSet
      (hra.imp (congrArg p) (congrArg p)) hr_seg hnoncol hwT) hqmw <|
      (Sym2.eq_iff.mp h).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hqcd)
        (fun ⟨h1, h2⟩ => openSegC_symm _ _ ▸ h1 ▸ h2 ▸ hqcd)
  have hdx := openSegC_disjoint_of_adj D hdisj hcd hxa hsne
  have hres := triSet_cross_endpoints hnoncol (fun h => hcd.ne (hp_inj h)) hwT
    (hm_not_v w).symm (hr_not_v w).symm
    (fun h => Set.disjoint_left.mp (hmr c d hcd) (openSegC_left_sub h hqmw) hqcd)
    hqmw hqcd (hmr c d hcd).symm
    (hdx.mono_right (openSegC_sub_of_endpoint (hra.imp (congrArg p) (congrArg p)) hr_seg))
    hm_nc (fun h => Set.disjoint_left.mp hdx h hr_seg) (zpos_notMem_openSegC_of_adj D hcd a)
    hnot_sdiff_c hnot_sdiff_d (hr_not_v c).symm (hr_not_v d).symm
  exact hres.elim (fun h => (hm_not_v c h.symm).elim)
    (fun h => h.elim (fun h => (hm_not_v d h.symm).elim)
      (fun h => h.imp (fun h' => hp_inj h'.symm) (fun h' => hp_inj h'.symm)))

private theorem notMem_side_ma_of_notMem_triSet (D : StraightLineDrawing V H) {u v a x : V} {r : ℂ}
    (huv : H.Adj u v)
    (hx : x ≠ a → zpos D.pos x ∉ triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a)) :
    zpos D.pos x ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos a) := by
  rintro ⟨t, ht0, ht1, hxe⟩
  exact hx (fun h => left_notMem_openSegC (midC_ne_zpos D huv a).symm
    (openSegC_symm _ _ ▸ ⟨t, ht0, ht1, h ▸ hxe⟩))
    (hxe ▸ triSet_convex a_mem_triSet c_mem_triSet ht0.le ht1.le)

private theorem unblocked_ray_of_empty_tri (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v a xa ya : V} {r : ℂ}
    (huv : H.Adj u v) (hxa : H.Adj xa ya) (hra : a = xa ∨ a = ya)
    (hr_seg : r ∈ openSegC (zpos D.pos xa) (zpos D.pos ya))
    (ha_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos a - zpos D.pos u))
    (hnoncol : zcross (r - midC (zpos D.pos u) (zpos D.pos v))
      (zpos D.pos a - midC (zpos D.pos u) (zpos D.pos v)) ≠ 0)
    (hmr : ∀ c d : V, H.Adj c d →
      Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) r)
        (openSegC (zpos D.pos c) (zpos D.pos d)))
    (hempty : ∀ w : V, w ≠ a →
      zpos D.pos w ∉ triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a)) :
    (∀ z : V, zpos D.pos z ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos a)) ∧
    ∀ c d : V, H.Adj c d →
      Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos a))
        (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  classical
  let p := zpos D.pos
  let m : ℂ := midC (p u) (p v)
  have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
  have hnot_ma (z : V) : p z ∉ openSegC m (p a) :=
    notMem_side_ma_of_notMem_triSet D huv (hempty z)
  refine ⟨hnot_ma, fun c d hcd => by_contra fun hnd => ?_⟩
  have hm_nc : m ∉ openSegC (p c) (p d) :=
    notMem_openSegC_of_mid_ray D hdisj huv (midC_mem_openSegC (p u) (p v)) ha_lh hcd hnd
  have hnot_sdiff (v₀ : V) : p v₀ ∉ triSet m r (p a) \ {m, r, p a} := fun ⟨h1, h2⟩ =>
    if hva : v₀ = a then h2 (Or.inr (Or.inr (congrArg p hva))) else hempty v₀ hva h1
  rcases Set.not_disjoint_iff.mp hnd with ⟨q, hqma, hqcd⟩
  have ha_end := triSet_crossing_edge_hits_a D hdisj huv hxa hra hr_seg hnoncol hmr
    c_mem_triSet hcd hqma hqcd hm_nc (hnot_sdiff c) (hnot_sdiff d)
  exact (exists_endpoint_on_side_ma (hm_not_v a) (fun h => hcd.ne (zpos_inj D.inj h))
    (ha_end.imp (congrArg p) (congrArg p)) (hm_not_v c) (hm_not_v d) hm_nc
    (zpos_notMem_openSegC_of_adj D hcd a) hqma hqcd).elim (hnot_ma c) (hnot_ma d)

/-- Specialization of `first_edge_crossing` for a ray from `m = midC (p u) (p v)` into the strict
left half-plane of `(u, v)`. -/
public theorem first_edge_crossing_leftHalf [Finite V] (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v z : V} {m : ℂ} (huv : H.Adj u v)
    (hm : m = midC (zpos D.pos u) (zpos D.pos v))
    (hz_lh : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos z - zpos D.pos u))
    (hno_v : ∀ w : V, zpos D.pos w ∉ openSegC m (zpos D.pos z))
    (hex : ∃ c d : V, H.Adj c d ∧
      ¬ Disjoint (openSegC m (zpos D.pos z)) (openSegC (zpos D.pos c) (zpos D.pos d))) :
    ∃ x₂ y₂ : V, ∃ r₂ : ℂ, H.Adj x₂ y₂ ∧ r₂ ∈ openSegC m (zpos D.pos z) ∧
      r₂ ∈ openSegC (zpos D.pos x₂) (zpos D.pos y₂) ∧
      0 < zcross (zpos D.pos v - zpos D.pos u) (r₂ - zpos D.pos u) ∧
      m ∉ openSegC (zpos D.pos x₂) (zpos D.pos y₂) ∧
      ∀ c d : V, H.Adj c d → Disjoint (openSegC m r₂) (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  subst hm
  let p := zpos D.pos
  have hm_not_v : ∀ w : V, midC (p u) (p v) ≠ p w := midC_ne_zpos D huv
  have hm_ne_edge (c d : V) (hcd : H.Adj c d)
      (hnd : ¬ Disjoint (openSegC (midC (p u) (p v)) (p z)) (openSegC (p c) (p d))) :=
    notMem_openSegC_of_mid_ray D hdisj huv (midC_mem_openSegC (p u) (p v)) hz_lh hcd hnd
  rcases first_edge_crossing D (midC (p u) (p v)) (p z) (hm_not_v z) hno_v hm_not_v hm_ne_edge
      (fun _ _ hcd => zpos_notMem_openSegC_of_adj D hcd z) hex with
    ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hmr₂⟩
  have hr₂_lh : 0 < zcross (p v - p u) (r₂ - p u) := by
    rcases hr₂mz with ⟨t, ht0, _, rfl⟩
    rw [zcross_sub_combo, zcross_mid_zero (p u) (p v), mul_zero, zero_add]
    exact mul_pos ht0 hz_lh
  exact ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hr₂_lh,
    hm_ne_edge x₂ y₂ hx₂y₂ (Set.not_disjoint_iff.mpr ⟨r₂, hr₂mz, hr₂xy⟩), hmr₂⟩

open Classical in
/-- Strong-induction visibility descent inside a triangle wedge `triSet (midC (p u) (p v)) r (p a)`:
produces a vertex `w` in the wedge whose segment from the midpoint is completely unobstructed. -/
public theorem exists_unblocked_ray_in_tri [Fintype V] (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v : V} (huv : H.Adj u v)
    (k : ℕ) : ∀ (r : ℂ) (a xa ya : V),
    H.Adj xa ya → (a = xa ∨ a = ya) →
    r ∈ openSegC (zpos D.pos xa) (zpos D.pos ya) →
    0 < zcross (zpos D.pos v - zpos D.pos u) (r - zpos D.pos u) →
    0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos a - zpos D.pos u) →
    zcross (r - midC (zpos D.pos u) (zpos D.pos v))
      (zpos D.pos a - midC (zpos D.pos u) (zpos D.pos v)) ≠ 0 →
    (∀ c d : V, H.Adj c d →
      Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) r)
        (openSegC (zpos D.pos c) (zpos D.pos d))) →
    (Finset.univ.filter fun w : V => zpos D.pos w ∈
      triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a)).card ≤ k →
    ∃ w : V,
      zpos D.pos w ∈ triSet (midC (zpos D.pos u) (zpos D.pos v)) r (zpos D.pos a) ∧
      0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) ∧
      (∀ z : V, zpos D.pos z ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w)) ∧
      ∀ c d : V, H.Adj c d →
        Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w))
          (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r a xa ya hxa hra hr_seg hr_lh ha_lh hnoncol hmr hk
    let p := zpos D.pos
    let m : ℂ := midC (p u) (p v)
    let T := triSet m r (p a)
    let S := Finset.univ.filter fun w : V => w ≠ a ∧ p w ∈ T
    have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
    by_cases hS : S.Nonempty
    · rcases ray_closest_vertex p m S (fun w _ h => hm_not_v w h.symm) hS.choose_spec with
        ⟨z, hzS, _, _, hz_closest⟩
      obtain ⟨hza, hzT⟩ := (Finset.mem_filter.mp hzS).2
      have hz_lh := leftHalf_of_mem_triSet rfl hnoncol hr_lh ha_lh hzT (hm_not_v z).symm
      have hno_v_z : ∀ w : V, p w ∉ openSegC m (p z) := fun w hw =>
        if hwa : w = a then (triSet_swap_bc hnoncol ▸ not_z_mem_triSet_of_subseg
          (zcross_antisymm (r - m) (p a - m) ▸ neg_ne_zero.mpr hnoncol) (hwa ▸ hw)) hzT
        else let ⟨tw, htw0, htw1, hw_eq⟩ := hw
          hz_closest w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa,
            hw_eq ▸ triSet_convex a_mem_triSet hzT htw0.le htw1.le⟩) ⟨tw, htw0, htw1, hw_eq⟩
      by_cases hex : ∃ c d : V, H.Adj c d ∧ ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d))
      · rcases first_edge_crossing_leftHalf D hdisj huv rfl hz_lh hno_v_z hex with
          ⟨x₂, y₂, r₂, hx₂y₂, hr₂mz, hr₂xy, hr₂_lh, hm_nc, hmr₂⟩
        have hr₂_tri : r₂ ∈ T :=
          let ⟨_, ht0, ht1, h⟩ := hr₂mz
          h ▸ triSet_convex a_mem_triSet hzT ht0.le ht1.le
        have hcard_lt {T₂ : Set ℂ} {v₀ : V} (hsub : T₂ ⊆ T) (hvT : p v₀ ∈ T) (hvnot : p v₀ ∉ T₂) :
            (Finset.univ.filter fun w : V => p w ∈ T₂).card < k :=
          (Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub (Finset.mem_filter.mp hw).2⟩).mpr
            ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩,
              fun h => hvnot (Finset.mem_filter.mp h).2⟩)).trans_le hk
        by_cases h_in_S : x₂ ∈ S ∨ y₂ ∈ S
        · rcases exists_oriented_edge_of_or (p := p) h_in_S hx₂y₂ hr₂xy with
            ⟨c₂, d₂, hc₂S, hc₂d₂, hr₂c₂d₂⟩
          obtain ⟨hc₂a, hc₂T⟩ := (Finset.mem_filter.mp hc₂S).2
          have hnc₂ := zcross_sub_edge_endpoint_ne_zero D hc₂d₂ (Or.inl rfl) (hm_not_v z) hr₂mz
            hr₂c₂d₂ hm_not_v hno_v_z
            (notMem_openSegC_of_mid_ray D hdisj huv (midC_mem_openSegC _ _) hz_lh hc₂d₂
              (Set.not_disjoint_iff.mpr ⟨r₂, hr₂mz, hr₂c₂d₂⟩))
            (zpos_notMem_openSegC_of_adj D hc₂d₂ z)
          have hT₂_sub := triSet_subset_of_vertices hnc₂ a_mem_triSet hr₂_tri hc₂T
          have ha_not := not_c_mem_triSet_of_sub hnoncol hnc₂ hr₂_tri hc₂T
            (not_eq_zpos_of_mem_openSegC D hx₂y₂ hr₂xy a) (fun h => hc₂a (zpos_inj D.inj h))
          let ⟨w, hwT₂, h⟩ := ih _ (hcard_lt hT₂_sub c_mem_triSet ha_not) r₂ c₂ c₂ d₂ hc₂d₂
            (Or.inl rfl) hr₂c₂d₂ hr₂_lh (leftHalf_of_mem_triSet rfl hnoncol hr_lh ha_lh hc₂T
              (hm_not_v c₂).symm) hnc₂ hmr₂ le_rfl
          exact ⟨w, hT₂_sub hwT₂, h⟩
        · push Not at h_in_S
          have hnot_sdiff {v₀ : V} (hv₀ : v₀ ∉ S) : p v₀ ∉ T \ {m, r, p a} := fun ⟨h1, h2⟩ =>
            if hva : v₀ = a then h2 (Or.inr (Or.inr (congrArg p hva)))
            else hv₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva, h1⟩)
          have ha_end := triSet_crossing_edge_hits_a D hdisj huv hxa hra hr_seg hnoncol hmr hzT
            hx₂y₂ hr₂mz hr₂xy hm_nc (hnot_sdiff h_in_S.1) (hnot_sdiff h_in_S.2)
          have hnc₂ := zcross_sub_edge_endpoint_ne_zero D hx₂y₂ ha_end (hm_not_v z) hr₂mz hr₂xy
            hm_not_v hno_v_z hm_nc (zpos_notMem_openSegC_of_adj D hx₂y₂ z)
          have hT₂_sub := triSet_subset_of_vertices hnc₂ a_mem_triSet hr₂_tri c_mem_triSet
          let ⟨w, hwT₂, h⟩ := ih _ (hcard_lt hT₂_sub hzT (not_z_mem_triSet_of_subseg hnc₂ hr₂mz))
            r₂ a x₂ y₂ hx₂y₂ ha_end hr₂xy hr₂_lh ha_lh hnc₂ hmr₂ le_rfl
          exact ⟨w, hT₂_sub hwT₂, h⟩
      · push Not at hex
        exact ⟨z, hzT, hz_lh, hno_v_z, hex⟩
    · obtain ⟨hnov, hdisj_a⟩ := unblocked_ray_of_empty_tri D hdisj huv hxa hra hr_seg ha_lh hnoncol
        hmr fun w hwa hwT => hS ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa, hwT⟩⟩
      exact ⟨a, c_mem_triSet, ha_lh, hnov, hdisj_a⟩

/-- Given an edge `(u, v)` and any vertex `w₀` strictly in its left half-plane, there exists a
vertex `w` strictly to the left whose open segment from `midC (p u) (p v)` avoids all vertices and
graph edges. -/
public theorem exists_unblocked_ray_from_mid [Finite V] (D : StraightLineDrawing V H)
    (hdisj : HasDisjointEdges D) {u v w₀ : V} (huv : H.Adj u v)
    (hw₀ : 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w₀ - zpos D.pos u)) :
    ∃ w : V,
      0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) ∧
      (∀ z : V, zpos D.pos z ∉ openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w)) ∧
      ∀ c d : V, H.Adj c d →
        Disjoint (openSegC (midC (zpos D.pos u) (zpos D.pos v)) (zpos D.pos w))
          (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  let m : ℂ := midC (p u) (p v)
  let L := Finset.univ.filter fun w : V => 0 < zcross (p v - p u) (p w - p u)
  have hm_not_v : ∀ z : V, m ≠ p z := midC_ne_zpos D huv
  rcases ray_closest_vertex p m L (fun z _ h => hm_not_v z h.symm)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩) with ⟨z, hzL, _, _, hz_close⟩
  have hz_lh : 0 < zcross (p v - p u) (p z - p u) := (Finset.mem_filter.mp hzL).2
  have hno_v_z : ∀ x : V, p x ∉ openSegC m (p z) := fun x ⟨t, ht0, ht1, hx_eq⟩ =>
    hz_close x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hx_eq, zcross_sub_combo, zcross_mid_zero (p u) (p v), mul_zero, zero_add]
      exact mul_pos ht0 hz_lh⟩) ⟨t, ht0, ht1, hx_eq⟩
  by_cases hex : ∃ c d : V, H.Adj c d ∧ ¬ Disjoint (openSegC m (p z)) (openSegC (p c) (p d))
  · rcases first_edge_crossing_leftHalf D hdisj huv rfl hz_lh hno_v_z hex with
      ⟨x₁, y₁, r₁, hx₁y₁, hr₁mz, hr₁xy, hr₁_lh, _, hmr₁⟩
    have hx₁_lh_or : 0 < zcross (p v - p u) (p x₁ - p u) ∨
        0 < zcross (p v - p u) (p y₁ - p u) := by
      rcases hr₁xy with ⟨s, hs0, hs1, hrs⟩
      have hsc : zcross (p v - p u) (r₁ - p u) =
          (1 - s) * zcross (p v - p u) (p x₁ - p u) + s * zcross (p v - p u) (p y₁ - p u) :=
        hrs ▸ zcross_sub_combo (p u) (p v - p u) (p x₁) (p y₁) s
      by_contra hnot
      push Not at hnot
      nlinarith only [hr₁_lh, hsc, hs0, hs1, hnot.1, hnot.2]
    rcases exists_oriented_edge_of_or (p := p) (P := fun a => 0 < zcross (p v - p u) (p a - p u))
        hx₁_lh_or hx₁y₁ hr₁xy with ⟨a, ya, ha_lh, hxa, hr₁xa⟩
    have hm_nc := notMem_openSegC_of_mid_ray D hdisj huv (midC_mem_openSegC (p u) (p v)) hz_lh hxa
      (Set.not_disjoint_iff.mpr ⟨r₁, hr₁mz, hr₁xa⟩)
    have hnoncol := zcross_sub_edge_endpoint_ne_zero D hxa (Or.inl rfl) (hm_not_v z) hr₁mz hr₁xa
      hm_not_v hno_v_z hm_nc (zpos_notMem_openSegC_of_adj D hxa z)
    rcases exists_unblocked_ray_in_tri D hdisj huv _ r₁ a a ya hxa (Or.inl rfl) hr₁xa hr₁_lh
        ha_lh hnoncol hmr₁ le_rfl with ⟨w, _, hwlh, hwnov, hwdisj⟩
    exact ⟨w, hwlh, hwnov, hwdisj⟩
  · push Not at hex
    exact ⟨z, hz_lh, hno_v_z, hex⟩

end DisjointEdges

/-! ### Triangle splitting and boundary non-crossing -/

/-- Splitting `triSet u v w` along the median from `w` to `midC u v` covers `triSet u v w`. -/
public theorem triSet_split_mid {u v w m q : ℂ}
    (hm : m = midC u v) (hq : q ∈ triSet u v w) :
    q ∈ triSet u m w ∨ q ∈ triSet m v w := by
  subst hm
  have h1 := zcross_mid_left u v q
  have h2 := zcross_mid_right u v q
  have hpos_m := zcross_mid_left u v w
  have hpos_mv := zcross_mid_right u v w
  have hmw := zcross_sub_swap (midC u v) w q
  dsimp only [triSet] at hq ⊢
  by_cases h0 : 0 ≤ zcross (v - u) (w - u)
  · rw [ite_eq_left h0] at hq
    rw [ite_eq_left (by linarith only [h0, hpos_m]), ite_eq_left (by linarith only [h0, hpos_mv])]
    rcases le_total 0 (zcross (w - midC u v) (q - midC u v)) with hwmq | hwmq
    · exact Or.inl ⟨by linarith only [h1, hq.1], hwmq, hq.2.2⟩
    · exact Or.inr ⟨by linarith only [h2, hq.1], hq.2.1, by linarith only [hmw, hwmq]⟩
  · rw [ite_eq_right h0] at hq
    rw [ite_eq_right (by linarith only [h0, hpos_m]), ite_eq_right (by linarith only [h0, hpos_mv])]
    have hsum := zcross_sub_swap u v q
    have hum : zcross (u - midC u v) (q - midC u v) = (1 / 2 : ℝ) * zcross (u - v) (q - v) := by
      rw [zcross_sub_swap, h1, hsum]
      ring
    have hmv : zcross (midC u v - v) (q - v) = (1 / 2 : ℝ) * zcross (u - v) (q - v) := by
      rw [zcross_sub_swap, h2, hsum]
      ring
    rcases le_total 0 (zcross (w - midC u v) (q - midC u v)) with hwmq | hwmq
    · exact Or.inr ⟨hwmq, hq.2.1, by linarith only [hmv, hq.2.2]⟩
    · exact Or.inl ⟨hq.1, by linarith only [hmw, hwmq], by linarith only [hum, hq.2.2]⟩

private theorem tri_baryB_pos_no_exit {a b c x y q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (hb_not : b ∉ openSegC x y) (hq_tri : q ∈ closedTri a b c)
    (hqA : 0 < baryA a b c q) (hqC : 0 < baryC a b c q)
    (hsub : openSegC q y ⊆ openSegC x y)
    (hy_not : y ∉ closedTri a b c \ {a, b, c}) (hyb : y ≠ b) (hyB : 0 < baryB a b c y) :
    False := by
  have hy0 : y ∉ closedTri a b c := fun hy => hy_not ⟨hy, by
    rintro (rfl | rfl | rfl)
    · simp at hyB
    · exact hyb rfl
    · simp at hyB⟩
  obtain ⟨_, hBq, _⟩ := (mem_closedTri_iff_bary hΔ).mp hq_tri
  obtain ⟨p, hpseg, hpcases⟩ := triExitRay hΔ hq_tri hy0
    (fun h => by linarith only [h, hqA]) (fun _ => hyB.le) (fun h => by linarith only [h, hqC])
  have hpxy : p ∈ openSegC x y := hsub hpseg
  have hpB : 0 < baryB a b c p := by
    rcases hpseg with ⟨t, ht0, ht1, rfl⟩
    rw [baryB_combo]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1.le) hBq) (mul_pos ht0 hyB)
  rcases hpcases with hp | hp | hp | rfl | rfl | rfl
  · exact Set.disjoint_left.mp hdisjAB hpxy hp
  · exact Set.disjoint_left.mp hdisjBC hpxy hp
  · linarith only [hpB, baryB_eq_zero_of_mem_openSegC_ac (b := b) hp]
  · simp at hpB
  · exact hb_not hpxy
  · simp at hpB

/-- A segment meeting the strict interior of `closedTri a b c` without intersecting `openSegC a b`,
`openSegC b c`, or any vertex must have at least one endpoint in `closedTri a b c \ {a, b, c}`. -/
public theorem tri_strict_inter_vertex_mem {a b c x y q : ℂ}
    (hΔ : 0 < zcross (b - a) (c - a)) (hxy : x ≠ y)
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hxb : x ≠ b) (hyb : y ≠ b)
    (hqA : 0 < baryA a b c q) (hqB : 0 < baryB a b c q) (hqC : 0 < baryC a b c q)
    (hqxy : q ∈ openSegC x y) :
    x ∈ closedTri a b c \ {a, b, c} ∨ y ∈ closedTri a b c \ {a, b, c} := by
  have hq_tri : q ∈ closedTri a b c :=
    (mem_closedTri_iff_bary hΔ).mpr ⟨hqA.le, hqB.le, hqC.le⟩
  by_contra hnot
  simp only [not_or] at hnot
  have hres := tri_cross_endpoints hΔ hxy hdisjAB hdisjBC ha_not hb_not hc_not
    hnot.1 hnot.2 hxb hyb hq_tri hqA hqC hqxy
  have exit_ac {u v : ℂ} (hu : u = a ∨ u = c) (hquv : q ∈ openSegC u v)
      (hAB : Disjoint (openSegC u v) (openSegC a b)) (hBC : Disjoint (openSegC u v) (openSegC b c))
      (hbn : b ∉ openSegC u v) (hvnot : v ∉ closedTri a b c \ {a, b, c}) (hvb : v ≠ b) : False := by
    have huB0 : baryB a b c u = 0 := hu.elim (· ▸ baryB_self_a) (· ▸ baryB_self_c)
    have hvB : 0 < baryB a b c v := by
      rcases hquv with ⟨s, hs0, _, hqe⟩
      have hc := baryB_combo (a := a) (b := b) (c := c) (x := u) (y := v) s
      rw [← hqe, huB0, mul_zero, zero_add] at hc
      exact pos_of_mul_pos_right (hc ▸ hqB) hs0.le
    exact tri_baryB_pos_no_exit hΔ hAB hBC hbn hq_tri hqA hqC
      (openSegC_sub_of_endpoint (Or.inr rfl) hquv) hvnot hvb hvB
  rcases hres with h | h | h | h
  · exact exit_ac (Or.inl h) hqxy hdisjAB hdisjBC hb_not hnot.2 hyb
  · exact exit_ac (Or.inl h) (openSegC_symm x y ▸ hqxy) (openSegC_symm x y ▸ hdisjAB)
      (openSegC_symm x y ▸ hdisjBC) (openSegC_symm x y ▸ hb_not) hnot.1 hxb
  · exact exit_ac (Or.inr h) hqxy hdisjAB hdisjBC hb_not hnot.2 hyb
  · exact exit_ac (Or.inr h) (openSegC_symm x y ▸ hqxy) (openSegC_symm x y ▸ hdisjAB)
      (openSegC_symm x y ▸ hdisjBC) (openSegC_symm x y ▸ hb_not) hnot.1 hxb

/-- A segment disjoint from sides `ab`, `bc` and having no endpoint in `closedTri a b c \ {a, b, c}`
cannot cross side `openSegC a c`. -/
public theorem tri_boundary_ac_no_cross {a b c x y q : ℂ}
    (hΔ : 0 < zcross (b - a) (c - a)) (hxy : x ≠ y)
    (hne_pair : ¬ ((a = x ∧ c = y) ∨ (a = y ∧ c = x)))
    (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ closedTri a b c \ {a, b, c}) (hy_not : y ∉ closedTri a b c \ {a, b, c})
    (hxb : x ≠ b) (hyb : y ≠ b) (hqac : q ∈ openSegC a c) (hqxy : q ∈ openSegC x y) :
    False := by
  rcases hqac with ⟨tq, htq0, htq1, hq_eq⟩
  have hqA : 0 < baryA a b c q := by
    rw [hq_eq, baryA_combo, baryA_self_a, baryA_self_c hΔ.ne']
    linarith only [htq1]
  have hqB : baryB a b c q = 0 := baryB_eq_zero_of_mem_openSegC_ac ⟨tq, htq0, htq1, hq_eq⟩
  have hqC : 0 < baryC a b c q := by
    rw [hq_eq, baryC_combo, baryC_self_a, baryC_self_c hΔ.ne']
    linarith only [htq0]
  have hq_tri : q ∈ closedTri a b c :=
    (mem_closedTri_iff_bary hΔ).mpr ⟨hqA.le, hqB.symm.le, hqC.le⟩
  rcases hqxy with ⟨s, hs0, hs1, hqxy_eq⟩
  have hBc := baryB_combo (a := a) (b := b) (c := c) (x := x) (y := y) s
  rw [← hqxy_eq, hqB] at hBc
  rcases lt_trichotomy (baryB a b c y) 0 with hy_neg | hy_zero | hy_pos
  · have hx_pos : 0 < baryB a b c x := by nlinarith only [hs0, hs1, hy_neg, hBc]
    have hqyx : q ∈ openSegC y x := openSegC_symm x y ▸ ⟨s, hs0, hs1, hqxy_eq⟩
    exact tri_baryB_pos_no_exit hΔ (openSegC_symm x y ▸ hdisjAB)
      (openSegC_symm x y ▸ hdisjBC) (openSegC_symm x y ▸ hb_not)
      hq_tri hqA hqC (openSegC_sub_of_endpoint (Or.inr rfl) hqyx) hx_not hxb hx_pos
  · have hx_zero : baryB a b c x = 0 := by
      rw [hy_zero, mul_zero, add_zero] at hBc
      exact (mul_eq_zero.mp hBc.symm).resolve_left (sub_pos.mpr hs1).ne'
    exact tri_baryB_zero_collinear_false hΔ hxy hne_pair ha_not hc_not hx_not hy_not
      hx_zero hy_zero ⟨tq, htq0, htq1, hq_eq⟩ ⟨s, hs0, hs1, hqxy_eq⟩
  · exact tri_baryB_pos_no_exit hΔ hdisjAB hdisjBC hb_not hq_tri hqA hqC
      (openSegC_sub_of_endpoint (Or.inr rfl) ⟨s, hs0, hs1, hqxy_eq⟩) hy_not hyb hy_pos

end Cslib.Incidence.PlanarEuler
