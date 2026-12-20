/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.ComplexGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed Triangles, Barycentric Coordinates, Exit Rays, and First Edge Crossings

Internal barycentric triangle geometry for the planar straight-line Euler bound in
`CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`: closed oriented triangles
(`closedTri`), barycentric coordinates (`baryA`, `baryB`, `baryC`), convexity, boundary exit rays
(`triExitRay`), triangle-crossing endpoint forcing (`tri_cross_endpoints`), closest collinear
vertices along a ray (`ray_closest_vertex`), and earliest edge crossings along an unobstructed ray
(`first_edge_crossing`).

## Main definitions

* `Cslib.Incidence.PlanarEuler.closedTri`: closed positively oriented triangle in `ℂ`.
* `Cslib.Incidence.PlanarEuler.baryA`, `Cslib.Incidence.PlanarEuler.baryB`,
  `Cslib.Incidence.PlanarEuler.baryC`: barycentric coordinates relative to `(a, b, c)`.

## Main results

* `Cslib.Incidence.PlanarEuler.mem_closedTri_iff_bary`: closed-triangle membership equals
  nonnegativity of all three barycentric coordinates.
* `Cslib.Incidence.PlanarEuler.triExitRay`: a segment leaving a closed triangle hits its boundary.
* `Cslib.Incidence.PlanarEuler.tri_cross_endpoints`: an edge crossing a triangle without hitting
  sides `ab`, `bc` or containing vertices must have `a` or `c` as an endpoint.
* `Cslib.Incidence.PlanarEuler.first_edge_crossing`: any segment crossed by some graph edge has a
  first crossing edge with unobstructed prefix.

## Implementation notes

* Barycentric identities (`bary{A,B,C}_mul`, `bary{A,B,C}_combo`, `bary{A,B,C}_self_{a,b,c}`) and
  triangle vertex memberships (`left_mem_closedTri`, `mid_mem_closedTri`, `right_mem_closedTri`)
  are stated as separate named lemmas rather than nested conjunctions to avoid positional
  projection chains in downstream proofs.
-/

namespace Cslib.Incidence.PlanarEuler

/-! ### Closed triangles and barycentric coordinates -/

/-- Closed positively oriented triangle with vertices `a, b, c : ℂ`. -/
@[expose] public def closedTri (a b c : ℂ) : Set ℂ :=
  { q | 0 ≤ zcross (b - a) (q - a) ∧ 0 ≤ zcross (c - b) (q - b) ∧
    0 ≤ zcross (a - c) (q - c) }

/-- Cyclic rotation invariance of `closedTri` membership. -/
public theorem closedTri_rot {a b c q : ℂ} :
    q ∈ closedTri a b c ↔ q ∈ closedTri b c a :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ => ⟨h1, h2, h3⟩⟩

/-- Set equality form of cyclic rotation invariance of `closedTri`. -/
public theorem closedTri_rot_eq (a b c : ℂ) : closedTri a b c = closedTri b c a :=
  Set.ext fun _ => closedTri_rot

/-- Cyclic rotation invariance of triangle signed area. -/
public theorem zcross_tri_rot (a b c : ℂ) :
    zcross (c - b) (a - b) = zcross (b - a) (c - a) := by
  simp only [zcross, Complex.sub_re, Complex.sub_im]
  ring

/-- Barycentric weight of vertex `b` for `q` in triangle `(a, b, c)`. -/
@[expose] public noncomputable def baryB (a b c q : ℂ) : ℝ :=
  zcross (q - a) (c - a) / zcross (b - a) (c - a)

/-- Barycentric weight of vertex `c` for `q` in triangle `(a, b, c)`. -/
@[expose] public noncomputable def baryC (a b c q : ℂ) : ℝ :=
  zcross (b - a) (q - a) / zcross (b - a) (c - a)

/-- Barycentric weight of vertex `a` for `q` in triangle `(a, b, c)`. -/
@[expose] public noncomputable def baryA (a b c q : ℂ) : ℝ :=
  1 - baryB a b c q - baryC a b c q

/-- `baryC` multiplied by triangle signed area equals `zcross (b - a) (q - a)`. -/
public theorem baryC_mul (a b c q : ℂ) (hΔ : zcross (b - a) (c - a) ≠ 0) :
    baryC a b c q * zcross (b - a) (c - a) = zcross (b - a) (q - a) :=
  div_mul_cancel₀ _ hΔ

/-- `baryB` multiplied by triangle signed area equals `zcross (a - c) (q - c)`. -/
public theorem baryB_mul (a b c q : ℂ) (hΔ : zcross (b - a) (c - a) ≠ 0) :
    baryB a b c q * zcross (b - a) (c - a) = zcross (a - c) (q - c) := by
  rw [baryB, div_mul_cancel₀ _ hΔ]
  simp only [zcross, Complex.sub_re, Complex.sub_im]
  ring

private theorem baryA_mul (a b c q : ℂ) (hΔ : zcross (b - a) (c - a) ≠ 0) :
    baryA a b c q * zcross (b - a) (c - a) = zcross (c - b) (q - b) := by
  rw [baryA, sub_mul, sub_mul, one_mul, baryB_mul a b c q hΔ, baryC_mul a b c q hΔ]
  simp only [zcross, Complex.sub_re, Complex.sub_im]
  ring

section BarycentricIdentities

variable {a b c : ℂ}

/-- Every point `q : ℂ` is the barycentric combination of noncollinear `a, b, c`. -/
public theorem bary_repr (hΔ : zcross (b - a) (c - a) ≠ 0) (q : ℂ) :
    q = (baryA a b c q : ℂ) * a + (baryB a b c q : ℂ) * b + (baryC a b c q : ℂ) * c := by
  have hΔc : ((zcross (b - a) (c - a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ
  apply mul_right_cancel₀ hΔc
  have hmA := baryA_mul a b c q hΔ
  have hmB := baryB_mul a b c q hΔ
  have hmC := baryC_mul a b c q hΔ
  apply Complex.ext
  · simp only [Complex.add_re, Complex.re_mul_ofReal, Complex.re_ofReal_mul]
    rw [add_mul, add_mul, mul_right_comm _ a.re, hmA, mul_right_comm _ b.re, hmB,
      mul_right_comm _ c.re, hmC]
    simp only [zcross, Complex.sub_re, Complex.sub_im]
    ring
  · simp only [Complex.add_im, Complex.im_mul_ofReal, Complex.im_ofReal_mul]
    rw [add_mul, add_mul, mul_right_comm _ a.im, hmA, mul_right_comm _ b.im, hmB,
      mul_right_comm _ c.im, hmC]
    simp only [zcross, Complex.sub_re, Complex.sub_im]
    ring

/-- Expansion of `zcross u (q - p)` via the barycentric coordinates of `q` in `(a, b, c)`. -/
public theorem zcross_bary_sub (hΔ : zcross (b - a) (c - a) ≠ 0) (u p q : ℂ) :
    zcross u (q - p) =
      baryA a b c q * zcross u (a - p) +
      baryB a b c q * zcross u (b - p) +
      baryC a b c q * zcross u (c - p) := by
  have hsub : q - p =
      (baryA a b c q : ℂ) * (a - p) +
      (baryB a b c q : ℂ) * (b - p) +
      (baryC a b c q : ℂ) * (c - p) := by
    nth_rw 1 [bary_repr hΔ q]
    dsimp only [baryA]
    push_cast
    ring
  rw [hsub, zcross_add_right, zcross_add_right, zcross_real_mul_right, zcross_real_mul_right,
    zcross_real_mul_right]

/-- Membership in `closedTri a b c` is equivalent to nonnegativity of `baryA`, `baryB`, `baryC`. -/
public theorem mem_closedTri_iff_bary {q : ℂ} (hΔ : 0 < zcross (b - a) (c - a)) :
    q ∈ closedTri a b c ↔ 0 ≤ baryA a b c q ∧ 0 ≤ baryB a b c q ∧ 0 ≤ baryC a b c q := by
  have hmA := baryA_mul a b c q hΔ.ne'
  have hmB := baryB_mul a b c q hΔ.ne'
  have hmC := baryC_mul a b c q hΔ.ne'
  simp only [closedTri, Set.mem_ofPred_eq, ← hmA, ← hmB, ← hmC, mul_nonneg_iff_of_pos_right hΔ]
  tauto

/-- Affine linearity of `baryB` along segments. -/
public theorem baryB_combo {x y : ℂ} (t : ℝ) :
    baryB a b c (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
      (1 - t) * baryB a b c x + t * baryB a b c y := by
  dsimp only [baryB]
  have h1 : (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) - a =
      ((1 - t : ℝ) : ℂ) * (x - a) + (t : ℂ) * (y - a) := by
    push_cast
    ring
  rw [h1, zcross_combo_left]
  ring

/-- Affine linearity of `baryC` along segments. -/
public theorem baryC_combo {x y : ℂ} (t : ℝ) :
    baryC a b c (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
      (1 - t) * baryC a b c x + t * baryC a b c y := by
  dsimp only [baryC]
  rw [zcross_sub_combo]
  ring

/-- Affine linearity of `baryA` along segments. -/
public theorem baryA_combo {x y : ℂ} (t : ℝ) :
    baryA a b c (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
      (1 - t) * baryA a b c x + t * baryA a b c y := by
  dsimp only [baryA]
  rw [baryB_combo, baryC_combo]
  ring

/-- `baryB a b c a = 0`. -/
@[simp]
public theorem baryB_self_a : baryB a b c a = 0 := by
  simp only [baryB, sub_self, zcross_zero_left, zero_div]

/-- `baryC a b c a = 0`. -/
public theorem baryC_self_a : baryC a b c a = 0 := by
  simp only [baryC, sub_self, zcross_zero_right, zero_div]

/-- `baryA a b c a = 1`. -/
public theorem baryA_self_a : baryA a b c a = 1 := by
  simp only [baryA, baryB_self_a, baryC_self_a, sub_zero]

/-- `baryB a b c b = 1` for nondegenerate `(a, b, c)`. -/
public theorem baryB_self_b (hΔ : zcross (b - a) (c - a) ≠ 0) : baryB a b c b = 1 := by
  simp only [baryB, div_self hΔ]

/-- `baryC a b c b = 0`. -/
public theorem baryC_self_b : baryC a b c b = 0 := by
  simp only [baryC, zcross_self, zero_div]

/-- `baryA a b c b = 0` for nondegenerate `(a, b, c)`. -/
public theorem baryA_self_b (hΔ : zcross (b - a) (c - a) ≠ 0) : baryA a b c b = 0 := by
  simp only [baryA, baryB_self_b hΔ, baryC_self_b, sub_self]

/-- `baryB a b c c = 0`. -/
@[simp]
public theorem baryB_self_c : baryB a b c c = 0 := by
  simp only [baryB, zcross_self, zero_div]

/-- `baryC a b c c = 1` for nondegenerate `(a, b, c)`. -/
public theorem baryC_self_c (hΔ : zcross (b - a) (c - a) ≠ 0) : baryC a b c c = 1 := by
  simp only [baryC, div_self hΔ]

/-- `baryA a b c c = 0` for nondegenerate `(a, b, c)`. -/
public theorem baryA_self_c (hΔ : zcross (b - a) (c - a) ≠ 0) : baryA a b c c = 0 := by
  simp only [baryA, baryB_self_c, baryC_self_c hΔ, sub_zero, sub_self]

/-- Every point on edge `openSegC a c` has `baryB a b c = 0`. -/
public theorem baryB_eq_zero_of_mem_openSegC_ac {q : ℂ} (hq : q ∈ openSegC a c) :
    baryB a b c q = 0 := by
  rcases hq with ⟨t, _, _, rfl⟩
  rw [baryB_combo, baryB_self_a, baryB_self_c]
  ring

/-- A point with `baryB = 0` and `baryC = 0` equals `a`. -/
public theorem bary_eq_a {q : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hB : baryB a b c q = 0) (hC : baryC a b c q = 0) : q = a := by
  nth_rw 1 [bary_repr hΔ q]
  simp [baryA, hB, hC]

/-- A point with `baryA = 0` and `baryC = 0` equals `b`. -/
public theorem bary_eq_b {q : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hA : baryA a b c q = 0) (hC : baryC a b c q = 0) : q = b := by
  have hB : baryB a b c q = 1 := by
    dsimp only [baryA] at hA
    linarith only [hA, hC]
  nth_rw 1 [bary_repr hΔ q]
  simp [hA, hB, hC]

/-- A point with `baryA = 0` and `baryB = 0` equals `c`. -/
public theorem bary_eq_c {q : ℂ} (hΔ : zcross (b - a) (c - a) ≠ 0)
    (hA : baryA a b c q = 0) (hB : baryB a b c q = 0) : q = c := by
  have hC : baryC a b c q = 1 := by
    dsimp only [baryA] at hA
    linarith only [hA, hB]
  nth_rw 1 [bary_repr hΔ q]
  simp [hA, hB, hC]

/-- Vertex `a` lies in `closedTri a b c` when `0 ≤ zcross (b - a) (c - a)`. -/
public theorem left_mem_closedTri (hΔ : 0 ≤ zcross (b - a) (c - a)) : a ∈ closedTri a b c :=
  ⟨by simp, zcross_tri_rot a b c ▸ hΔ, by simp⟩

/-- Vertex `b` lies in `closedTri a b c` when `0 ≤ zcross (b - a) (c - a)`. -/
public theorem mid_mem_closedTri (hΔ : 0 ≤ zcross (b - a) (c - a)) : b ∈ closedTri a b c :=
  ⟨by simp, by simp, (zcross_tri_rot b c a).trans (zcross_tri_rot a b c) ▸ hΔ⟩

/-- Vertex `c` lies in `closedTri a b c` when `0 ≤ zcross (b - a) (c - a)`. -/
public theorem right_mem_closedTri (hΔ : 0 ≤ zcross (b - a) (c - a)) : c ∈ closedTri a b c :=
  ⟨hΔ, by simp, by simp⟩

/-- `closedTri a b c` is convex. -/
public theorem closedTri_convex {x y : ℂ} (hx : x ∈ closedTri a b c)
    (hy : y ∈ closedTri a b c) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y ∈ closedTri a b c := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3⟩ := hy
  simp only [closedTri, Set.mem_ofPred_eq, zcross_sub_combo]
  have ht1' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  exact ⟨add_nonneg (mul_nonneg ht1' hx1) (mul_nonneg ht0 hy1),
    add_nonneg (mul_nonneg ht1' hx2) (mul_nonneg ht0 hy2),
    add_nonneg (mul_nonneg ht1' hx3) (mul_nonneg ht0 hy3)⟩

/-- Any nondegenerate triangle whose vertices lie in `closedTri a b c` is contained in
`closedTri a b c`. -/
public theorem closedTri_subset_of_vertices {x y z : ℂ}
    (hΔ : 0 < zcross (y - x) (z - x))
    (hx : x ∈ closedTri a b c) (hy : y ∈ closedTri a b c) (hz : z ∈ closedTri a b c) :
    closedTri x y z ⊆ closedTri a b c := by
  intro q hq
  obtain ⟨hA, hB, hC⟩ := (mem_closedTri_iff_bary hΔ).mp hq
  have hside (u p : ℂ) (h1 : 0 ≤ zcross u (x - p)) (h2 : 0 ≤ zcross u (y - p))
      (h3 : 0 ≤ zcross u (z - p)) : 0 ≤ zcross u (q - p) := by
    rw [zcross_bary_sub hΔ.ne' u p q]
    exact add_nonneg (add_nonneg (mul_nonneg hA h1) (mul_nonneg hB h2)) (mul_nonneg hC h3)
  exact ⟨hside _ _ hx.1 hy.1 hz.1, hside _ _ hx.2.1 hy.2.1 hz.2.1, hside _ _ hx.2.2 hy.2.2 hz.2.2⟩

/-- A point with `baryB = 0`, `baryA > 0`, `baryC > 0` lies in `openSegC a c`. -/
public theorem mem_openSegC_ac_of_bary_pos {q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hB0 : baryB a b c q = 0) (hA : 0 < baryA a b c q) (hC : 0 < baryC a b c q) :
    q ∈ openSegC a c := by
  have hA' : baryA a b c q = 1 - baryC a b c q := by rw [baryA, hB0, sub_zero]
  refine ⟨baryC a b c q, hC, by linarith only [hA, hA'], ?_⟩
  nth_rw 1 [bary_repr hΔ.ne' q]
  simp [hB0, hA']

/-- A point with `baryA = 0`, `baryB > 0`, `baryC > 0` lies in `openSegC b c`. -/
public theorem mem_openSegC_bc_of_bary_pos {q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hA0 : baryA a b c q = 0) (hB : 0 < baryB a b c q) (hC : 0 < baryC a b c q) :
    q ∈ openSegC b c := by
  have hB' : baryB a b c q = 1 - baryC a b c q := by
    linarith only [hA0, show baryA a b c q = 1 - baryB a b c q - baryC a b c q from rfl]
  refine ⟨baryC a b c q, hC, by linarith only [hB, hB'], ?_⟩
  nth_rw 1 [bary_repr hΔ.ne' q]
  simp [hA0, hB']

/-- A point with `baryC = 0`, `baryA > 0`, `baryB > 0` lies in `openSegC a b`. -/
public theorem mem_openSegC_ab_of_bary_pos {q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hC0 : baryC a b c q = 0) (hA : 0 < baryA a b c q) (hB : 0 < baryB a b c q) :
    q ∈ openSegC a b := by
  have hA' : baryA a b c q = 1 - baryB a b c q := by rw [baryA, hC0, sub_zero]
  refine ⟨baryB a b c q, hB, by linarith only [hA, hA'], ?_⟩
  nth_rw 1 [bary_repr hΔ.ne' q]
  simp [hC0, hA']

/-- A point in `closedTri a b c` not on edge `[a, b]` has strictly positive `baryC`. -/
public theorem baryC_pos_of_not_edge_ab {q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hq : q ∈ closedTri a b c) (hqa : q ≠ a) (hqb : q ≠ b) (hqab : q ∉ openSegC a b) :
    0 < baryC a b c q := by
  obtain ⟨hA, hB, hC⟩ := (mem_closedTri_iff_bary hΔ).mp hq
  refine lt_of_le_of_ne hC fun hC0 => ?_
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · exact hqa (bary_eq_a hΔ.ne' hB0.symm hC0.symm)
  · rcases eq_or_lt_of_le hA with hA0 | hApos
    · exact hqb (bary_eq_b hΔ.ne' hA0.symm hC0.symm)
    · exact hqab (mem_openSegC_ab_of_bary_pos hΔ hC0.symm hApos hBpos)

/-- A point in `closedTri a b c` not on edge `[b, c]` has strictly positive `baryA`. -/
public theorem baryA_pos_of_not_edge_bc {q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hq : q ∈ closedTri a b c) (hqb : q ≠ b) (hqc : q ≠ c) (hqbc : q ∉ openSegC b c) :
    0 < baryA a b c q := by
  have heq : baryA a b c q = baryC b c a q := by
    have h1 := baryA_mul a b c q hΔ.ne'
    have h2 := baryC_mul b c a q (zcross_tri_rot a b c ▸ hΔ.ne')
    rw [zcross_tri_rot a b c] at h2
    exact mul_right_cancel₀ hΔ.ne' (h1.trans h2.symm)
  exact heq ▸ baryC_pos_of_not_edge_ab (zcross_tri_rot a b c ▸ hΔ) (closedTri_rot.mp hq)
    hqb hqc hqbc

end BarycentricIdentities

/-! ### Exit rays and triangle-crossing endpoints -/

/-- A segment from `q ∈ closedTri a b c` to `y ∉ closedTri a b c` that does not immediately exit
through a zero-weight face of `q` intersects the boundary of `closedTri a b c` in `openSegC q y`. -/
public theorem triExitRay {a b c q y : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hq : q ∈ closedTri a b c) (hy : y ∉ closedTri a b c)
    (hqA : baryA a b c q = 0 → 0 ≤ baryA a b c y)
    (hqB : baryB a b c q = 0 → 0 ≤ baryB a b c y)
    (hqC : baryC a b c q = 0 → 0 ≤ baryC a b c y) :
    ∃ p ∈ openSegC q y,
      p ∈ openSegC a b ∨ p ∈ openSegC b c ∨ p ∈ openSegC a c ∨ p = a ∨ p = b ∨ p = c := by
  obtain ⟨hAq, hBq, hCq⟩ := (mem_closedTri_iff_bary hΔ).mp hq
  let tOf (q0 y0 : ℝ) : ℝ := if y0 < 0 then q0 / (q0 - y0) else 2
  let tA := tOf (baryA a b c q) (baryA a b c y)
  let tB := tOf (baryB a b c q) (baryB a b c y)
  let tC := tOf (baryC a b c q) (baryC a b c y)
  let t := min tA (min tB tC)
  have ht_pos_of {q0 y0 : ℝ} (hq0 : 0 ≤ q0) (himp : q0 = 0 → 0 ≤ y0) : 0 < tOf q0 y0 := by
    dsimp only [tOf]
    split_ifs with hy0
    · exact div_pos (lt_of_le_of_ne hq0 fun h => by linarith [himp h.symm]) (by linarith)
    · exact two_pos
  have htpos : 0 < t := lt_min (ht_pos_of hAq hqA) (lt_min (ht_pos_of hBq hqB) (ht_pos_of hCq hqC))
  have ht_lt1_of {q0 y0 : ℝ} (hq0 : 0 ≤ q0) (hy0 : y0 < 0) : tOf q0 y0 < 1 := by
    dsimp only [tOf]
    rw [ite_eq_left hy0, div_lt_one (by linarith)]
    linarith
  have htlt1 : t < 1 := by
    by_cases hA : baryA a b c y < 0
    · exact (min_le_left _ _).trans_lt (ht_lt1_of hAq hA)
    · by_cases hB : baryB a b c y < 0
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (ht_lt1_of hBq hB)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (ht_lt1_of hCq <|
          by_contra fun hC => hy ((mem_closedTri_iff_bary hΔ).mpr
            ⟨not_lt.mp hA, not_lt.mp hB, not_lt.mp hC⟩))
  let p : ℂ := ((1 - t : ℝ) : ℂ) * q + (t : ℂ) * y
  have hstep {q0 y0 : ℝ} (hq0 : 0 ≤ q0) (hle : t ≤ tOf q0 y0) :
      0 ≤ (1 - t) * q0 + t * y0 ∧ (t = tOf q0 y0 → (1 - t) * q0 + t * y0 = 0) := by
    dsimp only [tOf] at hle ⊢
    split_ifs at hle ⊢ with hy0
    · refine ⟨by linarith [(le_div_iff₀ (by linarith)).mp hle], fun heq => ?_⟩
      linarith only [(eq_div_iff (by linarith only [hq0, hy0])).mp heq]
    · exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr htlt1.le) hq0)
        (mul_nonneg htpos.le (not_lt.mp hy0)), fun heq => by linarith only [heq, htlt1]⟩
  have hA := hstep hAq (min_le_left _ _)
  have hB := hstep hBq ((min_le_right _ _).trans (min_le_left _ _))
  have hC := hstep hCq ((min_le_right _ _).trans (min_le_right _ _))
  have hpA : 0 ≤ baryA a b c p := (baryA_combo (x := q) (y := y) t).symm ▸ hA.1
  have hpB : 0 ≤ baryB a b c p := (baryB_combo (x := q) (y := y) t).symm ▸ hB.1
  have hpC : 0 ≤ baryC a b c p := (baryC_combo (x := q) (y := y) t).symm ▸ hC.1
  have hzero : baryA a b c p = 0 ∨ baryB a b c p = 0 ∨ baryC a b c p = 0 :=
    (min_choice tA (min tB tC)).elim
      (fun h1 => Or.inl ((baryA_combo (x := q) (y := y) t).trans (hA.2 h1)))
      (fun h2 => (min_choice tB tC).elim
        (fun h2a => Or.inr (Or.inl
          ((baryB_combo (x := q) (y := y) t).trans (hB.2 (h2.trans h2a)))))
        (fun h2b => Or.inr (Or.inr
          ((baryC_combo (x := q) (y := y) t).trans (hC.2 (h2.trans h2b))))))
  refine ⟨p, ⟨t, htpos, htlt1, rfl⟩, ?_⟩
  rcases eq_or_lt_of_le hpA with hA0 | hApos
  · rcases eq_or_lt_of_le hpB with hB0 | hBpos
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (bary_eq_c hΔ.ne' hA0.symm hB0.symm)))))
    · rcases eq_or_lt_of_le hpC with hC0 | hCpos
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (bary_eq_b hΔ.ne' hA0.symm hC0.symm)))))
      · exact Or.inr (Or.inl (mem_openSegC_bc_of_bary_pos hΔ hA0.symm hBpos hCpos))
  · rcases eq_or_lt_of_le hpB with hB0 | hBpos
    · rcases eq_or_lt_of_le hpC with hC0 | hCpos
      · exact Or.inr (Or.inr (Or.inr (Or.inl (bary_eq_a hΔ.ne' hB0.symm hC0.symm))))
      · exact Or.inr (Or.inr (Or.inl (mem_openSegC_ac_of_bary_pos hΔ hB0.symm hApos hCpos)))
    · exact Or.inl (mem_openSegC_ab_of_bary_pos hΔ
        (hzero.resolve_left hApos.ne' |>.resolve_left hBpos.ne') hApos hBpos)

private theorem mem_openSegC_ac_sdiff {a b c p : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hp : p ∈ openSegC a c) : p ∈ closedTri a b c \ {a, b, c} := by
  rcases hp with ⟨t, ht0, ht1, rfl⟩
  have hA : baryA a b c (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * c) = 1 - t := by
    rw [baryA_combo, baryA_self_a, baryA_self_c hΔ.ne']
    ring
  have hB : baryB a b c (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * c) = 0 := by
    rw [baryB_combo, baryB_self_a, baryB_self_c]
    ring
  have hC : baryC a b c (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * c) = t := by
    rw [baryC_combo, baryC_self_a, baryC_self_c hΔ.ne']
    ring
  refine ⟨(mem_closedTri_iff_bary hΔ).mpr ⟨by linarith, hB.symm.le, hC.symm ▸ ht0.le⟩, ?_⟩
  rintro (heq | heq | heq)
  · have := congrArg (baryA a b c) heq
    rw [hA, baryA_self_a] at this
    linarith
  · have := congrArg (baryB a b c) heq
    rw [hB, baryB_self_b hΔ.ne'] at this
    linarith
  · have := congrArg (baryC a b c) heq
    rw [hC, baryC_self_c hΔ.ne'] at this
    linarith

/-- No distinct collinear segment `openSegC x y` with `baryB = 0` at both endpoints can intersect
`openSegC a c` without placing a vertex inside the triangle or on `openSegC x y`. -/
public theorem tri_baryB_zero_collinear_false {a b c x y q : ℂ}
    (hΔ : 0 < zcross (b - a) (c - a)) (hxy : x ≠ y)
    (hne_pair : ¬ ((a = x ∧ c = y) ∨ (a = y ∧ c = x)))
    (ha_not : a ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ closedTri a b c \ {a, b, c}) (hy_not : y ∉ closedTri a b c \ {a, b, c})
    (hBx_zero : baryB a b c x = 0) (hBy_zero : baryB a b c y = 0)
    (hqac : q ∈ openSegC a c) (hqxy : q ∈ openSegC x y) : False := by
  have hcol {w : ℂ} (hBw : baryB a b c w = 0) : zcross (c - a) (w - a) = 0 := by
    have hmul : zcross (w - a) (c - a) = 0 := by
      have := congrArg (· * zcross (b - a) (c - a)) hBw
      rwa [baryB, div_mul_cancel₀ _ hΔ.ne', zero_mul] at this
    rw [zcross_antisymm, hmul, neg_zero]
  have hac_ne : a ≠ c := fun h => by
    subst h
    simp at hΔ
  rcases mem_openSegC_or_of_collinear_inter hac_ne hxy hne_pair (hcol hBx_zero) (hcol hBy_zero)
      ⟨q, hqac, hqxy⟩ with h | h | h | h
  · exact hx_not (mem_openSegC_ac_sdiff hΔ h)
  · exact hy_not (mem_openSegC_ac_sdiff hΔ h)
  · exact ha_not h
  · exact hc_not h

/-- If a segment `openSegC x y` meets `closedTri a b c` at a point with `baryA > 0` and `baryC > 0`
without crossing sides `ab`, `bc` or placing endpoints in the interior, then one of `x, y` must be
`a` or `c`. -/
public theorem tri_cross_endpoints {a b c x y q : ℂ} (hΔ : 0 < zcross (b - a) (c - a))
    (hxy : x ≠ y) (hdisjAB : Disjoint (openSegC x y) (openSegC a b))
    (hdisjBC : Disjoint (openSegC x y) (openSegC b c))
    (ha_not : a ∉ openSegC x y) (hb_not : b ∉ openSegC x y) (hc_not : c ∉ openSegC x y)
    (hx_not : x ∉ closedTri a b c \ {a, b, c})
    (hy_not : y ∉ closedTri a b c \ {a, b, c})
    (hxb : x ≠ b) (hyb : y ≠ b)
    (hq_tri : q ∈ closedTri a b c)
    (hqA : 0 < baryA a b c q) (hqC : 0 < baryC a b c q)
    (hqxy : q ∈ openSegC x y) :
    x = a ∨ y = a ∨ x = c ∨ y = c := by
  by_contra ha
  have ⟨hxa, hya, hxc, hyc⟩ : x ≠ a ∧ y ≠ a ∧ x ≠ c ∧ y ≠ c := by simpa only [not_or] using ha
  have hx0 : x ∉ closedTri a b c := fun hx =>
    hx_not ⟨hx, by rintro (rfl | rfl | rfl) <;> contradiction⟩
  have hy0 : y ∉ closedTri a b c := fun hy =>
    hy_not ⟨hy, by rintro (rfl | rfl | rfl) <;> contradiction⟩
  -- Any exit ray from `q` toward an exterior endpoint must leave through side `openSegC a c`.
  have exit_on_seg {u v : ℂ} (hquv : q ∈ openSegC u v) (hsub : openSegC u v ⊆ openSegC x y)
      (hu0 : u ∉ closedTri a b c) (hBu : baryB a b c q = 0 → 0 ≤ baryB a b c u) :
      ∃ p ∈ openSegC q u, p ∈ openSegC a c := by
    rcases triExitRay hΔ hq_tri hu0 (fun hA0 => by linarith only [hA0, hqA]) hBu
        (fun hC0 => by linarith only [hC0, hqC]) with ⟨p, hpseg, hpcases⟩
    have hpxy : p ∈ openSegC x y := hsub (openSegC_left_sub hquv (openSegC_symm q u ▸ hpseg))
    rcases hpcases with hp | hp | hp | rfl | rfl | rfl
    · exact (Set.disjoint_left.mp hdisjAB hpxy hp).elim
    · exact (Set.disjoint_left.mp hdisjBC hpxy hp).elim
    · exact ⟨p, hpseg, hp⟩
    · exact (ha_not hpxy).elim
    · exact (hb_not hpxy).elim
    · exact (hc_not hpxy).elim
  rcases hqxy with ⟨s0, hs00, hs01, hqs_eq⟩
  have hqxy' : q ∈ openSegC x y := ⟨s0, hs00, hs01, hqs_eq⟩
  have hqy : q ∈ openSegC y x := openSegC_symm x y ▸ hqxy'
  have hBc : baryB a b c q = (1 - s0) * baryB a b c x + s0 * baryB a b c y :=
    hqs_eq ▸ baryB_combo (a := a) (b := b) (c := c) (x := x) (y := y) s0
  obtain ⟨_, hBq_nn, _⟩ := (mem_closedTri_iff_bary hΔ).mp hq_tri
  have exit_baryB_neg {u v : ℂ} (hquv : q ∈ openSegC u v) (hsub : openSegC u v ⊆ openSegC x y)
      (hu0 : u ∉ closedTri a b c) (hBu : baryB a b c q = 0 → 0 ≤ baryB a b c u)
      (hBpos : 0 < baryB a b c q ∨ 0 < baryB a b c u) : baryB a b c u < 0 := by
    rcases exit_on_seg hquv hsub hu0 hBu with ⟨p, ⟨r, hr0, hr1, rfl⟩, hpac⟩
    have hBp : (1 - r) * baryB a b c q + r * baryB a b c u = 0 :=
      (baryB_combo (x := q) (y := u) r).symm.trans (baryB_eq_zero_of_mem_openSegC_ac hpac)
    rcases hBpos with hq_p | hu_p
    · nlinarith only [hr0, hr1, hBq_nn, hBp, hq_p]
    · nlinarith only [hr0, hr1, hBq_nn, hBp, hu_p]
  rcases eq_or_lt_of_le hBq_nn with hB0 | hBpos
  · rw [← hB0] at hBc
    rcases lt_trichotomy (baryB a b c x) 0 with hBx_neg | hBx_zero | hBx_pos
    · have hBy_pos : 0 < baryB a b c y := by nlinarith only [hs00, hs01, hBx_neg, hBc]
      exact hBy_pos.not_gt (exit_baryB_neg hqy (by rw [openSegC_symm]) hy0 (fun _ => hBy_pos.le)
        (Or.inr hBy_pos))
    · have hBy_zero : baryB a b c y = 0 := by
        rw [hBx_zero, mul_zero, zero_add] at hBc
        exact (mul_eq_zero.mp hBc.symm).resolve_left hs00.ne'
      exact tri_baryB_zero_collinear_false hΔ hxy
        (fun h => h.elim (fun ⟨h1, _⟩ => ha (Or.inl h1.symm))
          (fun ⟨h1, _⟩ => ha (Or.inr (Or.inl h1.symm))))
        ha_not hc_not hx_not hy_not hBx_zero hBy_zero
        (mem_openSegC_ac_of_bary_pos hΔ hB0.symm hqA hqC) hqxy'
    · exact hBx_pos.not_gt (exit_baryB_neg hqxy' le_rfl hx0 (fun _ => hBx_pos.le) (Or.inr hBx_pos))
  · have hx_neg := exit_baryB_neg hqxy' le_rfl hx0 (fun h => (hBpos.ne' h).elim) (Or.inl hBpos)
    have hy_neg := exit_baryB_neg hqy (by rw [openSegC_symm]) hy0
      (fun h => (hBpos.ne' h).elim) (Or.inl hBpos)
    nlinarith only [hs00, hs01, hBpos, hBc, hx_neg, hy_neg]

/-! ### Closest collinear vertex and first edge crossing along a ray -/

/-- Among all vertices in `S` on the ray from `m` through `p w₀`, there is a closest vertex `w`
with no other vertex of `S` lying on `openSegC m (p w)`. -/
public theorem ray_closest_vertex {V : Type*} (p : V → ℂ)
    (m : ℂ) (S : Finset V) (hm : ∀ v ∈ S, p v ≠ m) {w₀ : V} (hw₀ : w₀ ∈ S) :
    ∃ w ∈ S,
      0 < zdot (p w - m) (p w₀ - m) ∧
      zcross (p w - m) (p w₀ - m) = 0 ∧
      ∀ v ∈ S, p v ∉ openSegC m (p w) := by
  let R := S.filter fun v => 0 < zdot (p v - m) (p w₀ - m) ∧ zcross (p v - m) (p w₀ - m) = 0
  have hzd0 : 0 < zdot (p w₀ - m) (p w₀ - m) := by
    have h := Complex.normSq_pos.mpr (sub_ne_zero.mpr (hm w₀ hw₀))
    simpa only [Complex.normSq_apply, zdot] using h
  have hR_ne : R.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨hw₀, hzd0, zcross_self _⟩⟩
  rcases Finset.exists_min_image R (fun v => Complex.normSq (p v - m)) hR_ne with ⟨w, hwR, hmin⟩
  obtain ⟨hw_mem, hw_dot, hw_cross⟩ := Finset.mem_filter.mp hwR
  refine ⟨w, hw_mem, hw_dot, hw_cross, fun v hvS ⟨t, ht0, ht1, hv_eq⟩ => ?_⟩
  have hv_sub : p v - m = (t : ℂ) * (p w - m) := openSegC_sub_left hv_eq
  have hzd_v : 0 < zdot (p v - m) (p w₀ - m) := by
    have hscale : zdot ((t : ℂ) * (p w - m)) (p w₀ - m) = t * zdot (p w - m) (p w₀ - m) := by
      simp only [zdot, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    rw [hv_sub, hscale]
    exact mul_pos ht0 hw_dot
  have hle := hmin v (Finset.mem_filter.mpr
    ⟨hvS, hzd_v, by rw [hv_sub, zcross_real_mul_left, hw_cross, mul_zero]⟩)
  have hns : Complex.normSq (p v - m) = t ^ 2 * Complex.normSq (p w - m) := by
    rw [hv_sub, Complex.normSq_mul, Complex.normSq_ofReal, sq]
  have hw_pos : 0 < Complex.normSq (p w - m) :=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (hm w hw_mem))
  have ht2 : t ^ 2 < 1 := by nlinarith only [ht0, ht1]
  nlinarith only [hle, hns, hw_pos, ht2]

private noncomputable def edgeCrossParam {V : Type*} (p : V → ℂ) (a b : ℂ)
    (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y => zcross (p x - a) (p y - p x) / zcross (b - a) (p y - p x),
    fun x y => by
      dsimp only
      have h1 : zcross (p x - a) (p y - p x) = -zcross (p y - a) (p x - p y) := by
        simp only [zcross, Complex.sub_re, Complex.sub_im]
        ring
      have h2 : zcross (b - a) (p y - p x) = -zcross (b - a) (p x - p y) := by
        simp only [zcross, Complex.sub_re, Complex.sub_im]
        ring
      rw [h1, h2, neg_div_neg_eq]⟩ e

private theorem edgeCrossParam_eq_of_mem_openSegC {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {a b q : ℂ} {x y : V} (hab : a ≠ b) (hxy : H.Adj x y)
    (hno_v : ∀ v : V, zpos D.pos v ∉ openSegC a b) (ha_not_v : ∀ v : V, a ≠ zpos D.pos v)
    (ha_no : a ∉ openSegC (zpos D.pos x) (zpos D.pos y))
    (hb_no : b ∉ openSegC (zpos D.pos x) (zpos D.pos y))
    (hqab : q ∈ openSegC a b) (hqxy : q ∈ openSegC (zpos D.pos x) (zpos D.pos y)) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b ∧
      t = edgeCrossParam (zpos D.pos) a b s(x, y) := by
  let p := zpos D.pos
  rcases hqab with ⟨t, ht0, ht1, rfl⟩
  rcases hqxy with ⟨s, hs0, hs1, hqs⟩
  have hlin : (t : ℂ) * (b - a) = (p x - a) + (s : ℂ) * (p y - p x) := by
    have h1 := openSegC_sub_left (a := a) (b := b) (t := t) rfl
    have h2 : (((1 - s : ℝ) : ℂ) * p x + (s : ℂ) * p y) - a =
        (p x - a) + (s : ℂ) * (p y - p x) := by
      push_cast
      ring
    rw [← h1, hqs, h2]
  have hz_eq : t * zcross (b - a) (p y - p x) = zcross (p x - a) (p y - p x) := by
    have h0 := congrArg (fun z => zcross z (p y - p x)) hlin
    simpa only [zcross_real_mul_left, zcross_add_left, zcross_self, mul_zero, add_zero] using h0
  have hden_ne : zcross (b - a) (p y - p x) ≠ 0 := by
    intro hden0
    have hc1 : zcross (b - a) (p x - a) = 0 := by
      have h0 := congrArg (zcross (b - a)) hlin
      simpa only [zcross_real_mul_right, zcross_self, mul_zero, zcross_add_right, hden0,
        add_zero] using h0.symm
    have hc2 : zcross (b - a) (p y - a) = 0 := by
      have : p y - a = (p x - a) + (p y - p x) := by ring
      rw [this, zcross_add_right, hc1, hden0, add_zero]
    have hne_pair : ¬ ((a = p x ∧ b = p y) ∨ (a = p y ∧ b = p x)) := fun h =>
      h.elim (fun ⟨hx, _⟩ => ha_not_v x hx) (fun ⟨hy, _⟩ => ha_not_v y hy)
    rcases mem_openSegC_or_of_collinear_inter hab (fun h => hxy.ne (zpos_inj D.inj h)) hne_pair
        hc1 hc2 ⟨_, ⟨t, ht0, ht1, rfl⟩, hqs ▸ ⟨s, hs0, hs1, rfl⟩⟩ with h | h | h | h
    · exact hno_v x h
    · exact hno_v y h
    · exact ha_no h
    · exact hb_no h
  exact ⟨t, ht0, ht1, rfl, eq_div_of_mul_eq hden_ne hz_eq⟩

/-- If some edge of `H` meets a vertex-free segment `openSegC a b`, there is a first crossing
point `r₁ ∈ openSegC a b` whose open prefix `openSegC a r₁` is disjoint from every edge of `H`. -/
public theorem first_edge_crossing {V : Type*} [Finite V]
    {H : SimpleGraph V} (D : StraightLineDrawing V H)
    (a b : ℂ) (hab : a ≠ b)
    (hno_v : ∀ v : V, zpos D.pos v ∉ openSegC a b)
    (ha_not_v : ∀ v : V, a ≠ zpos D.pos v)
    (ha_no : ∀ x y : V, H.Adj x y →
      ¬ Disjoint (openSegC a b) (openSegC (zpos D.pos x) (zpos D.pos y)) →
      a ∉ openSegC (zpos D.pos x) (zpos D.pos y))
    (hb_no : ∀ x y : V, H.Adj x y → b ∉ openSegC (zpos D.pos x) (zpos D.pos y))
    (hex : ∃ x y : V, H.Adj x y ∧
      ¬ Disjoint (openSegC a b) (openSegC (zpos D.pos x) (zpos D.pos y))) :
    ∃ x₁ y₁ : V, ∃ r₁ : ℂ,
      H.Adj x₁ y₁ ∧
      r₁ ∈ openSegC a b ∧
      r₁ ∈ openSegC (zpos D.pos x₁) (zpos D.pos y₁) ∧
      ∀ c d : V, H.Adj c d →
        Disjoint (openSegC a r₁) (openSegC (zpos D.pos c) (zpos D.pos d)) := by
  have := Fintype.ofFinite V
  classical
  let p := zpos D.pos
  -- Minimize `edgeCrossParam` over all edges crossing `openSegC a b`.
  let bad := H.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun x y => ¬ Disjoint (openSegC a b) (openSegC (p x) (p y)),
      fun x y => by simp only [openSegC_symm]⟩ e
  have hbad_ne : bad.Nonempty :=
    let ⟨x, y, hxy, hnd⟩ := hex
    ⟨s(x, y), Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hxy, hnd⟩⟩
  rcases Finset.exists_min_image bad (edgeCrossParam p a b) hbad_ne with ⟨e₁, he₁, hmin⟩
  induction e₁ using Sym2.ind with | _ x₁ y₁
  obtain ⟨he1_edge, he1_nd⟩ := Finset.mem_filter.mp he₁
  have hadj₁ : H.Adj x₁ y₁ := H.mem_edgeFinset.mp he1_edge
  rcases Set.not_disjoint_iff.mp he1_nd with ⟨r₁, hr1ab, hr1xy⟩
  rcases edgeCrossParam_eq_of_mem_openSegC D hab hadj₁ hno_v ha_not_v
      (ha_no x₁ y₁ hadj₁ he1_nd) (hb_no x₁ y₁ hadj₁) hr1ab hr1xy with
    ⟨t₁, ht10, ht11, hr1_eq, ht1_par⟩
  refine ⟨x₁, y₁, r₁, hadj₁, hr1ab, hr1xy, fun c d hcd => Set.disjoint_left.mpr ?_⟩
  rintro q ⟨u, hu0, hu1, hq_eq⟩ hqcd
  have hq_ab' : q = ((1 - u * t₁ : ℝ) : ℂ) * a + ((u * t₁ : ℝ) : ℂ) * b := by
    rw [hq_eq, hr1_eq]
    push_cast
    ring
  have hqab : q ∈ openSegC a b :=
    ⟨u * t₁, mul_pos hu0 ht10, by nlinarith only [hu0, hu1, ht10, ht11], hq_ab'⟩
  have hcd_nd : ¬ Disjoint (openSegC a b) (openSegC (p c) (p d)) :=
    Set.not_disjoint_iff.mpr ⟨q, hqab, hqcd⟩
  rcases edgeCrossParam_eq_of_mem_openSegC D hab hcd hno_v ha_not_v
      (ha_no c d hcd hcd_nd) (hb_no c d hcd) hqab hqcd with ⟨tc, _, _, hq_tc, htc_par⟩
  have htc_eq : tc = u * t₁ := Complex.ofReal_injective <|
    mul_right_cancel₀ (sub_ne_zero.mpr hab.symm)
      ((openSegC_sub_left hq_tc).symm.trans (openSegC_sub_left hq_ab'))
  have hle := hmin s(c, d) (Finset.mem_filter.mpr ⟨H.mem_edgeFinset.mpr hcd, hcd_nd⟩)
  rw [← ht1_par, ← htc_par] at hle
  nlinarith only [hle, htc_eq, hu1, ht10]

end Cslib.Incidence.PlanarEuler
