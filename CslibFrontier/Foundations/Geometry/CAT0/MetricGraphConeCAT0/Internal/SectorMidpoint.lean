/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.Geometry.CAT0.MetricGraphConeCAT0.Internal.ConeSpace
public import Mathlib.Combinatorics.SimpleGraph.Paths

import CslibFrontier.Foundations.Geometry.CAT0.MetricGraphConeCAT0.Internal.MetricTripod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Sector Midpoints and the Bruhat–Tits CN Inequality (Internal)

Constructs Bruhat–Tits CN midpoints (`Cslib.CAT0.IsPointAt x v (1 / 2) m`) for every pair of
points in `ConeCarrier G ℓ hℓ` whenever every simple cycle `p` in `G` satisfies
`2 * π ≤ p.length * ℓ`.

Degenerate cases (involving the apex or collinear rays at angle `0` or `π`) are handled directly
via the uniform squared-distance formula `dist_sq_coneCarrier`. Open sectors (`0 < θ < π`) place
the midpoint along a metric-graph geodesic at the Euclidean comparison midpoint `(r_m, α)` and
discharge the cosine CN inequality in the large-perimeter (`≥ 2 * π`) and tripod (`< 2 * π`)
regimes.

Imported privately by `CslibFrontier.Foundations.Geometry.CAT0.MetricGraphConeCAT0`.

## Main results

* `Cslib.CAT0.MetricGraphConeCAT0.Internal.exists_mid_coneCarrier`: every pair of points in
  `ConeCarrier G ℓ hℓ` admits a Bruhat–Tits CN midpoint under the `2 * π` girth bound.
-/

namespace Cslib.CAT0.MetricGraphConeCAT0.Internal

open SimpleGraph.MetricGraph
open Cslib.ForMathlib.SimpleGraph.MetricGraph.IsGeodesic (dist_left dist_right)

universe u

/-! ### 1. Euclidean sector midpoint trigonometry and cosine CN inequalities -/

section SectorTrig

private lemma sector_midpoint_params {r₁ r₂ θ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) :
    ∃ r_m α : ℝ, 0 < r_m ∧ 0 < α ∧ α < θ ∧
      4 * r_m ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos θ ∧
      2 * r_m ≤ r₁ + r₂ ∧
      r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m ∧
      r₁ * Real.sin α = r₂ * Real.sin (θ - α) := by
  let mx := (r₁ + r₂ * Real.cos θ) / 2
  let my := r₂ * Real.sin θ / 2
  have hmy : 0 < my := half_pos (mul_pos hr₂ (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ))
  let r_m := Real.sqrt (mx ^ 2 + my ^ 2)
  have hrm_sq : r_m ^ 2 = mx ^ 2 + my ^ 2 := Real.sq_sqrt (by positivity)
  have hrm_pos : 0 < r_m := Real.sqrt_pos.mpr (by positivity)
  have h4rm : 4 * r_m ^ 2 = r₁ ^ 2 + r₂ ^ 2 + 2 * r₁ * r₂ * Real.cos θ := by
    rw [hrm_sq]
    linear_combination r₂ ^ 2 * Real.cos_sq_add_sin_sq θ
  let α := Real.arccos (mx / r_m)
  have hrm_cos : r_m * Real.cos α = mx := by
    rw [Real.cos_arccos ((lt_div_iff₀ hrm_pos).mpr (by nlinarith only [hrm_sq, hmy, hrm_pos])).le
      ((div_lt_one hrm_pos).mpr (by nlinarith only [hrm_sq, hmy, hrm_pos])).le,
      mul_div_cancel₀ _ hrm_pos.ne']
  have hrm_sin : r_m * Real.sin α = my := by
    rw [Real.sin_arccos, show 1 - (mx / r_m) ^ 2 = (my / r_m) ^ 2 by
        field_simp [hrm_pos.ne']
        linarith [hrm_sq],
      Real.sqrt_sq (by positivity), mul_div_cancel₀ _ hrm_pos.ne']
  have hα0 : 0 < α := (Real.arccos_nonneg _).lt_of_ne' fun h => by
    have h' : α = 0 := h
    rw [h', Real.sin_zero, mul_zero] at hrm_sin
    linarith
  have hα_lt_θ : α < θ := by_contra fun hge => by
    have hsin : r_m * Real.sin (θ - α) = r₁ * Real.sin θ / 2 := by
      rw [Real.sin_sub]
      linear_combination Real.sin θ * hrm_cos - Real.cos θ * hrm_sin
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr (not_lt.mp hge))
      (by linarith [Real.arccos_le_pi (mx / r_m)])
    rw [← neg_sub, Real.sin_neg] at hnn
    nlinarith only [hrm_pos, hr₁, Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ, hsin, hnn]
  refine ⟨r_m, α, hrm_pos, hα0, hα_lt_θ, h4rm,
    by nlinarith only [h4rm, hrm_pos, hr₁, hr₂, mul_pos hr₁ hr₂, Real.cos_le_one θ],
    mul_left_cancel₀ hrm_pos.ne' ?_, mul_left_cancel₀ hrm_pos.ne' ?_⟩
  · rw [Real.cos_sub]
    linear_combination (r₁ + r₂ * Real.cos θ) * hrm_cos + (r₂ * Real.sin θ) * hrm_sin - 2 * hrm_sq
  · rw [Real.sin_sub]
    linear_combination (r₁ + r₂ * Real.cos θ) * hrm_sin - (r₂ * Real.sin θ) * hrm_cos

private lemma two_rm_cos_minus {r₁ r₂ r_m θ α : ℝ}
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (θ - α)) (ψ : ℝ) :
    2 * r_m * Real.cos ψ = r₁ * Real.cos (ψ - α) + r₂ * Real.cos (ψ + (θ - α)) := by
  rw [Real.cos_sub ψ α, Real.cos_add ψ (θ - α)]
  linear_combination -Real.cos ψ * hid1 - Real.sin ψ * hid2

private lemma sector_ids_swap {r₁ r₂ r_m θ α : ℝ}
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (θ - α)) :
    r₂ * Real.cos (θ - α) + r₁ * Real.cos (θ - (θ - α)) = 2 * r_m ∧
      r₂ * Real.sin (θ - α) = r₁ * Real.sin (θ - (θ - α)) := by
  rw [sub_sub_cancel]
  exact ⟨by linarith, hid2.symm⟩

private lemma cosine_cn_large_perim {r₁ r₂ r_m θ α α₁ α₂ φ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrm : 0 < r_m)
    (hα0 : 0 < α) (hαθ : α < θ) (hθπ : θ < Real.pi)
    (hα1_π : α₁ ≤ Real.pi) (hα2_π : α₂ ≤ Real.pi)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ α₁ + α) (hφ2 : φ ≤ α₂ + (θ - α))
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (θ - α))
    (hperim : 2 * Real.pi ≤ α₁ + α₂ + θ) :
    r₁ * Real.cos α₁ + r₂ * Real.cos α₂ ≤ 2 * r_m * Real.cos φ := by
  wlog hle : α₁ + α ≤ α₂ + (θ - α) generalizing r₁ r₂ α α₁ α₂
  · obtain ⟨hid1', hid2'⟩ := sector_ids_swap hid1 hid2
    rw [add_comm]
    exact this hr₂ hr₁ (by linarith) (by linarith) hα2_π hα1_π hφ2 (by linarith) hid1' hid2'
      (by linarith) (by linarith)
  rcases le_or_gt (α₁ + α) Real.pi with h1 | h1
  · have hcos_φ := Real.cos_le_cos_of_nonneg_of_le_pi hφ0 h1 hφ1
    have hcos_2 : Real.cos α₂ ≤ Real.cos (α₁ + θ) := Real.cos_two_pi_sub (α₁ + θ) ▸
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hα2_π (by linarith)
    have hmid := two_rm_cos_minus hid1 hid2 (α₁ + α)
    rw [add_sub_cancel_right, show α₁ + α + (θ - α) = α₁ + θ by ring] at hmid
    nlinarith only [hr₂, hrm, hcos_2, hcos_φ, hmid]
  · have hcos_1 : Real.cos α₁ ≤ -Real.cos α := Real.cos_pi_sub α ▸
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hα1_π (by linarith)
    have hcos_2 : Real.cos α₂ ≤ -Real.cos (θ - α) := Real.cos_pi_sub (θ - α) ▸
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) hα2_π (by linarith)
    nlinarith only [hr₁, hr₂, hrm, hcos_1, hcos_2, hid1, Real.neg_one_le_cos φ]

private lemma cosine_cn_tripod {r₁ r₂ r_m θ α Lx Ly h φ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrm : 0 < r_m)
    (hLx0 : 0 ≤ Lx) (hLy0 : 0 ≤ Ly) (hh0 : 0 ≤ h)
    (hθ_eq : Lx + Ly = θ) (h1_lt : Lx + h < Real.pi) (h2_lt : Ly + h < Real.pi)
    (hα0 : 0 < α) (hαθ : α < θ) (hφ0 : 0 ≤ φ) (hφ_le : φ ≤ h + |α - Lx|)
    (hid1 : r₁ * Real.cos α + r₂ * Real.cos (θ - α) = 2 * r_m)
    (hid2 : r₁ * Real.sin α = r₂ * Real.sin (θ - α)) :
    r₁ * Real.cos (Lx + h) + r₂ * Real.cos (Ly + h) ≤ 2 * r_m * Real.cos φ := by
  wlog hle : Lx ≤ α generalizing r₁ r₂ α Lx Ly
  · obtain ⟨hid1', hid2'⟩ := sector_ids_swap hid1 hid2
    rw [add_comm]
    exact this hr₂ hr₁ hLy0 hLx0 (by linarith) h2_lt h1_lt (by linarith) (by linarith)
      (by rwa [show (θ - α) - Ly = -(α - Lx) by linarith, abs_neg]) hid1' hid2' (by linarith)
  let ψ := h + (α - Lx)
  have hcos_φ : Real.cos ψ ≤ Real.cos φ := Real.cos_le_cos_of_nonneg_of_le_pi hφ0 (by linarith)
    (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hφ_le)
  have hid_ψ : 2 * r_m * Real.cos ψ = r₁ * Real.cos (h - Lx) + r₂ * Real.cos (Ly + h) := by
    rw [two_rm_cos_minus hid1 hid2 ψ, show ψ - α = h - Lx by linarith,
      show ψ + (θ - α) = Ly + h by linarith]
  have hdiff : Real.cos (Lx + h) ≤ Real.cos (h - Lx) := by
    rw [add_comm Lx h, Real.cos_add, Real.cos_sub]
    linarith only [mul_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hh0 (by linarith only [h1_lt, hLx0]))
      (Real.sin_nonneg_of_nonneg_of_le_pi hLx0 (by linarith only [h1_lt, hh0]))]
  nlinarith only [hr₁, hrm, hcos_φ, hid_ψ, hdiff]

end SectorTrig

/-! ### 2. Midpoint construction across degenerate and open-sector cases -/

section Midpoints

variable {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}

/-- Unifying criterion for a Bruhat–Tits CN midpoint in `ConeCarrier`: matching the Euclidean
comparison midpoint radius `4 r_m² = r_x² + r_v² + 2 r_x r_v cos ∠(x, v)` together with the cosine
inequality against every point `z` yields `IsPointAt x v (1 / 2) m`. -/
private lemma isPointAt_half_of_cone_cosine {x v m : ConeCarrier G ℓ hℓ}
    (h4 : 4 * coneRad m ^ 2 =
      coneRad x ^ 2 + coneRad v ^ 2 + 2 * coneRad x * coneRad v * Real.cos (coneAng x v))
    (hcos : ∀ z, coneRad x * Real.cos (coneAng z x) + coneRad v * Real.cos (coneAng z v) ≤
      2 * coneRad m * Real.cos (coneAng z m)) :
    IsPointAt x v (1 / 2) m := fun z => by
  simp only [dist_sq_coneCarrier]
  nlinarith only [h4, hcos z, coneRad_nonneg z]

private lemma exists_mid_apex_left (v : ConeCarrier G ℓ hℓ) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt (.apex : ConeCarrier G ℓ hℓ) v (1 / 2) m := by
  cases v with
  | apex => exact ⟨.apex, isPointAt_half_of_cone_cosine (by grind) fun _ => by grind⟩
  | ray q r₂ hr₂ =>
    refine ⟨.ray q (r₂ / 2) (half_pos hr₂), isPointAt_half_of_cone_cosine (by grind) fun z => ?_⟩
    rw [coneRad_apex, coneRad_ray, coneRad_ray, coneAng_ray_right z q (half_pos hr₂) hr₂]
    linarith

private lemma exists_mid_same_ray {p q : ConeBase G ℓ hℓ} (hpq : p = q)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt (.ray p r₁ hr₁) (.ray q r₂ hr₂) (1 / 2) m :=
  hpq ▸ ⟨.ray p ((r₁ + r₂) / 2) (half_pos (add_pos hr₁ hr₂)), isPointAt_half_of_cone_cosine
    (by grind [dist_self, Real.cos_zero]) fun z => by
      rw [coneRad_ray, coneRad_ray, coneRad_ray,
        coneAng_ray_right z p (half_pos (add_pos hr₁ hr₂)) hr₁, coneAng_ray_right z p hr₂ hr₁]
      linarith⟩

private lemma exists_mid_collinear (G : SimpleGraph V) (hℓ : 0 < ℓ)
    {p q : ConeBase G ℓ hℓ} (hdpq : dist p q = Real.pi)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt (.ray p r₁ hr₁) (.ray q r₂ hr₂) (1 / 2) m := by
  wlog hle : r₁ ≤ r₂ generalizing p q r₁ r₂
  · obtain ⟨m, hm⟩ := this (dist_comm p q ▸ hdpq) hr₂ hr₁ (le_of_not_ge hle)
    exact ⟨m, by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hm.symm⟩
  have hcos_sum : ∀ z : ConeCarrier G ℓ hℓ,
      Real.cos (coneAng z (.ray p r₁ hr₁)) + Real.cos (coneAng z (.ray q r₂ hr₂)) ≤ 0
    | .apex => by grind [Real.cos_pi]
    | .ray w _ _ => by
      rw [coneAng_ray_ray, coneAng_ray_ray]
      linarith [Real.cos_pi_sub (dist w q) ▸ Real.cos_le_cos_of_nonneg_of_le_pi
        (sub_nonneg.mpr (dist_coneBase_le_pi G ℓ hℓ w q)) (dist_coneBase_le_pi G ℓ hℓ w p)
        (by linarith [dist_comm p w ▸ dist_triangle p w q])]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact ⟨.apex, isPointAt_half_of_cone_cosine (by grind [Real.cos_pi]) fun z => by
      rw [coneRad_apex, coneRad_ray, coneRad_ray]
      nlinarith only [hcos_sum z, hr₁]⟩
  · refine ⟨.ray q ((r₂ - r₁) / 2) (half_pos (sub_pos.mpr hlt)),
      isPointAt_half_of_cone_cosine (by grind [Real.cos_pi]) fun z => ?_⟩
    rw [coneRad_ray, coneRad_ray, coneRad_ray,
      coneAng_ray_right z q (half_pos (sub_pos.mpr hlt)) hr₂]
    nlinarith only [hcos_sum z, hr₁]

private lemma dist_lt_pi_of_perim_lt_two_pi (G : SimpleGraph V) (hℓ : 0 < ℓ)
    {p q r : ConeBase G ℓ hℓ}
    (hperim : dist p q + dist p r + dist q r < 2 * Real.pi) : dist p q < Real.pi := by
  by_contra hge
  have heq : dist p q = Real.pi := le_antisymm (dist_coneBase_le_pi G ℓ hℓ p q) (not_lt.mp hge)
  linarith [dist_comm r q ▸ dist_triangle p r q]

section SectorSameComp

variable (G : SimpleGraph V) (hℓ : 0 < ℓ)
  (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
  (c : G.ConnectedComponent)
  {x₀ y₀ w₀ : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)}
  {γ : ℝ → SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)} (hγ : IsGeodesic x₀ y₀ γ)
  {r₁ r₂ r_m α : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hrm_pos : 0 < r_m)
  (hθ_ltπ : dist (ConeBase.mk c x₀) ⟨c, y₀⟩ < Real.pi)
  (hα0 : 0 < α) (hαθ : α < dist (ConeBase.mk c x₀) ⟨c, y₀⟩)
  (hid1 : r₁ * Real.cos α + r₂ * Real.cos (dist (ConeBase.mk c x₀) ⟨c, y₀⟩ - α) = 2 * r_m)
  (hid2 : r₁ * Real.sin α = r₂ * Real.sin (dist (ConeBase.mk c x₀) ⟨c, y₀⟩ - α))

include hgirth hγ hr₁ hr₂ hrm_pos hθ_ltπ hα0 hαθ hid1 hid2

private lemma cosine_cn_sector_small_perim
    (hsmall : dist (ConeBase.mk c w₀) ⟨c, x₀⟩ + dist (ConeBase.mk c w₀) ⟨c, y₀⟩ +
        dist (ConeBase.mk c x₀) ⟨c, y₀⟩ < 2 * Real.pi) :
    r₁ * Real.cos (dist (ConeBase.mk c w₀) ⟨c, x₀⟩) +
        r₂ * Real.cos (dist (ConeBase.mk c w₀) ⟨c, y₀⟩) ≤
      2 * r_m * Real.cos (dist (ConeBase.mk c w₀) ⟨c, γ α⟩) := by
  have hθ_val := dist_coneBase_eq_of_lt_pi G ℓ hℓ c hθ_ltπ
  have hα1_eq : dist (ConeBase.mk c w₀) ⟨c, x₀⟩ = dist x₀ w₀ :=
    (dist_coneBase_eq_of_lt_pi G ℓ hℓ c
      (dist_lt_pi_of_perim_lt_two_pi G hℓ (r := ⟨c, y₀⟩) hsmall)).trans (dist_comm _ _)
  have hα2_eq : dist (ConeBase.mk c w₀) ⟨c, y₀⟩ = dist y₀ w₀ :=
    (dist_coneBase_eq_of_lt_pi G ℓ hℓ c (dist_lt_pi_of_perim_lt_two_pi G hℓ (r := ⟨c, x₀⟩)
      (by linarith [dist_comm (ConeBase.mk c y₀) ⟨c, x₀⟩]))).trans (dist_comm _ _)
  set Lx := (dist x₀ y₀ + dist x₀ w₀ - dist y₀ w₀) / 2 with hLx_def
  set Ly := (dist x₀ y₀ + dist y₀ w₀ - dist x₀ w₀) / 2 with hLy_def
  set h := (dist x₀ w₀ + dist y₀ w₀ - dist x₀ y₀) / 2 with hh_def
  have hLx0 : 0 ≤ Lx := by linarith [dist_comm y₀ x₀ ▸ dist_triangle y₀ x₀ w₀]
  have hLy0 : 0 ≤ Ly := by linarith [dist_triangle x₀ y₀ w₀]
  have hh0 : 0 ≤ h := by linarith [dist_comm w₀ y₀ ▸ dist_triangle x₀ w₀ y₀]
  have hφ_le : dist (ConeBase.mk c w₀) ⟨c, γ α⟩ ≤ h + |α - Lx| := by
    rw [dist_coneBase_same]
    refine (min_le_right _ _).trans ((dist_triangle w₀ (γ Lx) (γ α)).trans_eq ?_)
    rw [dist_geodesic_tripod_eq hℓ rfl (compGraph_girth hgirth c) hγ (by linarith),
      hγ.dist_eq ⟨hLx0, by linarith⟩ ⟨hα0.le, (hαθ.trans_eq hθ_val).le⟩, abs_sub_comm]
  rw [show dist (ConeBase.mk c w₀) ⟨c, x₀⟩ = Lx + h by linarith,
    show dist (ConeBase.mk c w₀) ⟨c, y₀⟩ = Ly + h by linarith]
  exact cosine_cn_tripod hr₁ hr₂ hrm_pos hLx0 hLy0 hh0 (by linarith)
    (by linarith) (by linarith) hα0 hαθ dist_nonneg hφ_le hid1 hid2

private lemma cosine_cn_sector_same_comp :
    r₁ * Real.cos (dist (ConeBase.mk c w₀) ⟨c, x₀⟩) +
        r₂ * Real.cos (dist (ConeBase.mk c w₀) ⟨c, y₀⟩) ≤
      2 * r_m * Real.cos (dist (ConeBase.mk c w₀) ⟨c, γ α⟩) := by
  let θ := dist (ConeBase.mk c x₀) ⟨c, y₀⟩
  have hα_le : α ≤ dist x₀ y₀ := (hαθ.trans_eq (dist_coneBase_eq_of_lt_pi G ℓ hℓ c hθ_ltπ)).le
  have hφ1 : dist (ConeBase.mk c w₀) ⟨c, γ α⟩ ≤ dist (ConeBase.mk c w₀) ⟨c, x₀⟩ + α :=
    (dist_triangle (ConeBase.mk c w₀) ⟨c, x₀⟩ ⟨c, γ α⟩).trans_eq <| congrArg _ <| by
      rw [dist_coneBase_same, dist_left hγ ⟨hα0.le, hα_le⟩, min_eq_right (hαθ.trans hθ_ltπ).le]
  have hφ2 : dist (ConeBase.mk c w₀) ⟨c, γ α⟩ ≤ dist (ConeBase.mk c w₀) ⟨c, y₀⟩ + (θ - α) :=
    (dist_triangle (ConeBase.mk c w₀) ⟨c, y₀⟩ ⟨c, γ α⟩).trans_eq <| congrArg _ <| by
      rw [dist_coneBase_same, dist_comm, dist_right hγ ⟨hα0.le, hα_le⟩,
        ← dist_coneBase_eq_of_lt_pi G ℓ hℓ c hθ_ltπ, min_eq_right (by linarith)]
  rcases le_or_gt (2 * Real.pi)
      (dist (ConeBase.mk c w₀) ⟨c, x₀⟩ + dist (ConeBase.mk c w₀) ⟨c, y₀⟩ + θ) with
    hlarge | hsmall
  · exact cosine_cn_large_perim hr₁ hr₂ hrm_pos hα0 hαθ hθ_ltπ
      (dist_coneBase_le_pi G ℓ hℓ _ _) (dist_coneBase_le_pi G ℓ hℓ _ _)
      dist_nonneg hφ1 hφ2 hid1 hid2 hlarge
  · exact cosine_cn_sector_small_perim G hℓ hgirth c hγ hr₁ hr₂ hrm_pos hθ_ltπ hα0 hαθ hid1 hid2
      hsmall

end SectorSameComp

private lemma exists_mid_sector (G : SimpleGraph V) (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    {p q : ConeBase G ℓ hℓ} (hθ_pos : 0 < dist p q) (hθ_ltπ : dist p q < Real.pi)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt (.ray p r₁ hr₁) (.ray q r₂ hr₂) (1 / 2) m := by
  rcases p with ⟨c₁, x₀⟩
  rcases q with ⟨c₂, y₀⟩
  obtain rfl : c₁ = c₂ := by_contra fun hne => by
    linarith [dist_coneBase_of_ne G ℓ hℓ (p := ⟨c₁, x₀⟩) (q := ⟨c₂, y₀⟩) hne]
  obtain ⟨r_m, α, hrm_pos, hα0, hαθ, h4rm, h2rm_le, hid1, hid2⟩ :=
    sector_midpoint_params hr₁ hr₂ hθ_pos hθ_ltπ
  obtain ⟨γ, hγ⟩ := exists_isGeodesic x₀ y₀
  refine ⟨.ray ⟨c₁, γ α⟩ r_m hrm_pos, isPointAt_half_of_cone_cosine
    (by simpa only [coneRad_ray, coneAng_ray_ray] using h4rm) fun z => ?_⟩
  cases z with
  | apex =>
    simp only [coneRad_ray, coneAng_apex_ray, Real.cos_pi]
    linarith
  | ray wz _ _ =>
    rcases wz with ⟨cw, w₀⟩
    by_cases hcw : cw = c₁
    · subst hcw
      rw [coneRad_ray, coneRad_ray, coneRad_ray, coneAng_ray_ray, coneAng_ray_ray, coneAng_ray_ray]
      exact cosine_cn_sector_same_comp G hℓ hgirth cw (w₀ := w₀) hγ hr₁ hr₂ hrm_pos hθ_ltπ
        hα0 hαθ hid1 hid2
    · simp only [coneRad_ray, coneAng_ray_ray,
        dist_coneBase_of_ne G ℓ hℓ (p := ⟨cw, w₀⟩) (q := ⟨c₁, x₀⟩) hcw,
        dist_coneBase_of_ne G ℓ hℓ (p := ⟨cw, w₀⟩) (q := ⟨c₁, y₀⟩) hcw,
        dist_coneBase_of_ne G ℓ hℓ (p := ⟨cw, w₀⟩) (q := ⟨c₁, γ α⟩) hcw, Real.cos_pi]
      linarith

end Midpoints

public section MainMidpoint

/-- Every pair of points in `ConeCarrier G ℓ hℓ` has a Bruhat–Tits CN midpoint whenever every
simple cycle in `G` has length at least `2 * π / ℓ`. -/
theorem exists_mid_coneCarrier {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (x v : ConeCarrier G ℓ hℓ) :
    ∃ m : ConeCarrier G ℓ hℓ, IsPointAt x v (1 / 2) m := by
  cases x with
  | apex => exact exists_mid_apex_left v
  | ray p r₁ hr₁ =>
    cases v with
    | apex =>
      obtain ⟨m, hm⟩ := exists_mid_apex_left (.ray p r₁ hr₁)
      exact ⟨m, by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hm.symm⟩
    | ray q r₂ hr₂ =>
      rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := q)) with hθ_eq0 | hθ_pos
      · exact exists_mid_same_ray (eq_of_dist_eq_zero hθ_eq0.symm) hr₁ hr₂
      rcases eq_or_lt_of_le (dist_coneBase_le_pi G ℓ hℓ p q) with hθ_eqπ | hθ_ltπ
      · exact exists_mid_collinear G hℓ hθ_eqπ hr₁ hr₂
      · exact exists_mid_sector G hℓ hgirth hθ_pos hθ_ltπ hr₁ hr₂

end MainMidpoint

end Cslib.CAT0.MetricGraphConeCAT0.Internal
