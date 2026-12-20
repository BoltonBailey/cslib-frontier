/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.CAT0.Angle
public import CslibFrontier.Foundations.Geometry.CAT0.TangentCone
import Mathlib.Analysis.Complex.Basic
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete CAT(0) Ptolemy Inequality and Supporting Tangent-Cone Lemmas

This module proves the four-point Ptolemy inequality for every complete CAT(0) metric space `Y`
(`Cslib.CompleteCAT0Space Y`) and collects supporting tangent-cone and weighted barycenter
first-variation steps built on `Cslib.CAT0.Basic`, `Cslib.CAT0.Geodesic`, `Cslib.CAT0.Angle`, and
`Cslib.CAT0.TangentCone`:

1. **Four-point Ptolemy inequality in complete CAT(0) spaces (`Cslib.CAT0.ptolemy`)**
   [FoertschLytchakSchroeder2007, §§1–2]:
   Every quadruple `a b c d : Y` in a `CompleteCAT0Space Y` satisfies
   `dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c`.
   This formalizes the forward CAT(0)-implies-Ptolemy implication of
   [FoertschLytchakSchroeder2007, Theorem 1.3] (arXiv:0705.1042) and its direct discussion in
   `§§1–2`, restricted to complete CAT(0) spaces; the converse characterization of Theorem 1.3
   (that Busemann convexity together with the Ptolemy inequality implies CAT(0)) is not formalized
   here. The proof is elementary and trigonometry-free: degenerate zero distances are handled
   directly; otherwise the comparison triangles at `a` and `c` are placed in `ℂ`. When the
   comparison cosines at `a` (or symmetrically at `c`) satisfy `u₁ + u₂ ≤ 0`, placing `d̄'` on the
   opposite ray from `b̄` already yields Ptolemy via `Complex` cross-ratios; otherwise the Euclidean
   segment `[b̄, d̄]` meets `[ā, c̄]` at `m̄ = t * |ac|` (`t ∈ (0, 1)`), where `geod a c t` yields
   `dist b d ≤ dist b (geod a c t) + dist (geod a c t) d ≤ ‖b̄ - d̄‖` and `Complex` Ptolemy
   concludes.
2. **Supporting secant-ratio, tangent-cone, and barycenter first-variation steps**:
   Using `Cslib.CAT0.geod` and `Cslib.CAT0.cos₀`, we record the secant-ratio monotonicity step
   `t ↦ dist (geod p a t) (geod p b t) / t` on `(0, 1]` (`Cslib.CAT0.secant_mono`, a direct
   corollary of `dist_geod_geod_le` and `geod_geod`), define the universe-polymorphic algebraic
   tangent-cone squared distance `Cslib.CAT0.tangentDistSq p a b` as
   `dist p a ^ 2 + dist p b ^ 2 - 2 * dist p a * dist p b * cos₀ p a b`, bridge it both to the
   secant infimum (`Cslib.CAT0.tangentDistSq_eq_sInf`) and to
   `dist (Tangent.log p a) (Tangent.log p b) ^ 2` (`Cslib.CAT0.tangentDistSq_eq_dist_log_sq`), and
   derive intermediate weighted barycenter optimality and variance-transfer steps from an assumed
   `IsBarycenter π x p` witness via `Cslib.CAT0.sum_mul_cos₀_le_of_isBarycenter`
   (`Cslib.CAT0.barycenter_first_variation` and `Cslib.CAT0.variance_le_two_mul_tangentDistSq`).
   These Part 2 declarations are supporting intermediate steps built
   on the existing `CAT0` modules, not standalone formalizations of general barycenter existence
   or NPC characterization theorems.

## Main definitions

* `Cslib.CAT0.tangentDistSq`: universe-polymorphic tangent-cone squared distance
  `dist p a ^ 2 + dist p b ^ 2 - 2 * dist p a * dist p b * cos₀ p a b`.

## Main results

* `Cslib.CAT0.ptolemy`: four-point Ptolemy inequality in every `CompleteCAT0Space`
  (forward CAT(0)-implies-Ptolemy direction of [FoertschLytchakSchroeder2007, Theorem 1.3] and
  `§§1–2`, restricted to complete CAT(0) spaces).
* Supporting intermediate steps: `Cslib.CAT0.secant_mono`, `Cslib.CAT0.tangentDistSq_eq_sInf`,
  `Cslib.CAT0.tangentDistSq_eq_dist_log_sq`, `Cslib.CAT0.barycenter_first_variation`, and
  `Cslib.CAT0.variance_le_two_mul_tangentDistSq`.

## References

* [T. Foertsch, A. Lytchak, V. Schroeder, *Nonpositive Curvature and the Ptolemy
  Inequality*][FoertschLytchakSchroeder2007], §§1–2 and the forward CAT(0)-implies-Ptolemy
  direction of Theorem 1.3 (arXiv:0705.1042)
-/

public section

namespace Cslib.CAT0

open Filter Finset Topology Set
open scoped BigOperators

variable {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]

/-! ### Part 1: Universal `CompleteCAT0Space` Ptolemy Inequality -/

private theorem ptolemy_complex (a b c d : ℂ) :
    ‖a - c‖ * ‖b - d‖ ≤ ‖a - b‖ * ‖c - d‖ + ‖a - d‖ * ‖b - c‖ := by
  have hid : (a - c) * (b - d) = (a - b) * (c - d) + (a - d) * (b - c) := by ring
  calc ‖a - c‖ * ‖b - d‖ = ‖(a - c) * (b - d)‖ := (norm_mul _ _).symm
    _ = ‖(a - b) * (c - d) + (a - d) * (b - c)‖ := by rw [hid]
    _ ≤ ‖(a - b) * (c - d)‖ + ‖(a - d) * (b - c)‖ := norm_add_le _ _
    _ = ‖a - b‖ * ‖c - d‖ + ‖a - d‖ * ‖b - c‖ := by rw [norm_mul, norm_mul]

private theorem complex_norm_sq_mk (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

private theorem norm_eq_of_sq_eq {z : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ‖z‖ ^ 2 = r ^ 2) :
    ‖z‖ = r := by
  nlinarith [norm_nonneg z]

/-- Complex point with polar radius `r`, cosine `u`, and sine `s`. -/
private noncomputable def polarPt (r u s : ℝ) : ℂ :=
  ((r * u : ℝ) : ℂ) + ((r * s : ℝ) : ℂ) * Complex.I

private theorem norm_polarPt_sub_real_sq (r u s w : ℝ) (hs : s ^ 2 = 1 - u ^ 2) :
    ‖polarPt r u s - (w : ℂ)‖ ^ 2 = r ^ 2 - 2 * r * w * u + w ^ 2 := by
  have heq : polarPt r u s - (w : ℂ) =
      ((r * u - w : ℝ) : ℂ) + ((r * s : ℝ) : ℂ) * Complex.I := by
    unfold polarPt
    push_cast
    ring
  rw [heq, complex_norm_sq_mk]
  linear_combination r ^ 2 * hs

private theorem norm_polarPt_eq {r u s : ℝ} (hr : 0 ≤ r) (hs : s ^ 2 = 1 - u ^ 2) :
    ‖polarPt r u s‖ = r :=
  norm_eq_of_sq_eq hr <| by simpa using norm_polarPt_sub_real_sq r u s 0 hs

/-- Euclidean comparison cosine at `x` of the triangle `(x, y, z)`. -/
private noncomputable def compCos (x y z : Y) : ℝ :=
  pairing x y z / (dist x y * dist x z)

omit [CompleteCAT0Space Y] in
private theorem abs_compCos_le_one {x y z : Y} (hxy : 0 < dist x y) (hxz : 0 < dist x z) :
    |compCos x y z| ≤ 1 := by
  rw [compCos, abs_div, abs_of_pos (mul_pos hxy hxz), div_le_one (mul_pos hxy hxz)]
  exact abs_pairing_le x y z

omit [CompleteCAT0Space Y] in
private theorem sq_sqrt_one_sub_compCos_sq {x y z : Y} (hxy : 0 < dist x y) (hxz : 0 < dist x z) :
    √(1 - compCos x y z ^ 2) ^ 2 = 1 - compCos x y z ^ 2 :=
  Real.sq_sqrt (by nlinarith [abs_le.mp (abs_compCos_le_one hxy hxz)])

omit [CompleteCAT0Space Y] in
private theorem two_mul_compCos {x y z : Y} (hxy : 0 < dist x y) (hxz : 0 < dist x z) :
    2 * dist x y * dist x z * compCos x y z = dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2 := by
  rw [compCos, pairing]
  field_simp

omit [CompleteCAT0Space Y] in
private theorem norm_polarPt_sub_mul_sq {x y z : Y} {s : ℝ}
    (hxy : 0 < dist x y) (hxz : 0 < dist x z) (hs : s ^ 2 = 1 - compCos x y z ^ 2) (t : ℝ) :
    ‖polarPt (dist x y) (compCos x y z) s - ((t * dist x z : ℝ) : ℂ)‖ ^ 2 =
      (1 - t) * dist x y ^ 2 + t * dist y z ^ 2 - t * (1 - t) * dist x z ^ 2 := by
  rw [norm_polarPt_sub_real_sq _ _ _ _ hs]
  linear_combination -t * two_mul_compCos hxy hxz

omit [CompleteCAT0Space Y] in
private theorem dist_le_norm_polarPt_sub_real {a b c m : Y} {s t : ℝ}
    (hab : 0 < dist a b) (hac : 0 < dist a c) (hs : s ^ 2 = 1 - compCos a b c ^ 2)
    (hm : IsPointAt a c t m) :
    dist b m ≤ ‖polarPt (dist a b) (compCos a b c) s - ((t * dist a c : ℝ) : ℂ)‖ := by
  have hsq : dist b m ^ 2 ≤
      ‖polarPt (dist a b) (compCos a b c) s - ((t * dist a c : ℝ) : ℂ)‖ ^ 2 := by
    rw [norm_polarPt_sub_mul_sq hab hac hs]
    simpa only [dist_comm b a] using hm b
  nlinarith only [hsq,
    norm_nonneg (polarPt (dist a b) (compCos a b c) s - ((t * dist a c : ℝ) : ℂ)),
    dist_nonneg (x := b) (y := m)]

omit [CompleteCAT0Space Y] in
private theorem norm_polarPt_sub_dist_eq {a b c : Y} {s : ℝ}
    (hab : 0 < dist a b) (hac : 0 < dist a c) (hs : s ^ 2 = 1 - compCos a b c ^ 2) :
    ‖polarPt (dist a b) (compCos a b c) s - (dist a c : ℂ)‖ = dist b c :=
  norm_eq_of_sq_eq dist_nonneg <| by
    simpa only [one_mul, sub_self, zero_mul, zero_add, sub_zero] using
      norm_polarPt_sub_mul_sq hab hac hs 1

omit [CompleteCAT0Space Y] in
/-- Placing `ā = 0`, `c̄ = |ac|`, `b̄ = polarPt |ab| (compCos a b c) s₁` and any `d̄ : ℂ` matching
`|ad|` and dominating `|bd|` while not exceeding `|cd|` yields Ptolemy from `Complex`. -/
private theorem ptolemy_of_polarPt {a b c d : Y} {s₁ : ℝ} {dC : ℂ}
    (hac : 0 < dist a c) (hab : 0 < dist a b) (hs₁ : s₁ ^ 2 = 1 - compCos a b c ^ 2)
    (had : ‖dC‖ = dist a d) (hcd : ‖(dist a c : ℂ) - dC‖ ≤ dist c d)
    (hbd : dist b d ≤ ‖polarPt (dist a b) (compCos a b c) s₁ - dC‖) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c := by
  have hpt := ptolemy_complex 0 (polarPt (dist a b) (compCos a b c) s₁) (dist a c : ℂ) dC
  rw [zero_sub, zero_sub, zero_sub, norm_neg, norm_neg, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hac.le, norm_polarPt_eq hab.le hs₁, had,
    norm_polarPt_sub_dist_eq hab hac hs₁] at hpt
  nlinarith [mul_le_mul_of_nonneg_left hbd hac.le]

private theorem mul_sqrt_add_pos {u₁ u₂ : ℝ} (h1 : |u₁| ≤ 1) (h2 : |u₂| ≤ 1)
    (hs1 : 0 < √(1 - u₁ ^ 2)) (hs2 : 0 < √(1 - u₂ ^ 2)) (hsum : 0 < u₁ + u₂) :
    0 < u₁ * √(1 - u₂ ^ 2) + u₂ * √(1 - u₁ ^ 2) := by
  have hopp {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hsx : 0 < √(1 - x ^ 2))
      (hsy : 0 < √(1 - y ^ 2)) (hxy : 0 < x + y) (hy_neg : y < 0) :
      0 < x * √(1 - y ^ 2) + y * √(1 - x ^ 2) := by
    have hdiff : (x * √(1 - y ^ 2)) ^ 2 - (-y * √(1 - x ^ 2)) ^ 2 = (x - y) * (x + y) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by nlinarith [abs_le.mp hy]),
        Real.sq_sqrt (by nlinarith [abs_le.mp hx])]
      ring
    nlinarith [mul_pos (show 0 < x by linarith) hsy, mul_pos (neg_pos.mpr hy_neg) hsx]
  rcases lt_or_ge u₁ 0 with hu1 | hu1
  · rw [add_comm]
    exact hopp h2 h1 hs2 hs1 (by linarith) hu1
  rcases lt_or_ge u₂ 0 with hu2 | hu2
  · exact hopp h1 h2 hs1 hs2 hsum hu2
  rcases eq_or_lt_of_le hu1 with rfl | h1'
  · linarith [mul_pos (show 0 < u₂ by linarith) hs1]
  · linarith [mul_pos h1' hs2, mul_nonneg hu2 hs1.le]

omit [CompleteCAT0Space Y] in
/-- Case 1 of Ptolemy: when the two comparison cosines at `a` satisfy `u₁ + u₂ ≤ 0`, placing
`d̄'` on the opposite ray from `b̄` already yields Ptolemy by `Complex` cross-ratios alone. -/
private theorem ptolemy_of_cos_sum_nonpos {a b c d : Y}
    (hac : 0 < dist a c) (hab : 0 < dist a b) (had : 0 < dist a d)
    (hcos : compCos a b c + compCos a d c ≤ 0) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c := by
  set u₁ := compCos a b c
  set s₁ := √(1 - u₁ ^ 2)
  have hs₁_sq : s₁ ^ 2 = 1 - u₁ ^ 2 := sq_sqrt_one_sub_compCos_sq hab hac
  let dC' : ℂ := polarPt (-dist a d) u₁ s₁
  refine ptolemy_of_polarPt (dC := dC') hac hab hs₁_sq ?_ ?_ ?_
  · have hd_neg : dC' = -polarPt (dist a d) u₁ s₁ := by
      dsimp only [dC', polarPt]
      push_cast
      ring
    rw [hd_neg, norm_neg, norm_polarPt_eq had.le hs₁_sq]
  · have hsq : ‖(dist a c : ℂ) - dC'‖ ^ 2 ≤ dist c d ^ 2 := by
      rw [norm_sub_rev, norm_polarPt_sub_real_sq (-dist a d) u₁ s₁ (dist a c) hs₁_sq]
      nlinarith [dist_comm d c ▸ two_mul_compCos had hac,
        mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2 * dist a d * dist a c by positivity) hcos]
    nlinarith [norm_nonneg ((dist a c : ℂ) - dC'), dist_nonneg (x := c) (y := d)]
  · have hsub : polarPt (dist a b) u₁ s₁ - dC' = polarPt (dist a b + dist a d) u₁ s₁ := by
      dsimp only [dC', polarPt]
      push_cast
      ring
    rw [hsub, norm_polarPt_eq (by positivity) hs₁_sq]
    simpa only [dist_comm b a] using dist_triangle b a d

private theorem isPointAt_of_compSin_eq_zero {a b c : Y} {s : ℝ}
    (hab_pos : 0 < dist a b) (hbc_pos : 0 < dist b c) (hac_pos : 0 < dist a c)
    (hs_sq : s ^ 2 = 1 - compCos a b c ^ 2)
    (hu_gt : -1 < compCos a b c) (hv_gt : -1 < compCos c b a) (hs : s = 0) :
    compCos a b c = 1 ∧ IsPointAt a c (dist a b / dist a c) b := by
  have hu_eq : compCos a b c = 1 :=
    (sq_eq_one_iff.mp (by nlinarith only [hs_sq, hs])).resolve_right (by linarith)
  have hab_bc : dist a b + dist b c = dist a c := by
    have hsq : dist b c ^ 2 = (dist a c - dist a b) ^ 2 := by
      nlinarith only [two_mul_compCos hab_pos hac_pos, hu_eq]
    have hlt : dist a b < dist a c := by_contra fun hge => by
      have hbc_eq : dist b c = dist a b - dist a c := by
        nlinarith only [hsq, hbc_pos, not_lt.mp hge]
      have h2 := two_mul_compCos (dist_comm b c ▸ hbc_pos) (dist_comm a c ▸ hac_pos)
      simp only [dist_comm c b, dist_comm c a, dist_comm b a] at h2
      have h2' : 2 * dist b c * dist a c * (compCos c b a + 1) = 0 := by
        linear_combination h2 + (dist b c + dist a c + dist a b) * hbc_eq
      nlinarith only [h2', mul_pos hbc_pos hac_pos, hv_gt]
    nlinarith only [hsq, hbc_pos, hlt]
  refine ⟨hu_eq, isPointAt_of_dist (div_nonneg dist_nonneg hac_pos.le)
    ((div_le_one hac_pos).2 (by linarith)) (div_mul_cancel₀ _ hac_pos.ne').symm ?_⟩
  rw [one_sub_div hac_pos.ne', show dist a c - dist a b = dist b c by linarith,
    div_mul_cancel₀ _ hac_pos.ne']

/-- Collinear branch of Ptolemy: when one side's comparison sine vanishes, that vertex lies on the
geodesic `[a, c]` and `IsPointAt` bounds `dist b d` directly. -/
private theorem dist_le_polarPt_of_sin_zero {a b c d : Y} {s₁ s₂ : ℝ}
    (hac_pos : 0 < dist a c) (hab_pos : 0 < dist a b) (hbc_pos : 0 < dist b c)
    (had_pos : 0 < dist a d)
    (hs₁_sq : s₁ ^ 2 = 1 - compCos a b c ^ 2) (hs₂_sq : s₂ ^ 2 = 1 - compCos a d c ^ 2)
    (hu_gt : -1 < compCos a b c) (hv_gt : -1 < compCos c b a) (hs1 : s₁ = 0) :
    dist b d ≤ ‖polarPt (dist a b) (compCos a b c) s₁ - polarPt (dist a d) (compCos a d c) s₂‖ := by
  obtain ⟨hu1_eq, hpt_b⟩ :=
    isPointAt_of_compSin_eq_zero hab_pos hbc_pos hac_pos hs₁_sq hu_gt hv_gt hs1
  have hb_eq :
      polarPt (dist a b) (compCos a b c) s₁ = (((dist a b / dist a c) * dist a c : ℝ) : ℂ) := by
    simp [polarPt, hu1_eq, hs1, div_mul_cancel₀ _ hac_pos.ne']
  rw [dist_comm b d, hb_eq, norm_sub_rev]
  exact dist_le_norm_polarPt_sub_real had_pos hac_pos hs₂_sq hpt_b

omit [CompleteCAT0Space Y] in
private theorem compSin_mul_side_eq {a b c : Y}
    (hac : 0 < dist a c) (hab : 0 < dist a b) (hbc : 0 < dist b c) :
    dist a c - dist a b * compCos a b c = dist b c * compCos c b a ∧
      dist a b * √(1 - compCos a b c ^ 2) = dist b c * √(1 - compCos c b a ^ 2) := by
  have h2ab := two_mul_compCos hab hac
  have h2bc := two_mul_compCos (dist_comm b c ▸ hbc) (dist_comm a c ▸ hac)
  simp only [dist_comm c b, dist_comm c a, dist_comm b a] at h2bc
  have hproj : dist a c - dist a b * compCos a b c = dist b c * compCos c b a :=
    mul_left_cancel₀ (by positivity : (2 : ℝ) * dist a c ≠ 0) (by linarith only [h2ab, h2bc])
  refine ⟨hproj, (sq_eq_sq₀ (mul_nonneg hab.le (Real.sqrt_nonneg _))
    (mul_nonneg hbc.le (Real.sqrt_nonneg _))).mp ?_⟩
  linear_combination dist a b ^ 2 * sq_sqrt_one_sub_compCos_sq hab hac -
    dist b c ^ 2 * sq_sqrt_one_sub_compCos_sq (dist_comm b c ▸ hbc) (dist_comm a c ▸ hac) -
    h2ab - (dist a c - dist a b * compCos a b c + dist b c * compCos c b a) * hproj

/-- The segment between `polarPt r₁ u₁ s₁` (upper half-plane) and `polarPt r₂ u₂ (-s₂)`
(lower half-plane) crosses the real axis at `r₁ * r₂ * (u₁ * s₂ + u₂ * s₁) / (r₁ * s₁ + r₂ * s₂)`,
so the distances to that crossing sum to `‖bC - dC‖`. -/
private theorem norm_polarPt_crossing_eq {r₁ r₂ u₁ u₂ s₁ s₂ : ℝ}
    (h1 : 0 < r₁ * s₁) (h2 : 0 < r₂ * s₂) :
    let mC : ℂ := ((r₁ * r₂ * (u₁ * s₂ + u₂ * s₁) / (r₁ * s₁ + r₂ * s₂) : ℝ) : ℂ)
    ‖polarPt r₁ u₁ s₁ - mC‖ + ‖mC - polarPt r₂ u₂ (-s₂)‖ =
      ‖polarPt r₁ u₁ s₁ - polarPt r₂ u₂ (-s₂)‖ := by
  intro mC
  have hden : 0 < r₁ * s₁ + r₂ * s₂ := by positivity
  set bC : ℂ := polarPt r₁ u₁ s₁
  set dC : ℂ := polarPt r₂ u₂ (-s₂)
  set lam := r₁ * s₁ / (r₁ * s₁ + r₂ * s₂)
  have hbm : bC - mC = (lam : ℂ) * (bC - dC) := by
    apply Complex.ext <;> simp only [mC, bC, dC, polarPt, lam, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_mul,
      mul_one] <;> field_simp [hden.ne'] <;> ring
  have hmd : mC - dC = ((1 - lam : ℝ) : ℂ) * (bC - dC) := by
    calc mC - dC = (bC - dC) - (bC - mC) := by ring
      _ = ((1 - lam : ℝ) : ℂ) * (bC - dC) := by
          rw [hbm]
          push_cast
          ring
  rw [hbm, hmd, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ lam),
    Real.norm_of_nonneg (sub_nonneg.mpr ((div_le_one hden).2 (by linarith)))]
  ring

/-- Crossing case of Ptolemy: when both comparison sines are positive and both angle sums are
strictly less than `π`, `[b̄, d̄]` intersects `[ā, c̄]` at `t * |ac|` with `t ∈ (0, 1)`, and
`geod a c t` gives `dist b d ≤ ‖b̄ - d̄‖`. -/
private theorem ptolemy_dist_le_crossing {a b c d : Y}
    (hac_pos : 0 < dist a c) (hab_pos : 0 < dist a b) (had_pos : 0 < dist a d)
    (hbc_pos : 0 < dist b c) (hcd_pos : 0 < dist c d)
    (hu_sum : 0 < compCos a b c + compCos a d c) (hv_sum : 0 < compCos c b a + compCos c d a)
    (hs1_pos : 0 < √(1 - compCos a b c ^ 2)) (hs2_pos : 0 < √(1 - compCos a d c ^ 2)) :
    dist b d ≤
      ‖polarPt (dist a b) (compCos a b c) √(1 - compCos a b c ^ 2) -
        polarPt (dist a d) (compCos a d c) (-√(1 - compCos a d c ^ 2))‖ := by
  set u₁ := compCos a b c
  set u₂ := compCos a d c
  set s₁ := √(1 - u₁ ^ 2)
  set s₂ := √(1 - u₂ ^ 2)
  have hs₁_sq := sq_sqrt_one_sub_compCos_sq hab_pos hac_pos
  have hs₂_sq := sq_sqrt_one_sub_compCos_sq had_pos hac_pos
  obtain ⟨hac_ab, hht1⟩ := compSin_mul_side_eq hac_pos hab_pos hbc_pos
  obtain ⟨hac_ad, hht2⟩ := compSin_mul_side_eq hac_pos had_pos (dist_comm c d ▸ hcd_pos)
  rw [dist_comm d c] at hac_ad hht2
  have hs1'_pos : 0 < √(1 - compCos c b a ^ 2) := by
    nlinarith only [hht1, mul_pos hab_pos hs1_pos, hbc_pos]
  have hs2'_pos : 0 < √(1 - compCos c d a ^ 2) := by
    nlinarith only [hht2, mul_pos had_pos hs2_pos, hcd_pos]
  set t := dist a b * dist a d * (u₁ * s₂ + u₂ * s₁) /
    (dist a c * (dist a b * s₁ + dist a d * s₂))
  have ht_pos : 0 < t := div_pos (mul_pos (by positivity) (mul_sqrt_add_pos
    (abs_compCos_le_one hab_pos hac_pos) (abs_compCos_le_one had_pos hac_pos)
    hs1_pos hs2_pos hu_sum)) (by positivity)
  have ht_lt1 : t < 1 := by
    rw [div_lt_one (by positivity)]
    have hv_pos := mul_sqrt_add_pos
      (abs_compCos_le_one (dist_comm b c ▸ hbc_pos) (dist_comm a c ▸ hac_pos))
      (abs_compCos_le_one hcd_pos (dist_comm a c ▸ hac_pos)) hs1'_pos hs2'_pos hv_sum
    have hdiff : dist a c * (dist a b * s₁ + dist a d * s₂) -
        dist a b * dist a d * (u₁ * s₂ + u₂ * s₁) =
        dist b c * dist c d * (compCos c b a * √(1 - compCos c d a ^ 2) +
          compCos c d a * √(1 - compCos c b a ^ 2)) := by
      linear_combination dist a d * s₂ * hac_ab + dist a b * s₁ * hac_ad +
        dist b c * compCos c b a * hht2 + dist c d * compCos c d a * hht1
    nlinarith only [hdiff, hv_pos, mul_pos hbc_pos hcd_pos]
  have hm := isPointAt_geod a c ht_pos.le ht_lt1.le
  have hbm := dist_le_norm_polarPt_sub_real hab_pos hac_pos hs₁_sq hm
  have hmd : dist (geod a c t) d ≤
      ‖((t * dist a c : ℝ) : ℂ) - polarPt (dist a d) u₂ (-s₂)‖ := by
    rw [dist_comm, norm_sub_rev]
    exact dist_le_norm_polarPt_sub_real had_pos hac_pos ((neg_sq s₂).trans hs₂_sq) hm
  have htac : t * dist a c = dist a b * dist a d * (u₁ * s₂ + u₂ * s₁) /
      (dist a b * s₁ + dist a d * s₂) := by
    dsimp only [t]
    rw [mul_comm (dist a c), ← div_div, div_mul_cancel₀ _ hac_pos.ne']
  exact (dist_triangle b (geod a c t) d).trans <| (add_le_add hbm hmd).trans_eq <| by
    simpa only [htac] using norm_polarPt_crossing_eq (u₁ := u₁) (u₂ := u₂)
      (mul_pos hab_pos hs1_pos) (mul_pos had_pos hs2_pos)

/-- Non-degenerate case of Ptolemy when all five relevant distances are strictly positive. -/
private theorem ptolemy_of_pos {a b c d : Y}
    (hac_pos : 0 < dist a c) (hab_pos : 0 < dist a b) (had_pos : 0 < dist a d)
    (hbc_pos : 0 < dist b c) (hcd_pos : 0 < dist c d) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c := by
  by_cases hu_sum : compCos a b c + compCos a d c ≤ 0
  · exact ptolemy_of_cos_sum_nonpos hac_pos hab_pos had_pos hu_sum
  by_cases hv_sum : compCos c b a + compCos c d a ≤ 0
  · have hsw := ptolemy_of_cos_sum_nonpos (a := c) (b := b) (c := a) (d := d)
      (dist_comm a c ▸ hac_pos) (dist_comm b c ▸ hbc_pos) hcd_pos hv_sum
    simp only [dist_comm c a, dist_comm c b, dist_comm b a] at hsw
    linarith only [hsw]
  push Not at hu_sum hv_sum
  set s₁ := √(1 - compCos a b c ^ 2)
  set s₂ := √(1 - compCos a d c ^ 2)
  have hs₁_sq := sq_sqrt_one_sub_compCos_sq hab_pos hac_pos
  have hns₂_sq : (-s₂) ^ 2 = 1 - compCos a d c ^ 2 :=
    (neg_sq s₂).trans (sq_sqrt_one_sub_compCos_sq had_pos hac_pos)
  refine ptolemy_of_polarPt hac_pos hab_pos hs₁_sq (norm_polarPt_eq had_pos.le hns₂_sq)
    (le_of_eq <| (norm_sub_rev ..).trans <| (norm_polarPt_sub_dist_eq had_pos hac_pos hns₂_sq).trans
      (dist_comm d c)) ?_
  have hca_pos : 0 < dist c a := dist_comm a c ▸ hac_pos
  by_cases hs1 : s₁ = 0
  · exact dist_le_polarPt_of_sin_zero hac_pos hab_pos hbc_pos had_pos hs₁_sq hns₂_sq
      (by linarith only [hu_sum, (abs_le.mp (abs_compCos_le_one had_pos hac_pos)).2])
      (by linarith only [hv_sum, (abs_le.mp (abs_compCos_le_one hcd_pos hca_pos)).2]) hs1
  by_cases hs2 : s₂ = 0
  · rw [dist_comm b d, norm_sub_rev]
    exact dist_le_polarPt_of_sin_zero hac_pos had_pos (dist_comm c d ▸ hcd_pos) hab_pos hns₂_sq
      hs₁_sq (by linarith only [hu_sum, (abs_le.mp (abs_compCos_le_one hab_pos hac_pos)).2])
      (by linarith only [hv_sum,
        (abs_le.mp (abs_compCos_le_one (dist_comm b c ▸ hbc_pos) hca_pos)).2])
      (neg_eq_zero.mpr hs2)
  exact ptolemy_dist_le_crossing hac_pos hab_pos had_pos hbc_pos hcd_pos hu_sum hv_sum
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs1))
    (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs2))

/-- **Four-point Ptolemy inequality in every `CompleteCAT0Space`**
[FoertschLytchakSchroeder2007, §§1–2]:
`dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c` for all `a b c d : Y`.
Formalizes the forward CAT(0)-implies-Ptolemy implication of
[FoertschLytchakSchroeder2007, Theorem 1.3] (arXiv:0705.1042) under the completeness restriction
`CompleteCAT0Space Y`; the converse characterization via Busemann convexity is not formalized
here. -/
theorem ptolemy (a b c d : Y) :
    dist a c * dist b d ≤ dist a b * dist c d + dist a d * dist b c := by
  by_cases h : a = c ∨ a = b ∨ a = d ∨ b = c ∨ c = d
  · rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [dist_comm, mul_comm, mul_nonneg dist_nonneg dist_nonneg]
  push Not at h
  exact ptolemy_of_pos (dist_pos.2 h.1) (dist_pos.2 h.2.1) (dist_pos.2 h.2.2.1)
    (dist_pos.2 h.2.2.2.1) (dist_pos.2 h.2.2.2.2)

/-! ### Part 2: Supporting Secant-Ratio, Tangent-Cone, and Barycenter First-Variation Steps -/

/-- Secant-ratio monotonicity step on `(0, 1]`: for every `p a b : Y`, the ratio
`t ↦ dist (geod p a t) (geod p b t) / t` is monotone nondecreasing on `(0, 1]`. Direct corollary
of `dist_geod_geod_le` and `geod_geod` (`Cslib.CAT0.Geodesic`). -/
theorem secant_mono (p a b : Y) {s t : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    dist (geod p a s) (geod p b s) / s ≤ dist (geod p a t) (geod p b t) / t := by
  have ht0 : 0 < t := hs0.trans_le hst
  have hu0 : 0 ≤ s / t := div_nonneg hs0.le ht0.le
  have hu1 : s / t ≤ 1 := (div_le_one ht0).2 hst
  have h := dist_geod_geod_le p (geod p a t) (geod p b t) hu0 hu1
  rw [geod_geod p a ht0.le ht1 hu0 hu1, geod_geod p b ht0.le ht1 hu0 hu1,
    div_mul_cancel₀ _ ht0.ne'] at h
  rw [div_le_div_iff₀ hs0 ht0]
  have hmul := mul_le_mul_of_nonneg_right h ht0.le
  rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ ht0.ne', mul_comm s] at hmul

/-- Tangent-cone squared distance between geodesic rays from `p` to `a` and `b`, defined
algebraically via the comparison cosine `Cslib.CAT0.cos₀` (matching the law-of-cosines cone
metric in `Cslib.CAT0.TangentCone`). -/
@[expose] noncomputable def tangentDistSq (p a b : Y) : ℝ :=
  dist p a ^ 2 + dist p b ^ 2 - 2 * dist p a * dist p b * cos₀ p a b

theorem tangentDistSq_nonneg (p a b : Y) : 0 ≤ tangentDistSq p a b := by
  have hc := cos₀_le_one p a b
  unfold tangentDistSq
  nlinarith [mul_nonneg (dist_nonneg (x := p) (y := a)) (dist_nonneg (x := p) (y := b)),
    sq_nonneg (dist p a - dist p b)]

theorem tangentDistSq_symm (p a b : Y) : tangentDistSq p a b = tangentDistSq p b a := by
  unfold tangentDistSq
  rw [cos₀_comm]
  ring

theorem sq_sub_le_tangentDistSq (p a b : Y) : (dist p a - dist p b) ^ 2 ≤ tangentDistSq p a b := by
  have hc := cos₀_le_one p a b
  unfold tangentDistSq
  nlinarith [mul_nonneg (dist_nonneg (x := p) (y := a)) (dist_nonneg (x := p) (y := b))]

/-- Relates the scaled secant distance along `geod` at `t ∈ (0, 1]` to `cosRay`. -/
private theorem secant_sq_eq_cosRay {p a b : Y} (ha : a ≠ p) (hb : b ≠ p)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (dist (geod p a t) (geod p b t) / t) ^ 2 =
      dist p a ^ 2 + dist p b ^ 2 -
        2 * dist p a * dist p b * cosRay p a b (t * dist p a) (t * dist p b) := by
  have hda : 0 < dist p a := dist_pos.2 ha.symm
  have hdb : 0 < dist p b := dist_pos.2 hb.symm
  have hra : t * dist p a ≤ dist p a := mul_le_of_le_one_left hda.le ht1
  have hrb : t * dist p b ≤ dist p b := mul_le_of_le_one_left hdb.le ht1
  have hga : geod p a t = ray p a (t * dist p a) := by
    rw [ray_eq_geod ha.symm hra, mul_div_cancel_right₀ _ hda.ne']
  have hgb : geod p b t = ray p b (t * dist p b) := by
    rw [ray_eq_geod hb.symm hrb, mul_div_cancel_right₀ _ hdb.ne']
  rw [hga, hgb, div_pow, dist_ray_ray_sq p a b (mul_pos ht0 hda) hra (mul_pos ht0 hdb) hrb]
  field_simp [ht0.ne']

theorem tangentDistSq_le_secant_sq (p a b : Y) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    tangentDistSq p a b ≤ (dist (geod p a t) (geod p b t) / t) ^ 2 := by
  rcases eq_or_ne a p with rfl | ha
  · rw [tangentDistSq, geod_self, dist_geod_left a b ht0.le ht1, mul_div_cancel_left₀ _ ht0.ne']
    simp
  rcases eq_or_ne b p with rfl | hb
  · rw [tangentDistSq, geod_self, dist_comm (geod b a t) b, dist_geod_left b a ht0.le ht1,
      mul_div_cancel_left₀ _ ht0.ne']
    simp
  have hda : 0 < dist p a := dist_pos.2 ha.symm
  have hdb : 0 < dist p b := dist_pos.2 hb.symm
  rw [tangentDistSq, secant_sq_eq_cosRay ha hb ht0 ht1]
  have hle := cosRay_le_cos₀ p a b (mul_pos ht0 hda) (mul_le_of_le_one_left hda.le ht1)
    (mul_pos ht0 hdb) (mul_le_of_le_one_left hdb.le ht1)
  nlinarith [mul_pos hda hdb]

theorem tangentDistSq_le_dist_sq (p a b : Y) : tangentDistSq p a b ≤ dist a b ^ 2 := by
  have h := tangentDistSq_le_secant_sq p a b zero_lt_one le_rfl
  rwa [geod_one, geod_one, div_one] at h

theorem tangentDistSq_self (p a : Y) : tangentDistSq p a a = 0 :=
  le_antisymm (by simpa only [dist_self, zero_pow two_ne_zero] using tangentDistSq_le_dist_sq p a a)
    (tangentDistSq_nonneg p a a)

theorem tangentDistSq_le_add_sq (p a b : Y) : tangentDistSq p a b ≤ (dist p a + dist p b) ^ 2 :=
  (tangentDistSq_le_dist_sq p a b).trans (pow_le_pow_left₀ dist_nonneg
    (by simpa only [dist_comm a p] using dist_triangle a p b) 2)

/-- `tangentDistSq p a b` equals the infimum of squared geodesic secant ratios over `(0, 1]`. -/
theorem tangentDistSq_eq_sInf (p a b : Y) :
    tangentDistSq p a b =
      sInf { y : ℝ | ∃ t ∈ Ioc (0 : ℝ) 1, y = (dist (geod p a t) (geod p b t) / t) ^ 2 } := by
  set S := { y : ℝ | ∃ t ∈ Ioc (0 : ℝ) 1, y = (dist (geod p a t) (geod p b t) / t) ^ 2 }
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact sq_nonneg _⟩
  refine le_antisymm (le_csInf ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩ fun _ ⟨t, ht, hy⟩ =>
    hy ▸ tangentDistSq_le_secant_sq p a b ht.1 ht.2) ?_
  rcases eq_or_ne a p with rfl | ha
  · simpa [tangentDistSq] using csInf_le hbdd ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [geod_one]⟩
  rcases eq_or_ne b p with rfl | hb
  · simpa [tangentDistSq] using csInf_le hbdd
      ⟨1, ⟨zero_lt_one, le_rfl⟩, by simp [geod_one, dist_comm]⟩
  have ht_mul {c : ℝ} (hc : 0 < c) : Tendsto (fun t : ℝ => t * c) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const c)
      (Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t)
        fun _ ht => mul_pos ht hc)
  have hlim : Tendsto (fun t : ℝ => (dist (geod p a t) (geod p b t) / t) ^ 2) (𝓝[>] 0)
      (𝓝 (tangentDistSq p a b)) :=
    ((tendsto_const_nhds (x := dist p a ^ 2 + dist p b ^ 2)).sub
      ((tendsto_cosRay ha hb (ht_mul (dist_pos.2 ha.symm))
        (ht_mul (dist_pos.2 hb.symm))).const_mul (2 * dist p a * dist p b))).congr' <|
      Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
        fun _ ht => (secant_sq_eq_cosRay ha hb ht.1 ht.2.le).symm
  exact ge_of_tendsto hlim <| Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one)
    fun t ht => csInf_le hbdd ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

/-- Bridge lemma identifying `tangentDistSq p a b` with the squared distance between the
tangent-cone logarithms `Tangent.log p a` and `Tangent.log p b` (`Cslib.CAT0.TangentCone`). -/
theorem tangentDistSq_eq_dist_log_sq {Y : Type*} [MetricSpace Y] [CompleteCAT0Space Y]
    (p a b : Y) :
    tangentDistSq p a b = dist (Tangent.log p a) (Tangent.log p b) ^ 2 := by
  rw [Tangent.log, Tangent.log, Tangent.dist_pt_sq p a b dist_nonneg dist_nonneg, tangentDistSq]
  simp only [Tangent.nr]
  split_ifs <;> simp_all

/-- Intermediate first-variation step at an assumed barycenter (`tangentDistSq` form): if
`hbary : IsBarycenter π x p`, then for every `a : Y`,
`∑ v, π v * (dist p a ^ 2 + dist p (x v) ^ 2 - tangentDistSq p a (x v)) ≤ 0`. -/
theorem barycenter_first_variation {ι : Type*} [Fintype ι] {π : ι → ℝ}
    {x : ι → Y} {p : Y} (hbary : IsBarycenter π x p) (a : Y) :
    ∑ v : ι, π v * (dist p a ^ 2 + dist p (x v) ^ 2 - tangentDistSq p a (x v)) ≤ 0 := by
  have heq : ∑ v : ι, π v * (dist p a ^ 2 + dist p (x v) ^ 2 - tangentDistSq p a (x v)) =
      2 * dist p a * ∑ v : ι, π v * dist p (x v) * cos₀ p a (x v) := by
    sum_ring [tangentDistSq]
  rw [heq]
  rcases eq_or_ne a p with rfl | ha
  · simp
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sum_mul_cos₀_le_of_isBarycenter hbary ha)

/-- Intermediate variance-transfer step at an assumed barycenter: for nonnegative weights `π` and
`hbary : IsBarycenter π x p`, the weighted ambient variance is at most twice the tangent-cone
variance. -/
theorem variance_le_two_mul_tangentDistSq {V : Type*} [Fintype V] {π : V → ℝ}
    (hπ : ∀ v, 0 ≤ π v) {x : V → Y} {p : Y} (hbary : IsBarycenter π x p) :
    ∑ u : V, ∑ v : V, π u * π v * dist (x u) (x v) ^ 2 ≤
      2 * ∑ u : V, ∑ v : V, π u * π v * tangentDistSq p (x u) (x v) := by
  have hfv : ∑ u : V, π u * ∑ v : V, π v *
      (dist p (x u) ^ 2 + dist p (x v) ^ 2 - tangentDistSq p (x u) (x v)) ≤ 0 :=
    Finset.sum_nonpos fun u _ =>
      mul_nonpos_of_nonneg_of_nonpos (hπ u) (barycenter_first_variation hbary (x u))
  have heq : (∑ u : V, π u * ∑ v : V, π v *
      (dist p (x u) ^ 2 + dist p (x v) ^ 2 - tangentDistSq p (x u) (x v))) =
      (∑ u : V, ∑ v : V, π u * π v * (dist p (x u) ^ 2 + dist p (x v) ^ 2)) -
        ∑ u : V, ∑ v : V, π u * π v * tangentDistSq p (x u) (x v) := by sum_ring
  have htri : ∑ u : V, ∑ v : V, π u * π v * dist (x u) (x v) ^ 2 ≤
      2 * ∑ u : V, ∑ v : V, π u * π v * (dist p (x u) ^ 2 + dist p (x v) ^ 2) := by
    have h := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) =>
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (dist_sq_le_two_mul_add_sq p (x u) (x v))
          (mul_nonneg (hπ u) (hπ v))
    have e : ∑ u : V, ∑ v : V, π u * π v * (2 * (dist p (x u) ^ 2 + dist p (x v) ^ 2)) =
        2 * ∑ u : V, ∑ v : V, π u * π v * (dist p (x u) ^ 2 + dist p (x v) ^ 2) := by sum_ring
    linarith
  linarith

end Cslib.CAT0
