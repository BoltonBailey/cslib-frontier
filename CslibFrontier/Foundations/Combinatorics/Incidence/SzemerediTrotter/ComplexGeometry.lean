/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.Drawing
public import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.PlaneSegment
public import Mathlib.Geometry.Euclidean.Triangle
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex-Plane Coordinates, Directional Angles, and Maximal Crossing-Free Drawings

Internal geometric foundation for the planar straight-line Euler bound in
`CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter`: identifies `ℝ²` with `ℂ`
(`zpos`), develops signed cross products (`zcross`), dot products (`zdot`), counter-clockwise
directional angles (`dirAngle`), complex open segments (`openSegC`), the collinear base case of
`e ≤ 3n - 6`, and the existence of a maximal crossing-free supergraph (`IsMaxCrossingFree`).

## Main definitions

* `Cslib.Incidence.PlanarEuler.zpos`: embeds `ℝ × ℝ` vertex positions into `ℂ`.
* `Cslib.Incidence.PlanarEuler.zcross`, `Cslib.Incidence.PlanarEuler.zdot`: 2D cross and dot
  products on `ℂ`.
* `Cslib.Incidence.PlanarEuler.dirAngle`: counter-clockwise angle in `[0, 2π)` from `d₀` to `x`.
* `Cslib.Incidence.PlanarEuler.openSegC`: open line segment in `ℂ`.
* `Cslib.Incidence.PlanarEuler.IsMaxCrossingFree`: maximal crossing-free straight-line drawing.

## Main results

* `Cslib.Incidence.PlanarEuler.telescoping_cycle_angle_sum`,
  `Cslib.Incidence.PlanarEuler.telescoping_arc_angle_sum`: angle telescoping identities around
  cycles and arcs.
* `Cslib.Incidence.PlanarEuler.edgeCount_le_three_mul_sub_six_of_collinear`: planar edge bound
  when all vertices are collinear.
* `Cslib.Incidence.PlanarEuler.exists_max_crossingFree`: every crossing-free straight-line drawing
  extends on the same vertex positions to a maximal crossing-free drawing.

## Implementation notes

* Bilinearity lemmas for `zcross` (`zcross_add_left`, `zcross_add_right`, `zcross_real_mul_left`,
  `zcross_real_mul_right`, `zcross_neg_left`, `zcross_neg_right`) keep downstream proofs free of
  low-level `Complex.re`/`Complex.im` expansion walls.
-/

namespace Cslib.Incidence.PlanarEuler

open scoped RealInnerProductSpace EuclideanGeometry

/-! ### Complex-plane coordinates, cross products, and dot products -/

/-- View a 2D vertex placement `V → ℝ × ℝ` as a map `V → ℂ`. -/
@[expose] public noncomputable def zpos {V : Type*} (pos : V → ℝ × ℝ) (v : V) : ℂ :=
  ⟨(pos v).1, (pos v).2⟩

/-- 2D signed cross product (determinant) of complex numbers. -/
@[expose] public def zcross (a b : ℂ) : ℝ :=
  a.re * b.im - a.im * b.re

/-- 2D real inner (dot) product of complex numbers. -/
@[expose] public def zdot (a b : ℂ) : ℝ :=
  a.re * b.re + a.im * b.im

/-- `zcross a a = 0`. -/
@[simp]
public theorem zcross_self (a : ℂ) : zcross a a = 0 := by
  simp only [zcross]
  ring

/-- `zcross a 0 = 0`. -/
@[simp]
public theorem zcross_zero_right (a : ℂ) : zcross a 0 = 0 := by
  simp only [zcross, Complex.zero_re, Complex.zero_im, mul_zero, sub_self]

/-- `zcross 0 a = 0`. -/
public theorem zcross_zero_left (a : ℂ) : zcross 0 a = 0 := by
  simp only [zcross, Complex.zero_re, Complex.zero_im, zero_mul, sub_self]

/-- `zdot a 0 = 0`. -/
public theorem zdot_zero_right (a : ℂ) : zdot a 0 = 0 := by
  simp only [zdot, Complex.zero_re, Complex.zero_im, mul_zero, add_zero]

/-- Skew-symmetry of `zcross`. -/
public theorem zcross_antisymm (a b : ℂ) : zcross b a = -zcross a b := by
  simp only [zcross]
  ring

/-- Negation in the first argument of `zcross`. -/
@[simp]
public theorem zcross_neg_left (a b : ℂ) : zcross (-a) b = -zcross a b := by
  simp only [zcross, Complex.neg_re, Complex.neg_im]
  ring

/-- Negation in the second argument of `zcross`. -/
public theorem zcross_neg_right (a b : ℂ) : zcross a (-b) = -zcross a b := by
  simp only [zcross, Complex.neg_re, Complex.neg_im]
  ring

/-- Real homogeneity in the first argument of `zcross`. -/
@[simp]
public theorem zcross_real_mul_left (r : ℝ) (a b : ℂ) :
    zcross ((r : ℂ) * a) b = r * zcross a b := by
  simp only [zcross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- Real homogeneity in the second argument of `zcross`. -/
@[simp]
public theorem zcross_real_mul_right (r : ℝ) (a b : ℂ) :
    zcross a ((r : ℂ) * b) = r * zcross a b := by
  simp only [zcross, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ring

/-- Additivity in the first argument of `zcross`. -/
public theorem zcross_add_left (a b c : ℂ) :
    zcross (a + b) c = zcross a c + zcross b c := by
  simp only [zcross, Complex.add_re, Complex.add_im]
  ring

/-- Additivity in the second argument of `zcross`. -/
public theorem zcross_add_right (a b c : ℂ) :
    zcross a (b + c) = zcross a b + zcross a c := by
  simp only [zcross, Complex.add_re, Complex.add_im]
  ring

/-- Linearity of subtraction in the first argument of `zcross`. -/
public theorem zcross_sub_left (a b c : ℂ) :
    zcross (a - b) c = zcross a c - zcross b c := by
  rw [sub_eq_add_neg, zcross_add_left, zcross_neg_left, ← sub_eq_add_neg]

/-- Linearity of subtraction in the second argument of `zcross`. -/
public theorem zcross_sub_right (a b c : ℂ) :
    zcross a (b - c) = zcross a b - zcross a c := by
  rw [sub_eq_add_neg, zcross_add_right, zcross_neg_right, ← sub_eq_add_neg]

/-- Swapping base vertices negates the signed area `zcross (b - a) (c - a)`. -/
public theorem zcross_sub_swap (a b c : ℂ) :
    zcross (a - b) (c - b) = -zcross (b - a) (c - a) := by
  simp only [zcross, Complex.sub_re, Complex.sub_im]
  ring

/-- Affine combination linearity of `zcross` in its second argument. -/
public theorem zcross_combo (u x y : ℂ) (t : ℝ) :
    zcross u (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) =
      (1 - t) * zcross u x + t * zcross u y := by
  rw [zcross_add_right, zcross_real_mul_right, zcross_real_mul_right]

/-- Affine combination linearity of `zcross` in its first argument. -/
public theorem zcross_combo_left (x y u : ℂ) (t : ℝ) :
    zcross (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) u =
      (1 - t) * zcross x u + t * zcross y u := by
  rw [zcross_add_left, zcross_real_mul_left, zcross_real_mul_left]

/-- Shifted affine combination linearity of `zcross` in its second argument. -/
public theorem zcross_sub_combo (a u x y : ℂ) (t : ℝ) :
    zcross u ((((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) - a) =
      (1 - t) * zcross u (x - a) + t * zcross u (y - a) := by
  have h1 : (((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y) - a =
      ((1 - t : ℝ) : ℂ) * (x - a) + (t : ℂ) * (y - a) := by
    push_cast
    ring
  rw [h1, zcross_combo]

private theorem zcross_eq_cross2 {V : Type*} (pos : V → ℝ × ℝ) (u v w : V) :
    zcross (zpos pos v - zpos pos u) (zpos pos w - zpos pos u) =
      cross2 (sub2 (pos v) (pos u)) (sub2 (pos w) (pos u)) := by
  simp only [zcross, zpos, cross2, sub2, Complex.sub_re, Complex.sub_im]

/-- `zpos pos` inherits injectivity from `pos`. -/
public theorem zpos_inj {V : Type*} {pos : V → ℝ × ℝ} (hinj : Function.Injective pos) :
    Function.Injective (zpos pos) := fun _ _ h =>
  hinj (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

/-- Imaginary part of `b / a` in terms of `zcross`. -/
public theorem zcross_div {a b : ℂ} (ha : a ≠ 0) : (b / a).im = zcross a b / ‖a‖ ^ 2 := by
  have _ := ha
  rw [Complex.div_im, Complex.normSq_eq_norm_sq, zcross, ← sub_div]
  ring

private theorem zdot_div {a b : ℂ} : (b / a).re = zdot a b / ‖a‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, zdot, ← add_div]
  ring

private theorem zinner_eq_zdot (a b : ℂ) : ⟪a, b⟫ = zdot a b := by
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, zdot]
  ring

/-- A vector with `zcross d u = 0` is a real scalar multiple of `d` with coefficient
`zdot d u / ‖d‖ ^ 2`. -/
public theorem complex_eq_proj_of_zcross_zero {d u : ℂ} (hd : d ≠ 0) (hz : zcross d u = 0) :
    u = ((zdot d u / ‖d‖ ^ 2 : ℝ) : ℂ) * d := by
  have hdiv : u / d = ((zdot d u / ‖d‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [zdot_div, Complex.ofReal_re]
    · rw [zcross_div hd, hz, zero_div, Complex.ofReal_im]
  rw [← hdiv, div_mul_cancel₀ _ hd]

/-! ### Directional angles and angle telescoping -/

/-- Unoriented Euclidean angle agrees with `Complex.arg (b / a)` when `0 ≤ zcross a b`. -/
public theorem angle_eq_arg_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 ≤ zcross a b) :
    InnerProductGeometry.angle a b = Complex.arg (b / a) := by
  have him : 0 ≤ (b / a).im := (zcross_div ha).symm ▸ div_nonneg hc (sq_nonneg _)
  rw [Complex.arg_of_im_nonneg_of_ne_zero him (div_ne_zero hb ha), InnerProductGeometry.angle,
    zinner_eq_zdot, zdot_div, norm_div]
  congr 1
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  field_simp

/-- Counter-clockwise angle from reference ray `d₀` to `x`, normalized into `[0, 2π)`. -/
@[expose] public noncomputable def dirAngle (d₀ x : ℂ) : ℝ :=
  let θ := Complex.arg (x / d₀)
  if 0 ≤ θ then θ else θ + 2 * Real.pi

/-- `dirAngle d₀ x` always lies in `[0, 2π)`. -/
public theorem dirAngle_mem_Ico (d₀ x : ℂ) : dirAngle d₀ x ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp only [dirAngle]
  split_ifs with h
  · exact ⟨h, (Complex.arg_le_pi _).trans_lt (by linarith [Real.pi_pos])⟩
  · have hlt := Complex.neg_pi_lt_arg (x / d₀)
    exact ⟨by linarith, by linarith [not_le.mp h]⟩

private theorem dirAngle_coe_angle (d₀ x : ℂ) :
    ((dirAngle d₀ x : ℝ) : Real.Angle) = (Complex.arg (x / d₀) : Real.Angle) := by
  dsimp only [dirAngle]
  split_ifs <;> simp [Real.Angle.coe_add]

private theorem dirAngle_sub_coe_angle {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((dirAngle d₀ b - dirAngle d₀ a : ℝ) : Real.Angle) = (Complex.arg (b / a) : Real.Angle) := by
  rw [Real.Angle.coe_sub, dirAngle_coe_angle, dirAngle_coe_angle,
    ← Complex.arg_div_coe_angle (div_ne_zero hb hd) (div_ne_zero ha hd),
    div_div_div_cancel_right₀ hd]

private theorem real_eq_zero_of_coe_angle_eq_zero {x : ℝ}
    (hcoe : (x : Real.Angle) = 0) (hlo : -(2 * Real.pi) < x) (hhi : x < 2 * Real.pi) :
    x = 0 := by
  rcases Real.Angle.coe_eq_zero_iff.mp hcoe with ⟨k, hk⟩
  have hmul : (k : ℝ) * (2 * Real.pi) = x := by rwa [zsmul_eq_mul] at hk
  have hk0 : k = 0 := by
    by_contra hne0
    rcases Int.lt_or_lt_of_ne hne0 with hkneg | hkpos
    · cast_nlinarith only [hkneg, hmul, hlo, Real.pi_pos]
    · cast_nlinarith only [hkpos, hmul, hhi, Real.pi_pos]
  rw [hk0, Int.cast_zero, zero_mul] at hmul
  exact hmul.symm

/-- `dirAngle d₀ d₀ = 0` for nonzero `d₀`. -/
public theorem dirAngle_self {d₀ : ℂ} (hd : d₀ ≠ 0) : dirAngle d₀ d₀ = 0 := by
  simp [dirAngle, div_self hd]

/-- Positive real scaling leaves `dirAngle` invariant. -/
public theorem dirAngle_real_mul {d₀ x : ℂ} {r : ℝ} (hr : 0 < r) :
    dirAngle d₀ ((r : ℂ) * x) = dirAngle d₀ x := by
  rw [dirAngle, dirAngle, mul_div_assoc, Complex.arg_ofReal_mul hr _]

/-- When `0 ≤ zcross d₀ a`, `dirAngle d₀ a` equals the unoriented angle between `d₀` and `a`. -/
public theorem dirAngle_eq_angle_of_nonneg {d₀ a : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hc : 0 ≤ zcross d₀ a) :
    dirAngle d₀ a = InnerProductGeometry.angle d₀ a := by
  have him : 0 ≤ (a / d₀).im := (zcross_div hd).symm ▸ div_nonneg hc (sq_nonneg _)
  rw [angle_eq_arg_div hd ha hc, dirAngle, ite_eq_left (Complex.arg_nonneg_iff.mpr him)]

/-- Expresses `angle a b` as the counter-clockwise difference of `dirAngle d₀` when
`0 < zcross a b`. -/
public theorem angle_eq_dirAngle_sub {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : 0 < zcross a b) :
    InnerProductGeometry.angle a b =
      if dirAngle d₀ a < dirAngle d₀ b then dirAngle d₀ b - dirAngle d₀ a
      else dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a := by
  have him_pos : 0 < (b / a).im :=
    (zcross_div ha).symm ▸ div_pos hc (sq_pos_iff.mpr (norm_ne_zero_iff.mpr ha))
  have harg_pos : 0 < Complex.arg (b / a) := lt_of_le_of_ne
    (Complex.arg_nonneg_iff.mpr him_pos.le) fun h0 => by
      linarith [(Complex.arg_eq_zero_iff.mp h0.symm).2]
  have harg_lt : Complex.arg (b / a) < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr him_pos.ne')
  have hcoe := dirAngle_sub_coe_angle hd ha hb
  have hma := dirAngle_mem_Ico d₀ a
  have hmb := dirAngle_mem_Ico d₀ b
  rw [angle_eq_arg_div ha hb hc.le]
  have hmatch (δ : ℝ) (hδ : (δ : Real.Angle) = (Complex.arg (b / a) : Real.Angle))
      (hlo : -(2 * Real.pi) < δ - Complex.arg (b / a))
      (hhi : δ - Complex.arg (b / a) < 2 * Real.pi) : Complex.arg (b / a) = δ := by
    have h0 : ((δ - Complex.arg (b / a) : ℝ) : Real.Angle) = 0 := by
      rw [Real.Angle.coe_sub, hδ, sub_self]
    linarith [real_eq_zero_of_coe_angle_eq_zero h0 hlo hhi]
  split_ifs with hlt
  · exact hmatch _ hcoe (by linarith [hma.2, hmb.1]) (by linarith [hma.1, hmb.2])
  · have hne : dirAngle d₀ a ≠ dirAngle d₀ b := fun heq => by
      have h0 : (Complex.arg (b / a) : Real.Angle) = 0 := by
        rw [← hcoe, heq, sub_self, Real.Angle.coe_zero]
      linarith [real_eq_zero_of_coe_angle_eq_zero h0
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have hgt : dirAngle d₀ b < dirAngle d₀ a := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hcoe2 : ((dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a : ℝ) : Real.Angle) =
        (Complex.arg (b / a) : Real.Angle) := by
      rw [show dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a =
        (dirAngle d₀ b - dirAngle d₀ a) + 2 * Real.pi by ring,
        Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, hcoe]
    exact hmatch _ hcoe2 (by linarith [hma.2, hmb.1]) (by linarith [hma.1, hmb.2])

private theorem sum_angle_consecutive_eq {m : ℕ} {d₀ : ℂ} (hd₀ : d₀ ≠ 0) (xs : Fin (m + 1) → ℂ)
    (hne : ∀ i, xs i ≠ 0)
    (hmono : ∀ i j : Fin (m + 1), i < j → dirAngle d₀ (xs i) < dirAngle d₀ (xs j))
    (hc : ∀ j : Fin m, 0 < zcross (xs j.castSucc) (xs j.succ)) :
    ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) =
      dirAngle d₀ (xs (Fin.last m)) - dirAngle d₀ (xs 0) := by
  let g : ℕ → ℝ := fun k =>
    if hk : k ≤ m then dirAngle d₀ (xs ⟨k, Nat.lt_succ_of_le hk⟩) else 0
  have hterm (j : Fin m) :
      InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) = g (j.val + 1) - g j.val := by
    rw [angle_eq_dirAngle_sub hd₀ (hne j.castSucc) (hne j.succ) (hc j),
      ite_eq_left (hmono j.castSucc j.succ Fin.castSucc_lt_succ)]
    dsimp only [g]
    rw [dite_eq_left j.isLt.le, dite_eq_left (Nat.succ_le_of_lt j.isLt)]
    rfl
  calc
    ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ)
        = ∑ j : Fin m, (g (j.val + 1) - g j.val) := Finset.sum_congr rfl fun j _ => hterm j
    _ = ∑ k ∈ Finset.range m, (g (k + 1) - g k) :=
        Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) m
    _ = g m - g 0 := Finset.sum_range_sub g m
    _ = dirAngle d₀ (xs (Fin.last m)) - dirAngle d₀ (xs 0) := by
        dsimp only [g]
        rw [dite_eq_left (le_refl m), dite_eq_left (Nat.zero_le m)]
        rfl

/-- Cyclic sum of consecutive angles around strictly increasing rays equals `2π`. -/
public theorem telescoping_cycle_angle_sum {d : ℕ} (hd3 : 3 ≤ d) (d₀ : ℂ) (hd₀ : d₀ ≠ 0)
    (xs : Fin d → ℂ) (hne : ∀ i, xs i ≠ 0)
    (hmono : ∀ i j : Fin d, i < j → dirAngle d₀ (xs i) < dirAngle d₀ (xs j))
    (hc : ∀ i : Fin d, 0 < zcross (xs i) (xs ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) :
    ∑ i : Fin d,
        InnerProductGeometry.angle (xs i) (xs ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) =
      2 * Real.pi := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  rw [Fin.sum_univ_castSucc]
  have hstep_idx (j : Fin m) :
      (⟨(j.castSucc.val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = j.succ :=
    Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt))
  have hlast_idx :
      (⟨((Fin.last m).val + 1) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩ : Fin (m + 1)) = 0 :=
    Fin.ext (Nat.mod_self (m + 1))
  have harc := sum_angle_consecutive_eq hd₀ xs hne hmono fun j => hstep_idx j ▸ hc j.castSucc
  have hsum_eq :
      ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc)
          (xs ⟨(j.castSucc.val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) =
        dirAngle d₀ (xs (Fin.last m)) - dirAngle d₀ (xs 0) :=
    (Finset.sum_congr rfl fun j _ => by rw [hstep_idx j]).trans harc
  have hwrap : InnerProductGeometry.angle (xs (Fin.last m))
      (xs ⟨((Fin.last m).val + 1) % (m + 1), Nat.mod_lt _ (by omega)⟩) =
      dirAngle d₀ (xs 0) + 2 * Real.pi - dirAngle d₀ (xs (Fin.last m)) := by
    rw [hlast_idx, angle_eq_dirAngle_sub hd₀ (hne (Fin.last m)) (hne 0)
      (hlast_idx ▸ hc (Fin.last m)), ite_eq_right]
    exact (hmono 0 (Fin.last m) (Fin.mk_lt_mk.mpr (by omega : 0 < m))).not_gt
  rw [hsum_eq, hwrap]
  ring

/-- Sum of consecutive angles along an arc of strictly increasing rays in a half-plane equals the
total angle from the first ray to the last. -/
public theorem telescoping_arc_angle_sum {m : ℕ} (xs : Fin (m + 1) → ℂ)
    (hne : ∀ i, xs i ≠ 0)
    (hmono : ∀ i j : Fin (m + 1), i < j → dirAngle (xs 0) (xs i) < dirAngle (xs 0) (xs j))
    (hc : ∀ j : Fin m, 0 < zcross (xs j.castSucc) (xs j.succ))
    (hend : 0 ≤ zcross (xs 0) (xs (Fin.last m))) :
    ∑ j : Fin m, InnerProductGeometry.angle (xs j.castSucc) (xs j.succ) =
      InnerProductGeometry.angle (xs 0) (xs (Fin.last m)) := by
  rw [sum_angle_consecutive_eq (hne 0) xs hne hmono hc, dirAngle_self (hne 0), sub_zero,
    dirAngle_eq_angle_of_nonneg (hne 0) (hne (Fin.last m)) hend]

private theorem zcross_eq_mul_sin_of_coe {a b : ℂ} {δ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcoe : (δ : Real.Angle) = (Complex.arg (b / a) : Real.Angle))
    (hδ0 : 0 ≤ δ) (hδp : δ ≤ Real.pi) :
    zcross a b = ‖a‖ ^ 2 * (‖b / a‖ * Real.sin δ) := by
  have hmod : ((Complex.arg (b / a) - δ : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, hcoe, sub_self]
  have harg_eq : Complex.arg (b / a) = δ := by
    have hgt := Complex.neg_pi_lt_arg (b / a)
    have hle := Complex.arg_le_pi (b / a)
    linarith [real_eq_zero_of_coe_angle_eq_zero hmod
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  have him : (b / a).im = ‖b / a‖ * Real.sin δ := by
    rw [← harg_eq, Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr (div_ne_zero hb ha))]
  have ha2 : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [← him, zcross_div ha, mul_div_cancel₀ _ ha2]

/-- If `0 ≤ dirAngle d₀ a ≤ dirAngle d₀ b ≤ π`, then `0 ≤ zcross a b`. -/
public theorem zcross_nonneg_of_dirAngle_le {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : dirAngle d₀ a ≤ dirAngle d₀ b) (hbp : dirAngle d₀ b ≤ Real.pi) :
    0 ≤ zcross a b := by
  have hδ0 : 0 ≤ dirAngle d₀ b - dirAngle d₀ a := sub_nonneg.mpr hba
  have hδp : dirAngle d₀ b - dirAngle d₀ a ≤ Real.pi := by linarith [(dirAngle_mem_Ico d₀ a).1]
  rw [zcross_eq_mul_sin_of_coe ha hb (dirAngle_sub_coe_angle hd ha hb) hδ0 hδp]
  exact mul_nonneg (sq_nonneg _)
    (mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi hδ0 hδp))

/-- If `dirAngle d₀ a < dirAngle d₀ b` and their difference is `< π`, then `0 < zcross a b`. -/
public theorem zcross_pos_of_dirAngle_lt {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : dirAngle d₀ a < dirAngle d₀ b) (hdiff : dirAngle d₀ b - dirAngle d₀ a < Real.pi) :
    0 < zcross a b := by
  have hδ0 : 0 < dirAngle d₀ b - dirAngle d₀ a := sub_pos.mpr hba
  rw [zcross_eq_mul_sin_of_coe ha hb (dirAngle_sub_coe_angle hd ha hb) hδ0.le hdiff.le]
  exact mul_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr ha))
    (mul_pos (norm_pos_iff.mpr (div_ne_zero hb ha)) (Real.sin_pos_of_pos_of_lt_pi hδ0 hdiff))

/-- When `dirAngle d₀ a < π` and `0 ≤ zcross a b`, we have `dirAngle d₀ a ≤ dirAngle d₀ b`. -/
public theorem dirAngle_le_of_zcross_nonneg {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (ha_lt : dirAngle d₀ a < Real.pi)
    (hc : 0 ≤ zcross a b) : dirAngle d₀ a ≤ dirAngle d₀ b := by
  by_contra hlt
  have hpos := zcross_pos_of_dirAngle_lt hd hb ha (not_le.mp hlt)
    (by linarith [(dirAngle_mem_Ico d₀ b).1, ha_lt])
  linarith [zcross_antisymm a b]

/-- When `dirAngle d₀ a ≤ π` and `0 < zcross a b`, we have `dirAngle d₀ a < dirAngle d₀ b`. -/
public theorem dirAngle_lt_of_zcross_pos {d₀ a b : ℂ} (hd : d₀ ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (ha_le : dirAngle d₀ a ≤ Real.pi)
    (hc : 0 < zcross a b) : dirAngle d₀ a < dirAngle d₀ b := by
  by_contra hlt
  have hpos := zcross_nonneg_of_dirAngle_le hd hb ha (not_lt.mp hlt) ha_le
  linarith [zcross_antisymm a b]

/-- Two nonzero complex vectors with the same `dirAngle` are positive real multiples of one
another. -/
public theorem exists_pos_scale_of_dirAngle_eq {d₀ d u : ℂ} (hd₀ : d₀ ≠ 0) (hd : d ≠ 0)
    (hu : u ≠ 0) (heq : dirAngle d₀ u = dirAngle d₀ d) :
    ∃ r : ℝ, 0 < r ∧ u = (r : ℂ) * d := by
  have hcoe : (Complex.arg (u / d) : Real.Angle) = 0 := by
    rw [← dirAngle_sub_coe_angle hd₀ hd hu, heq, sub_self, Real.Angle.coe_zero]
  have harg : Complex.arg (u / d) = 0 := real_eq_zero_of_coe_angle_eq_zero hcoe
    (by linarith [Complex.neg_pi_lt_arg (u / d), Real.pi_pos])
    (by linarith [Complex.arg_le_pi (u / d), Real.pi_pos])
  refine ⟨‖u / d‖, norm_pos_iff.mpr (div_ne_zero hu hd), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (u / d)
  rw [harg, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h
  rw [h, div_mul_cancel₀ _ hd]

/-- Equal `dirAngle` implies `zcross u w = 0`. -/
public theorem zcross_eq_zero_of_dirAngle_eq {d₀ u w : ℂ} (hd0 : d₀ ≠ 0) (hu : u ≠ 0)
    (hw : w ≠ 0) (heq : dirAngle d₀ u = dirAngle d₀ w) :
    zcross u w = 0 := by
  obtain ⟨r, _, rfl⟩ := exists_pos_scale_of_dirAngle_eq hd0 hw hu heq
  simp

/-- Wrap-around version of `zcross_pos_of_dirAngle_lt` when `b` wraps past `2π` after `a`. -/
public theorem zcross_pos_of_dirAngle_wrap {d₀ a b : ℂ} (hd₀ : d₀ ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hba : dirAngle d₀ b < dirAngle d₀ a)
    (hwrap : dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a < Real.pi) :
    0 < zcross a b := by
  have _ := hba
  have hδ0 : 0 < dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a := by
    linarith [(dirAngle_mem_Ico d₀ a).2, (dirAngle_mem_Ico d₀ b).1]
  have hcoe : ((dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a : ℝ) : Real.Angle) =
      (Complex.arg (b / a) : Real.Angle) := by
    rw [show dirAngle d₀ b + 2 * Real.pi - dirAngle d₀ a =
      (dirAngle d₀ b - dirAngle d₀ a) + 2 * Real.pi by ring,
      Real.Angle.coe_add, Real.Angle.coe_two_pi, add_zero, dirAngle_sub_coe_angle hd₀ ha hb]
  rw [zcross_eq_mul_sin_of_coe ha hb hcoe hδ0.le hwrap.le]
  exact mul_pos (sq_pos_iff.mpr (norm_ne_zero_iff.mpr ha))
    (mul_pos (norm_pos_iff.mpr (div_ne_zero hb ha)) (Real.sin_pos_of_pos_of_lt_pi hδ0 hwrap))

/-- Angle additivity for three counter-clockwise rays `a, b, c` inside a single half-plane. -/
public theorem angle_add_angle_eq_of_nonneg_zcross {a b c : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : 0 ≤ zcross a b) (hbc : 0 ≤ zcross b c) (hac : 0 ≤ zcross a c)
    (hle : InnerProductGeometry.angle a b ≤ InnerProductGeometry.angle a c) :
    InnerProductGeometry.angle a b + InnerProductGeometry.angle b c =
      InnerProductGeometry.angle a c := by
  have hdiv_mul : (b / a) * (c / b) = c / a := by field_simp [hb]
  have hcoe :
      ((InnerProductGeometry.angle a b + InnerProductGeometry.angle b c -
        InnerProductGeometry.angle a c : ℝ) : Real.Angle) = 0 := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_add, angle_eq_arg_div ha hb hab,
      angle_eq_arg_div hb hc hbc, angle_eq_arg_div ha hc hac,
      ← Complex.arg_mul_coe_angle (div_ne_zero hb ha) (div_ne_zero hc hb),
      hdiv_mul, sub_self]
  have h01 := InnerProductGeometry.angle_nonneg a b
  have h02 := InnerProductGeometry.angle_nonneg b c
  have h12 := InnerProductGeometry.angle_le_pi b c
  have h13 := InnerProductGeometry.angle_le_pi a c
  linarith [real_eq_zero_of_coe_angle_eq_zero hcoe
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-! ### Complex open segments -/

/-- Open straight-line segment between two points `a, b : ℂ`. -/
@[expose] public def openSegC (a b : ℂ) : Set ℂ :=
  { q | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b }

/-- Parametric membership characterization of `openSegC`. -/
public theorem mem_openSegC_iff {a b q : ℂ} :
    q ∈ openSegC a b ↔
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b :=
  Iff.rfl

/-- Offset from the left endpoint `a` along an affine combination `((1 - t) : ℂ) * a + t * b`. -/
public theorem openSegC_sub_left {a b q : ℂ} {t : ℝ}
    (hq : q = ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b) :
    q - a = (t : ℂ) * (b - a) := by
  rw [hq]
  push_cast
  ring

/-- Symmetry of `openSegC`. -/
public theorem openSegC_symm (a b : ℂ) : openSegC a b = openSegC b a := by
  ext q
  simp only [mem_openSegC_iff]
  constructor <;>
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, sub_pos.mpr ht1, sub_lt_self 1 ht0, ?_⟩
    push_cast
    ring

/-- Equivalence between `openSegC` in `ℂ` and Mathlib's `openSegment ℝ` in `ℝ × ℝ`. -/
public theorem mem_openSegC_iff_openSegment (a b q : ℂ) :
    q ∈ openSegC a b ↔ (q.re, q.im) ∈ openSegment ℝ (a.re, a.im) (b.re, b.im) := by
  simp only [mem_openSegC_iff, mem_openSegment_prod_iff]
  constructor <;> rintro ⟨t, ht0, ht1, hq⟩ <;> refine ⟨t, ht0, ht1, ?_⟩
  · ext
    · simp only [hq, Complex.add_re, Complex.re_ofReal_mul]
    · simp only [hq, Complex.add_im, Complex.im_ofReal_mul]
  · apply Complex.ext
    · simpa only [Complex.add_re, Complex.re_ofReal_mul] using congrArg Prod.fst hq
    · simpa only [Complex.add_im, Complex.im_ofReal_mul] using congrArg Prod.snd hq

/-- Vertex-position bridge between `openSegC` and `openSegment ℝ`. -/
public theorem zpos_mem_openSegC_iff {V : Type*} (pos : V → ℝ × ℝ) (a b q : V) :
    zpos pos q ∈ openSegC (zpos pos a) (zpos pos b) ↔ pos q ∈ openSegment ℝ (pos a) (pos b) :=
  mem_openSegC_iff_openSegment (zpos pos a) (zpos pos b) (zpos pos q)

/-- The left endpoint of a nondegenerate segment does not lie in its interior. -/
public theorem left_notMem_openSegC {a b : ℂ} (hab : a ≠ b) : a ∉ openSegC a b := fun h =>
  hab <| by
    have h' := left_mem_openSegment_iff.mp ((mem_openSegC_iff_openSegment a b a).mp h)
    exact Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')

/-- Sub-segment from `a` to an interior point `x ∈ openSegC a b` stays inside `openSegC a b`. -/
public theorem openSegC_left_sub {a b x : ℂ} (hx : x ∈ openSegC a b) :
    openSegC a x ⊆ openSegC a b := by
  rcases hx with ⟨tx, htx0, htx1, rfl⟩
  rintro q ⟨s, hs0, hs1, rfl⟩
  refine ⟨s * tx, mul_pos hs0 htx0, (mul_lt_mul_of_pos_right hs1 htx0).trans (by linarith), ?_⟩
  push_cast
  ring

/-- Any point on `openSegC a b` is collinear with `a` and `b`. -/
public theorem zcross_of_mem_openSegC {a b q : ℂ} (hq : q ∈ openSegC a b) :
    zcross (b - a) (q - a) = 0 := by
  rcases hq with ⟨t, _, _, hq⟩
  simp [openSegC_sub_left hq]

/-- No vertex lies on the complex open segment of an edge of `D`. -/
public theorem zpos_notMem_openSegC_of_adj {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {c d : V} (hcd : H.Adj c d) (z : V) :
    zpos D.pos z ∉ openSegC (zpos D.pos c) (zpos D.pos d) :=
  fun h => D.no_vertex_on_edge c d z hcd ((zpos_mem_openSegC_iff D.pos c d z).mp h)

/-- No point on the open segment of an edge equals any vertex position. -/
public theorem not_eq_zpos_of_mem_openSegC {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {c d : V} (hcd : H.Adj c d) {r : ℂ}
    (hr : r ∈ openSegC (zpos D.pos c) (zpos D.pos d)) (z : V) : r ≠ zpos D.pos z :=
  fun hz => zpos_notMem_openSegC_of_adj D hcd z (hz ▸ hr)

/-- Midpoint of two points `a, b : ℂ`. -/
public noncomputable abbrev midC (a b : ℂ) : ℂ :=
  ((1 / 2 : ℝ) : ℂ) * a + ((1 / 2 : ℝ) : ℂ) * b

/-- The midpoint of `(a, b)` lies in `openSegC a b`. -/
public theorem midC_mem_openSegC (a b : ℂ) : midC a b ∈ openSegC a b := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
  dsimp only [midC]
  push_cast
  ring

/-- The midpoint of an edge in `D` does not coincide with any vertex. -/
public theorem midC_ne_zpos {V : Type*} {H : SimpleGraph V} (D : StraightLineDrawing V H)
    {u v : V} (huv : H.Adj u v) (z : V) :
    ((1 / 2 : ℝ) : ℂ) * zpos D.pos u + ((1 / 2 : ℝ) : ℂ) * zpos D.pos v ≠ zpos D.pos z :=
  not_eq_zpos_of_mem_openSegC D huv (midC_mem_openSegC (zpos D.pos u) (zpos D.pos v)) z

/-- Signed area scaling from `(u, v)` to `(u, midpoint(u, v))`. -/
public theorem zcross_mid_left (u v x : ℂ) :
    zcross ((((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u) (x - u) =
      (1 / 2 : ℝ) * zcross (v - u) (x - u) := by
  have h : (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u = ((1 / 2 : ℝ) : ℂ) * (v - u) := by
    push_cast
    ring
  rw [h, zcross_real_mul_left]

/-- Signed area scaling from `(u, v)` to `(midpoint(u, v), v)`. -/
public theorem zcross_mid_right (u v x : ℂ) :
    zcross (v - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v))
      (x - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v)) =
      (1 / 2 : ℝ) * zcross (v - u) (x - u) := by
  have h1 : v - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) =
      ((1 / 2 : ℝ) : ℂ) * (v - u) := by
    push_cast
    ring
  have h2 : x - (((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) =
      (x - u) - ((1 / 2 : ℝ) : ℂ) * (v - u) := by
    push_cast
    ring
  rw [h1, h2, zcross_real_mul_left, zcross_sub_right, zcross_real_mul_right, zcross_self, mul_zero,
    sub_zero]

/-- The midpoint of `(u, v)` is collinear with `u` and `v`. -/
public theorem zcross_mid_zero (u v : ℂ) :
    zcross (v - u) ((((1 / 2 : ℝ) : ℂ) * u + ((1 / 2 : ℝ) : ℂ) * v) - u) = 0 :=
  zcross_of_mem_openSegC (midC_mem_openSegC u v)

/-- Non-disjoint real open segments witness a common point in `openSegC`. -/
public theorem exists_mem_openSegC_of_not_disjoint {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {a b c d : V}
    (hnd : ¬ Disjoint (openSegment ℝ (D.pos a) (D.pos b)) (openSegment ℝ (D.pos c) (D.pos d))) :
    ∃ q : ℂ, q ∈ openSegC (zpos D.pos a) (zpos D.pos b) ∧
      q ∈ openSegC (zpos D.pos c) (zpos D.pos d) := by
  rcases Set.not_disjoint_iff.mp hnd with ⟨q_raw, hq1, hq2⟩
  exact ⟨⟨q_raw.1, q_raw.2⟩, (mem_openSegC_iff_openSegment _ _ _).mpr hq1,
    (mem_openSegC_iff_openSegment _ _ _).mpr hq2⟩

/-- Orient an undirected edge `x ~ y` so the endpoint satisfying `P` comes first. -/
public theorem exists_oriented_edge_of_or {V : Type*} {H : SimpleGraph V} {p : V → ℂ}
    {P : V → Prop} {x y : V} {r : ℂ} (hor : P x ∨ P y) (hxy : H.Adj x y)
    (hr : r ∈ openSegC (p x) (p y)) :
    ∃ c d : V, P c ∧ H.Adj c d ∧ r ∈ openSegC (p c) (p d) :=
  hor.elim (fun hx => ⟨x, y, hx, hxy, hr⟩)
    (fun hy => ⟨y, x, hy, hxy.symm, openSegC_symm (p x) (p y) ▸ hr⟩)

/-- Complex-coordinate version of `mem_openSegment_or_of_collinear_inter`. -/
public theorem mem_openSegC_or_of_collinear_inter {a b c d : ℂ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hc : zcross (b - a) (c - a) = 0)
    (hd : zcross (b - a) (d - a) = 0)
    (hq : (openSegC a b ∩ openSegC c d).Nonempty) :
    c ∈ openSegC a b ∨ d ∈ openSegC a b ∨ a ∈ openSegC c d ∨ b ∈ openSegC c d := by
  have toC {x y : ℂ} (h : (x.re, x.im) = (y.re, y.im)) : x = y :=
    Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  have h3 : ¬ (((a.re, a.im) = (c.re, c.im) ∧ (b.re, b.im) = (d.re, d.im)) ∨
      ((a.re, a.im) = (d.re, d.im) ∧ (b.re, b.im) = (c.re, c.im))) := fun h => hne <|
    h.imp (fun ⟨h1, h2⟩ => ⟨toC h1, toC h2⟩) (fun ⟨h1, h2⟩ => ⟨toC h1, toC h2⟩)
  rcases hq with ⟨q, hqa, hqc⟩
  rcases mem_openSegment_or_of_collinear_inter (fun h => hab (toC h)) (fun h => hcd (toC h)) h3
      (by simpa [cross2, sub2, zcross] using hc) (by simpa [cross2, sub2, zcross] using hd)
      ⟨(q.re, q.im), (mem_openSegC_iff_openSegment a b q).mp hqa,
        (mem_openSegC_iff_openSegment c d q).mp hqc⟩ with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl ((mem_openSegC_iff_openSegment c d a).mpr h)))
  · exact Or.inr (Or.inr (Or.inr ((mem_openSegC_iff_openSegment c d b).mpr h)))
  · exact Or.inl ((mem_openSegC_iff_openSegment a b c).mpr h)
  · exact Or.inr (Or.inl ((mem_openSegC_iff_openSegment a b d).mpr h))

/-- Distinct neighbors of `u` in a straight-line drawing have distinct directional angles from
`u`. -/
public theorem neighbor_dirAngle_inj {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) {u x y : V} {d₀ : ℂ} (hd₀ : d₀ ≠ 0)
    (hx : H.Adj u x) (hy : H.Adj u y)
    (heq : dirAngle d₀ (zpos D.pos x - zpos D.pos u) =
      dirAngle d₀ (zpos D.pos y - zpos D.pos u)) :
    x = y := by
  let p := zpos D.pos
  have hp_inj := zpos_inj D.inj
  have hvx : p x - p u ≠ 0 := sub_ne_zero.mpr (fun h => hx.ne' (hp_inj h))
  have hvy : p y - p u ≠ 0 := sub_ne_zero.mpr (fun h => hy.ne' (hp_inj h))
  obtain ⟨r, hr, hvec⟩ := exists_pos_scale_of_dirAngle_eq hd₀ hvx hvy heq.symm
  wlog hr_le : r ≤ 1 generalizing x y r with hW
  · have hgt : 1 < r := not_le.mp hr_le
    have hvec' : p x - p u = ((1 / r : ℝ) : ℂ) * (p y - p u) := by
      rw [hvec]
      push_cast
      field_simp [hr.ne']
    exact (hW hy hx heq.symm hvy hvx (1 / r) (div_pos one_pos hr) hvec'
      ((div_lt_one hr).mpr hgt).le).symm
  rcases eq_or_lt_of_le hr_le with rfl | hrlt
  · rw [Complex.ofReal_one, one_mul] at hvec
    exact (hp_inj (sub_left_inj.mp hvec)).symm
  · have hy_seg : p y ∈ openSegC (p u) (p x) := by
      refine ⟨r, hr, hrlt, ?_⟩
      have hpy : p y = p u + (r : ℂ) * (p x - p u) := by linear_combination hvec
      rw [hpy]
      push_cast
      ring
    exact False.elim (zpos_notMem_openSegC_of_adj D hx y hy_seg)

/-- If not all vertices of `D` are collinear and all lie in the closed left half-plane of `(u, v)`,
then some vertex lies strictly to the left. -/
public theorem zcross_noncollinear_left {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H)
    (hnoncol : ¬ ∀ a b c : V,
      cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0)
    {u v : V} (huv : u ≠ v)
    (hleft : ∀ z : V, 0 ≤ zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos z - zpos D.pos u)) :
    ∃ w : V, 0 < zcross (zpos D.pos v - zpos D.pos u) (zpos D.pos w - zpos D.pos u) := by
  by_contra hnot
  push Not at hnot
  have hzero (z : V) : cross2 (sub2 (D.pos v) (D.pos u)) (sub2 (D.pos z) (D.pos u)) = 0 :=
    (zcross_eq_cross2 D.pos u v z).symm ▸ le_antisymm (hnot z) (hleft z)
  apply hnoncol
  intro a b c
  have huv_pos : D.pos u ≠ D.pos v := fun h => huv (D.inj h)
  rw [line_coord_repr huv_pos (hzero a), line_coord_repr huv_pos (hzero b),
    line_coord_repr huv_pos (hzero c)]
  simp only [cross2, sub2]
  ring

/-! ### Collinear planar bound and maximal crossing-free drawings -/

/-- When all `n ≥ 3` vertices are collinear, a straight-line drawing can connect only consecutive
vertices along the line, giving at most `n - 1 ≤ 3n - 6` edges. -/
public theorem edgeCount_le_three_mul_sub_six_of_collinear {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hn : 3 ≤ Fintype.card V)
    (hcol : ∀ u v w : V,
      cross2 (sub2 (D.pos v) (D.pos u)) (sub2 (D.pos w) (D.pos u)) = 0) :
    G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
  classical
  rcases Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V) with ⟨u₀, u₁, hne01⟩
  have hab : D.pos u₀ ≠ D.pos u₁ := fun h => hne01 (D.inj h)
  let coord : V → ℝ := fun v => lineCoord (D.pos u₀) (D.pos u₁) (D.pos v)
  have hrepr (v : V) :
      D.pos v = ((D.pos u₀).1 + coord v * ((D.pos u₁).1 - (D.pos u₀).1),
        (D.pos u₀).2 + coord v * ((D.pos u₁).2 - (D.pos u₀).2)) :=
    line_coord_repr hab (hcol u₀ u₁ v)
  have hcoord_inj : Function.Injective coord :=
    fun v w hvw => D.inj (by rw [hrepr v, hrepr w, hvw])
  rcases sortedFinsetFun (Finset.univ : Finset V) coord (fun _ _ _ _ h => hcoord_inj h) with
    ⟨g, _, hg_inj, hg_mono, hg_surj⟩
  -- No edge can skip over an intermediate vertex along the sorted order `g`.
  have hadj_succ {i j : Fin (Finset.univ : Finset V).card} (hadj : G.Adj (g i) (g j))
      (hij : i < j) : i.val + 1 = j.val := by
    by_contra hne
    let k : Fin (Finset.univ : Finset V).card := ⟨i.val + 1, by omega⟩
    have h1 : coord (g i) < coord (g k) := hg_mono i k (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have h2 : coord (g k) < coord (g j) := hg_mono k j (Fin.mk_lt_mk.mpr (by omega))
    have hden : 0 < coord (g j) - coord (g i) := sub_pos.mpr (h1.trans h2)
    let t : ℝ := (coord (g k) - coord (g i)) / (coord (g j) - coord (g i))
    have hseg : D.pos (g k) ∈ openSegment ℝ (D.pos (g i)) (D.pos (g j)) := by
      refine mem_openSegment_prod_iff.mpr ⟨t, div_pos (sub_pos.mpr h1) hden,
        (div_lt_one hden).mpr (sub_lt_sub_right h2 _), ?_⟩
      rw [hrepr (g i), hrepr (g j), hrepr (g k)]
      dsimp only [t]
      ext <;> dsimp only <;> field_simp [hden.ne'] <;> ring
    exact D.no_vertex_on_edge (g i) (g j) (g k) hadj hseg
  -- Every edge of `G` is a consecutive pair `s(g i, g (i + 1))`.
  let consec : Finset (Sym2 V) :=
    (Finset.univ : Finset (Fin ((Finset.univ : Finset V).card - 1))).image
      fun i => s(g ⟨i.val, by omega⟩, g ⟨i.val + 1, by omega⟩)
  have hsub : G.edgeFinset ⊆ consec := by
    intro e he
    induction e using Sym2.ind with | _ u v
    have hadj : G.Adj u v := G.mem_edgeFinset.mp he
    obtain ⟨i, rfl⟩ := hg_surj u (Finset.mem_univ _)
    obtain ⟨j, rfl⟩ := hg_surj v (Finset.mem_univ _)
    have add_mem {a b : Fin (Finset.univ : Finset V).card} (h : G.Adj (g a) (g b)) (hab : a < b) :
        s(g a, g b) ∈ consec := by
      have hs := hadj_succ h hab
      exact Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, Finset.mem_univ _, by
        have h1 : g ⟨a.val, by omega⟩ = g a := rfl
        have h2 : g ⟨a.val + 1, by omega⟩ = g b := congrArg g (Fin.ext hs)
        rw [h1, h2]⟩
    rcases lt_or_gt_of_ne (fun h => hadj.ne (congrArg g h)) with hlt | hgt
    · exact add_mem hadj hlt
    · exact Sym2.eq_swap ▸ add_mem hadj.symm hgt
  have hle : G.edgeFinset.card ≤ (Finset.univ : Finset V).card - 1 :=
    (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
  rw [Finset.card_univ] at hle
  omega

/-- Distinct edges of `H` have disjoint open segments in `D`. -/
@[expose] public def HasDisjointEdges {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) : Prop :=
  ∀ u₁ v₁ u₂ v₂ : V, H.Adj u₁ v₁ → H.Adj u₂ v₂ → s(u₁, v₁) ≠ s(u₂, v₂) →
    Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂))

private theorem hasDisjointEdges_of_crossingCount_eq_zero {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hcr : D.crossingCount = 0) : HasDisjointEdges D :=
  fun u₁ v₁ u₂ v₂ h1 h2 hne =>
    Set.disjoint_iff_inter_eq_empty.mpr <| Set.eq_empty_iff_forall_notMem.mpr fun q hq =>
      D.crossingCount_eq_zero_iff.mp hcr (G.mem_edgeFinset.mpr h1) (G.mem_edgeFinset.mpr h2) hne
        ((D.crosses_mk u₁ v₁ u₂ v₂).mpr ⟨q, hq⟩)

/-- A straight-line drawing `D` of `H` is maximal crossing-free if distinct edges have disjoint
open segments and no non-adjacent pair of distinct vertices can be joined without hitting another
vertex or crossing an existing edge. -/
public structure IsMaxCrossingFree {V : Type*} {H : SimpleGraph V}
    (D : StraightLineDrawing V H) : Prop where
  /-- Distinct edges of `H` have disjoint open segments. -/
  disjoint : HasDisjointEdges D
  /-- Every non-adjacent pair of distinct vertices is blocked by a vertex or an existing edge. -/
  maximal : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
    (∃ w : V, w ≠ u ∧ w ≠ v ∧ D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v)) ∨
    (∃ a b : V, H.Adj a b ∧
      ¬ Disjoint (openSegment ℝ (D.pos u) (D.pos v)) (openSegment ℝ (D.pos a) (D.pos b)))

/-- Every crossing-free straight-line drawing extends on the same vertex positions to a maximal
crossing-free drawing. -/
public theorem exists_max_crossingFree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : StraightLineDrawing V G)
    (hcr : D.crossingCount = 0) :
    ∃ (H : SimpleGraph V) (DH : StraightLineDrawing V H),
      G ≤ H ∧ DH.pos = D.pos ∧ IsMaxCrossingFree DH := by
  classical
  -- Maximize the edge set among crossing-free straight-line supergraphs on `D.pos`.
  let Valid (E : Finset (Sym2 V)) : Prop :=
    G.edgeFinset ⊆ E ∧
    (∀ u v w : V, s(u, v) ∈ E → u ≠ v → D.pos w ∉ openSegment ℝ (D.pos u) (D.pos v)) ∧
    (∀ u₁ v₁ u₂ v₂ : V, s(u₁, v₁) ∈ E → u₁ ≠ v₁ → s(u₂, v₂) ∈ E → u₂ ≠ v₂ →
      s(u₁, v₁) ≠ s(u₂, v₂) →
      Disjoint (openSegment ℝ (D.pos u₁) (D.pos v₁)) (openSegment ℝ (D.pos u₂) (D.pos v₂)))
  let cands : Finset (Finset (Sym2 V)) := Finset.univ.filter Valid
  have hG_valid : G.edgeFinset ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.Subset.rfl,
      fun u v w h _ => D.no_vertex_on_edge u v w (G.mem_edgeFinset.mp h),
      fun u₁ v₁ u₂ v₂ h1 _ h2 _ => hasDisjointEdges_of_crossingCount_eq_zero D hcr u₁ v₁ u₂ v₂
        (G.mem_edgeFinset.mp h1) (G.mem_edgeFinset.mp h2)⟩
  rcases Finset.exists_max_image cands Finset.card ⟨_, hG_valid⟩ with ⟨E, hEc, hmax⟩
  obtain ⟨hGE, hnov, hdisj⟩ := (Finset.mem_filter.mp hEc).2
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hH_adj {x y : V} : H.Adj x y ↔ s(x, y) ∈ E ∧ x ≠ y := by
    simp only [H, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  let DH : StraightLineDrawing V H :=
    ⟨D.pos, D.inj, fun u v w h => hnov u v w (hH_adj.mp h).1 (hH_adj.mp h).2⟩
  refine ⟨H, DH, fun u v h => hH_adj.mpr ⟨hGE (G.mem_edgeFinset.mpr h), h.ne⟩, rfl,
    fun u₁ v₁ u₂ v₂ h1 h2 => hdisj u₁ v₁ u₂ v₂ (hH_adj.mp h1).1 (hH_adj.mp h1).2
      (hH_adj.mp h2).1 (hH_adj.mp h2).2, fun u v hne hnadj => ?_⟩
  by_contra hblk
  push Not at hblk
  obtain ⟨hnov_uv, hdisj_uv⟩ := hblk
  have hnot_mem : s(u, v) ∉ E := fun h => hnadj (hH_adj.mpr ⟨h, hne⟩)
  have hE1_valid : insert s(u, v) E ∈ cands := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGE.trans (Finset.subset_insert _ _), ?_, ?_⟩
    · intro x y w hxy hxy_ne hw
      rcases Finset.mem_insert.mp hxy with heq | hE
      · have hw_uv : D.pos w ∈ openSegment ℝ (D.pos u) (D.pos v) :=
          (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hw)
            (fun ⟨h1, h2⟩ => openSegment_symm ℝ (D.pos v) (D.pos u) ▸ h1 ▸ h2 ▸ hw)
        by_cases hwu : w = u
        · exact hne (D.inj (left_mem_openSegment_iff.mp (hwu ▸ hw_uv)))
        · by_cases hwv : w = v
          · exact hne (D.inj (right_mem_openSegment_iff.mp (hwv ▸ hw_uv)))
          · exact hnov_uv w hwu hwv hw_uv
      · exact hnov x y w hE hxy_ne hw
    · have hnew {a b x y : V} (hab : s(a, b) ∈ E) (hab_ne : a ≠ b) (heq : s(x, y) = s(u, v)) :
          Disjoint (openSegment ℝ (D.pos a) (D.pos b)) (openSegment ℝ (D.pos x) (D.pos y)) :=
        have hd := (hdisj_uv a b (hH_adj.mpr ⟨hab, hab_ne⟩)).symm
        (Sym2.eq_iff.mp heq).elim (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ hd)
          (fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ (openSegment_symm ℝ (D.pos u) (D.pos v) ▸ hd))
      intro x₁ y₁ x₂ y₂ h1 h1_ne h2 h2_ne h12
      rcases Finset.mem_insert.mp h1 with h1eq | h1E <;>
        rcases Finset.mem_insert.mp h2 with h2eq | h2E
      · exact absurd (h1eq.trans h2eq.symm) h12
      · exact (hnew h2E h2_ne h1eq).symm
      · exact hnew h1E h1_ne h2eq
      · exact hdisj x₁ y₁ x₂ y₂ h1E h1_ne h2E h2_ne h12
  have hle := hmax (insert s(u, v) E) hE1_valid
  rw [Finset.card_insert_of_notMem hnot_mem] at hle
  omega

end Cslib.Incidence.PlanarEuler
