/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Normed.PiLpDist
public import CslibFrontier.Foundations.Geometry.CAT0.Basic

/-!
# Euclidean cones and the symmetrization of suppliers

The *pairing* of two points `x, z` at a base point `o` of a pseudometric space is
`⟨x, z⟩_o = ½ (|ox|² + |oz|² - |xz|²)` (`Cslib.CAT0.pairing`); it satisfies the Cauchy–Schwarz
inequality `|⟨x, z⟩_o| ≤ |ox| |oz|` (`Cslib.CAT0.abs_pairing_le`).

A *Euclidean cone* (`Cslib.CAT0.EuclideanCone`) is a pseudometric space with a tip `0` and dilations
`z ↦ τ z`, `τ ≥ 0`, satisfying the cone law
`|x, τ z|² = |x|² - 2 τ ⟨x, z⟩ + τ² |z|²` [Anonymous, Section 4.2][Anonymous2026MonotoneCNF],
where `|x| = |0 x|` and the pairing is at the tip. The pairing is then homogeneous under dilations
(`EuclideanCone.pairing_dilate_right`). A finite `ℓ²` product of cones is a cone, with
the pairing adding over the coordinates
(`EuclideanCone.piFamily`, `EuclideanCone.pairing_piFamily`). Points `u_i` are *centered* if
`∑ᵢ ⟨v, u_i⟩ ≤ 0` for every `v` (`EuclideanCone.Centered`).

**Symmetrization** (the last step of the proof of
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF]). Let `U_i` be centered points of a cone,
`i ∈ Fin d`, with `∑ᵢ |U_i|² = d`, and `Z_{f,h}` points for the translates `S_f + h` of sets
`S_f ⊆ Fin d`, with `|Z_{f,h}|² ≤ R`. Suppose numbers `β_i` with `∑ᵢ β_i ≥ B d` are below
`⟨U_i, Z_{f,h}⟩` whenever `i ∈ S_f + h`. In the product of `d` copies, the points
`u_i = d^{-1/2} (U_{i+h})_h` and `Z_f = d^{-1/2} (Z_{f,h})_h` are unit and centered, have
`|Z_f|² ≤ R`, and `⟨u_i, Z_f⟩ ≥ B` for every `i ∈ S_f`, not only on average
(`EuclideanCone.symmetrize_unit`, `EuclideanCone.centered_symmetrize`,
`EuclideanCone.symmetrize_norm_sq_le`, `EuclideanCone.le_pairing_symmetrize`).

## Main definitions

* `Cslib.CAT0.pairing`: the pairing at a base point.
* `Cslib.CAT0.EuclideanCone`: tip, dilations and the cone law.
* `Cslib.CAT0.EuclideanCone.Centered`.
* `Cslib.CAT0.EuclideanCone.piFamily`, `Cslib.CAT0.EuclideanCone.pi`: finite products of cones.
* `Cslib.CAT0.EuclideanCone.symmetrize`: `d^{-1/2}` times a point of the product.
* `Cslib.CAT0.TangentCone`: a Euclidean cone with a logarithm at a basepoint.

## Main results

* `Cslib.CAT0.EuclideanCone.dist_dilate_ray` compares two dilations on the same ray.
* `Cslib.CAT0.TangentCone.pairing_le_pairing_log`: logarithms do not decrease pairings.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 4.2 and Section 8][Anonymous2026MonotoneCNF]
-/

public section

open Finset
open Cslib.ForMathlib.PiLp (dist_sq_eq_sum)

namespace Cslib.CAT0

/-! ### The pairing -/

section Pairing

variable {Y : Type*} [PseudoMetricSpace Y]

/-- The *pairing* `⟨x, z⟩_o = ½ (|ox|² + |oz|² - |xz|²)` at the base point `o`. -/
@[expose] noncomputable def pairing (o x z : Y) : ℝ :=
  (dist o x ^ 2 + dist o z ^ 2 - dist x z ^ 2) / 2

theorem pairing_comm (o x z : Y) : pairing o x z = pairing o z x := by
  rw [pairing, pairing, dist_comm x z]
  ring

@[simp] theorem pairing_self (o x : Y) : pairing o x x = dist o x ^ 2 := by
  simp [pairing]

@[simp] theorem pairing_base_left (o z : Y) : pairing o o z = 0 := by
  simp [pairing]

/-- The squared distance written through the pairing at a base point. -/
theorem dist_sq_eq_of_pairing (o x z : Y) :
    dist x z ^ 2 = dist o x ^ 2 + dist o z ^ 2 - 2 * pairing o x z := by
  unfold pairing
  ring

/-- **Cauchy–Schwarz** for the pairing in a pseudometric space. -/
theorem abs_pairing_le (o x z : Y) : |pairing o x z| ≤ dist o x * dist o z := by
  have h3 : (dist o x - dist o z) ^ 2 ≤ dist x z ^ 2 := sq_le_sq'
    (by linarith [dist_triangle o x z]) (by linarith [dist_comm z x ▸ dist_triangle o z x])
  have h4 : dist x z ^ 2 ≤ (dist o x + dist o z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (dist_comm x o ▸ dist_triangle x o z) 2
  rw [abs_le, pairing]
  constructor <;> nlinarith

end Pairing

/-! ### Euclidean cones -/

/-- A *Euclidean cone* on a pseudometric space consists of a tip and dilations `z ↦ τ z`
for `τ ≥ 0`, with the cone law
`|x, τ z|² = |x|² - 2 τ ⟨x, z⟩ + τ² |z|²`, where `|x|` is the distance to the tip and the pairing
is at the tip. -/
structure EuclideanCone (Y : Type*) [PseudoMetricSpace Y] where
  /-- The tip. -/
  tip : Y
  /-- The dilation by `τ`. -/
  dilate : ℝ → Y → Y
  /-- The cone law. -/
  dist_dilate_sq : ∀ τ, 0 ≤ τ → ∀ x z,
    dist x (dilate τ z) ^ 2 = dist tip x ^ 2 - 2 * τ * pairing tip x z + τ ^ 2 * dist tip z ^ 2

namespace EuclideanCone

section PseudoMetric

variable {Y : Type*} [PseudoMetricSpace Y] (C : EuclideanCone Y)

/-- A dilation by `τ` multiplies the distance to the tip by `τ`. -/
theorem dist_tip_dilate {τ : ℝ} (hτ : 0 ≤ τ) (z : Y) :
    dist C.tip (C.dilate τ z) = τ * dist C.tip z := by
  have h := C.dist_dilate_sq τ hτ C.tip z
  simp only [dist_self, pairing_base_left] at h
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hτ dist_nonneg) two_ne_zero).1 ?_
  rw [h]
  ring

/-- The pairing is homogeneous under dilations. -/
theorem pairing_dilate_right {τ : ℝ} (hτ : 0 ≤ τ) (x z : Y) :
    pairing C.tip x (C.dilate τ z) = τ * pairing C.tip x z := by
  rw [pairing, C.dist_dilate_sq τ hτ x z, C.dist_tip_dilate hτ]
  ring

theorem pairing_dilate_left {τ : ℝ} (hτ : 0 ≤ τ) (x z : Y) :
    pairing C.tip (C.dilate τ x) z = τ * pairing C.tip x z := by
  rw [pairing_comm, C.pairing_dilate_right hτ, pairing_comm]

/-- The distance between two dilations by the same factor. -/
theorem dist_dilate_dilate {τ : ℝ} (hτ : 0 ≤ τ) (x z : Y) :
    dist (C.dilate τ x) (C.dilate τ z) = τ * dist x z := by
  refine (pow_left_inj₀ dist_nonneg (mul_nonneg hτ dist_nonneg) two_ne_zero).1 ?_
  rw [C.dist_dilate_sq τ hτ, C.dist_tip_dilate hτ, C.pairing_dilate_left hτ,
    mul_pow, mul_pow, dist_sq_eq_of_pairing C.tip x z]
  ring

/-- Two points of a dilation ray are separated by the difference of scales times its radius. -/
theorem dist_dilate_ray {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (y : Y) :
    dist (C.dilate s y) (C.dilate t y) = |s - t| * dist C.tip y := by
  apply (pow_left_inj₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg) two_ne_zero).mp
  rw [C.dist_dilate_sq t ht, C.dist_tip_dilate hs, C.pairing_dilate_left hs,
    pairing_self]
  simp only [mul_pow, sq_abs]
  ring

end PseudoMetric

variable {Y : Type*} [MetricSpace Y] (C : EuclideanCone Y)

/-- Points are *centered* if their pairings with every point have a nonpositive sum. -/
@[expose] def Centered {ι : Type*} [Fintype ι] (u : ι → Y) : Prop :=
  ∀ v, ∑ i, pairing C.tip v (u i) ≤ 0

/-! ### Products -/

section PiFamily

variable {κ : Type*} [Fintype κ] {Y : κ → Type*} [∀ k, MetricSpace (Y k)]

/-- The pairing in a finite `ℓ²` product of spaces adds over the coordinates. -/
theorem pairing_piFamily (o : ∀ k, Y k) (x z : PiLp 2 Y) :
    pairing (WithLp.toLp 2 o) x z = ∑ k, pairing (o k) (x k) (z k) := by
  simp only [pairing, dist_sq_eq_sum, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- The `ℓ²` product of finitely many cones, with the dilations in each coordinate. -/
@[expose] noncomputable def piFamily (K : ∀ k, EuclideanCone (Y k)) : EuclideanCone (PiLp 2 Y) where
  tip := WithLp.toLp 2 fun k => (K k).tip
  dilate τ x := WithLp.toLp 2 fun k => (K k).dilate τ (x k)
  dist_dilate_sq τ hτ x z := by
    simp only [pairing_piFamily, dist_sq_eq_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => (K k).dist_dilate_sq τ hτ _ _

/-- The squared norm in a product of cones is the sum of the squared coordinate norms. -/
theorem dist_piFamily_tip_sq (K : ∀ k, EuclideanCone (Y k)) (x : PiLp 2 Y) :
    dist (piFamily K).tip x ^ 2 = ∑ k, dist (K k).tip (x k) ^ 2 := by
  rw [dist_sq_eq_sum]
  rfl

/-- The pairing at the product tip is the sum of the pairings at the coordinate tips. -/
theorem pairing_piFamily_tip (K : ∀ k, EuclideanCone (Y k)) (x z : PiLp 2 Y) :
    pairing (piFamily K).tip x z = ∑ k, pairing (K k).tip (x k) (z k) :=
  pairing_piFamily _ x z

end PiFamily

section Pi

variable {ι : Type*} [Fintype ι]

/-- The pairing in a finite `ℓ²` product adds over the coordinates. -/
theorem pairing_pi (o : Y) (x z : PiLp 2 fun _ : ι => Y) :
    pairing (WithLp.toLp 2 fun _ => o) x z = ∑ h, pairing o (x h) (z h) :=
  pairing_piFamily (fun _ => o) x z

/-- The `ℓ²` product of copies of a cone, with the dilations in each coordinate. -/
@[expose] noncomputable def pi (ι : Type*) [Fintype ι] : EuclideanCone (PiLp 2 fun _ : ι => Y) :=
  piFamily (fun _ => C)

/-- The squared norm in the product is the sum of the squared norms of the coordinates. -/
theorem dist_pi_tip_sq (x : PiLp 2 fun _ : ι => Y) :
    dist (C.pi ι).tip x ^ 2 = ∑ h, dist C.tip (x h) ^ 2 :=
  dist_piFamily_tip_sq (fun _ => C) x

theorem pairing_pi_tip (x z : PiLp 2 fun _ : ι => Y) :
    pairing (C.pi ι).tip x z = ∑ h, pairing C.tip (x h) (z h) :=
  pairing_pi C.tip x z

end Pi

/-! ### Symmetrization -/

section Symmetrize

variable {d : ℕ} [NeZero d]

/-- The point `d^{-1/2} (x_h)_h` of the product of `d` copies. -/
@[expose] noncomputable def symmetrize (x : Fin d → Y) : PiLp 2 fun _ : Fin d => Y :=
  (C.pi (Fin d)).dilate (√d)⁻¹ (WithLp.toLp 2 x)

omit [NeZero d] in
private theorem sqrt_inv_nonneg' : (0 : ℝ) ≤ (√(d : ℝ))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)

omit [NeZero d] in
private theorem sqrt_inv_sq : (√(d : ℝ))⁻¹ ^ 2 = (d : ℝ)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

/-- For `d ≠ 0`, the squared norm of the symmetrized point is the mean of the squared norms. -/
theorem dist_tip_symmetrize_sq (x : Fin d → Y) :
    dist (C.pi (Fin d)).tip (C.symmetrize x) ^ 2 = (∑ h, dist C.tip (x h) ^ 2) / d := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [eq_div_iff hd, symmetrize, (C.pi (Fin d)).dist_tip_dilate sqrt_inv_nonneg', mul_pow,
    sqrt_inv_sq, dist_pi_tip_sq, mul_right_comm, inv_mul_cancel₀ hd, one_mul]

/-- For `d ≠ 0`, the pairing of two symmetrized points is the mean of the pairings of the
coordinates. -/
theorem pairing_symmetrize (x z : Fin d → Y) :
    pairing (C.pi (Fin d)).tip (C.symmetrize x) (C.symmetrize z) =
      (∑ h, pairing C.tip (x h) (z h)) / d := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [eq_div_iff hd, symmetrize, symmetrize, (C.pi (Fin d)).pairing_dilate_left sqrt_inv_nonneg',
    (C.pi (Fin d)).pairing_dilate_right sqrt_inv_nonneg', ← mul_assoc, ← sq, sqrt_inv_sq,
    pairing_pi_tip, mul_right_comm, inv_mul_cancel₀ hd, one_mul]

/-- **Unit sites.** If `∑ᵢ |U_i|² = d`, the points `u_i = d^{-1/2} (U_{i+h})_h` are unit. -/
theorem symmetrize_unit (U : Fin d → Y) (hU : ∑ i, dist C.tip (U i) ^ 2 = d) (i : Fin d) :
    dist (C.pi (Fin d)).tip (C.symmetrize fun h => U (i + h)) = 1 := by
  refine (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).1 ?_
  rw [C.dist_tip_symmetrize_sq,
    show (∑ h, dist C.tip (U (i + h)) ^ 2) = ∑ j, dist C.tip (U j) ^ 2 from
      Equiv.sum_comp (Equiv.addLeft i) (fun j => dist C.tip (U j) ^ 2),
    hU, div_self (Nat.cast_ne_zero.2 (NeZero.ne d)), one_pow]

/-- **Centered sites.** If the `U_i` are centered, so are the `u_i = d^{-1/2} (U_{i+h})_h`. -/
theorem centered_symmetrize (U : Fin d → Y) (hU : C.Centered U) :
    (C.pi (Fin d)).Centered fun i => C.symmetrize fun h => U (i + h) := fun v => by
  simp only [symmetrize, (C.pi (Fin d)).pairing_dilate_right sqrt_inv_nonneg',
    ← Finset.mul_sum, pairing_pi_tip]
  rw [Finset.sum_comm]
  refine mul_nonpos_of_nonneg_of_nonpos sqrt_inv_nonneg' (Finset.sum_nonpos fun h _ => ?_)
  simpa only [Equiv.coe_addRight] using
    (Equiv.sum_comp (Equiv.addRight h) fun j => pairing C.tip (v h) (U j)).trans_le (hU (v h))

/-- **Suppliers.** The squared norm of `Z_f = d^{-1/2} (Z_{f,h})_h` is at most the bound of the
coordinates. -/
theorem symmetrize_norm_sq_le (z : Fin d → Y) {R : ℝ} (hz : ∀ h, dist C.tip (z h) ^ 2 ≤ R) :
    dist (C.pi (Fin d)).tip (C.symmetrize z) ^ 2 ≤ R := by
  rw [C.dist_tip_symmetrize_sq, div_le_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))]
  exact (Finset.sum_le_sum fun h _ => hz h).trans_eq (by simp [mul_comm])

/-- **Every incidence.** If numbers `β_i` with `∑ᵢ β_i ≥ B d` are below `⟨U_i, Z_{f,h}⟩` whenever
`i ∈ S_f + h`, then `⟨u_i, Z_f⟩ ≥ B` for every `i ∈ S_f`. -/
theorem le_pairing_symmetrize {D : Type*} (S : D → Finset (Fin d)) (U : Fin d → Y)
    (Z : D → Fin d → Y) (β : Fin d → ℝ) {B : ℝ} (hβ : ∀ f h i, i - h ∈ S f →
      β i ≤ pairing C.tip (U i) (Z f h)) (hsum : B * d ≤ ∑ i, β i) (f : D) {i : Fin d}
    (hi : i ∈ S f) :
    B ≤ pairing (C.pi (Fin d)).tip (C.symmetrize fun h => U (i + h)) (C.symmetrize (Z f)) := by
  rw [C.pairing_symmetrize, le_div_iff₀ (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d)))]
  exact (hsum.trans_eq (Equiv.sum_comp (Equiv.addLeft i) β).symm).trans
    (Finset.sum_le_sum fun h _ => hβ f h (i + h) (by rwa [add_sub_cancel_right]))

end Symmetrize

end EuclideanCone

universe u in
/-- A *tangent cone* at a point `o` [OpenAI2026HamiltonianPermanent, Section 7.4]: a Euclidean cone
and a logarithm map that sends distances to `o` to norms, does not increase distances, and sends
points with barycenter `o` to centered points. -/
structure TangentCone (Y : Type u) [MetricSpace Y] (o : Y) where
  /-- The carrier of the cone. -/
  C : Type u
  /-- The metric on the cone. -/
  [metric : MetricSpace C]
  /-- The cone structure. -/
  cone : EuclideanCone C
  /-- The logarithm map. -/
  log : Y → C
  /-- The logarithm preserves the distance to the basepoint as a norm. -/
  dist_tip_log : ∀ y, dist cone.tip (log y) = dist o y
  /-- The logarithm is nonexpanding. -/
  dist_log_le : ∀ y y', dist (log y) (log y') ≤ dist y y'
  /-- The logarithms of points with barycenter `o` are centered. -/
  centered : ∀ {n : ℕ} (v : Fin n → Y), IsBarycenter (fun _ => 1) v o → cone.Centered (log ∘ v)

attribute [instance] TangentCone.metric

/-- The logarithm map does not decrease pairings: `⟨x, y⟩_o ≤ ⟨log x, log y⟩`. -/
theorem TangentCone.pairing_le_pairing_log {Y : Type*} [MetricSpace Y] {o : Y} (T : TangentCone Y o)
    (x y : Y) : pairing o x y ≤ pairing T.cone.tip (T.log x) (T.log y) := by
  have h := pow_le_pow_left₀ dist_nonneg (T.dist_log_le x y) 2
  rw [pairing, pairing, T.dist_tip_log, T.dist_tip_log]
  linarith

end Cslib.CAT0
