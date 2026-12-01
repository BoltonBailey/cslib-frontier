/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Normed.PiLpDist

/-!
# Euclidean cones and the symmetrization of suppliers

The *pairing* of two points `x, z` at a base point `o` of a metric space is
`⟨x, z⟩_o = ½ (|ox|² + |oz|² - |xz|²)` (`Cslib.CAT0.pairing`); it satisfies the Cauchy–Schwarz
inequality `|⟨x, z⟩_o| ≤ |ox| |oz|` in every metric space (`Cslib.CAT0.abs_pairing_le`).

A *Euclidean cone* (`Cslib.CAT0.EuclideanCone`) is a metric space with a tip `0` and dilations
`z ↦ τ z`, `τ ≥ 0`, satisfying the cone law
`|x, τ z|² = |x|² - 2 τ ⟨x, z⟩ + τ² |z|²` [Anonymous, Section 4.2][Anonymous2026MonotoneCNF],
where `|x| = |0 x|` and the pairing is at the tip. The pairing is then homogeneous under dilations
(`EuclideanCone.pairing_dilate_right`). A finite `ℓ²` product of copies of a cone is a cone, with
the pairing adding over the coordinates (`EuclideanCone.pi`, `EuclideanCone.pairing_pi`). Points
`u_i` are *centered* if `∑ᵢ ⟨v, u_i⟩ ≤ 0` for every `v` (`EuclideanCone.Centered`).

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
* `Cslib.CAT0.EuclideanCone.Centered`, `Cslib.CAT0.EuclideanCone.pi`.
* `Cslib.CAT0.EuclideanCone.symmetrize`: `d^{-1/2}` times a point of the product.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 4.2 and Section 8][Anonymous2026MonotoneCNF]
-/

public section

open Finset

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

/-- **Cauchy–Schwarz** for the pairing, in every metric space. -/
theorem abs_pairing_le (o x z : Y) : |pairing o x z| ≤ dist o x * dist o z := by
  have t1 := dist_triangle o z x
  have t2 := dist_triangle o x z
  rw [dist_comm z x] at t1
  have h2 := dist_triangle x o z
  rw [dist_comm x o] at h2
  have h3 : (dist o x - dist o z) ^ 2 ≤ dist x z ^ 2 :=
    sq_le_sq' (by linarith) (by linarith)
  have h4 : dist x z ^ 2 ≤ (dist o x + dist o z) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h2 2
  rw [abs_le, pairing]
  constructor <;> nlinarith

end Pairing

/-! ### Euclidean cones -/

/-- A *Euclidean cone*: a tip and dilations `z ↦ τ z` for `τ ≥ 0` with the cone law
`|x, τ z|² = |x|² - 2 τ ⟨x, z⟩ + τ² |z|²`, where `|x|` is the distance to the tip and the pairing
is at the tip. -/
structure EuclideanCone (Y : Type*) [MetricSpace Y] where
  /-- The tip. -/
  tip : Y
  /-- The dilation by `τ`. -/
  dilate : ℝ → Y → Y
  /-- The cone law. -/
  dist_dilate_sq : ∀ τ, 0 ≤ τ → ∀ x z,
    dist x (dilate τ z) ^ 2 = dist tip x ^ 2 - 2 * τ * pairing tip x z + τ ^ 2 * dist tip z ^ 2

namespace EuclideanCone

variable {Y : Type*} [MetricSpace Y] (C : EuclideanCone Y)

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
  have h := C.dist_dilate_sq τ hτ x z
  rw [show pairing C.tip x (C.dilate τ z) =
      (dist C.tip x ^ 2 + dist C.tip (C.dilate τ z) ^ 2 - dist x (C.dilate τ z) ^ 2) / 2 from rfl,
    h, C.dist_tip_dilate hτ]
  ring

theorem pairing_dilate_left {τ : ℝ} (hτ : 0 ≤ τ) (x z : Y) :
    pairing C.tip (C.dilate τ x) z = τ * pairing C.tip x z := by
  rw [pairing_comm, C.pairing_dilate_right hτ, pairing_comm]

/-- Points are *centered* if their pairings with every point have a nonpositive sum. -/
@[expose] def Centered {ι : Type*} [Fintype ι] (u : ι → Y) : Prop :=
  ∀ v, ∑ i, pairing C.tip v (u i) ≤ 0

/-! ### Products -/

section Pi

variable {ι : Type*} [Fintype ι]

/-- The pairing in a finite `ℓ²` product adds over the coordinates. -/
theorem pairing_pi (o : Y) (x z : PiLp 2 fun _ : ι => Y) :
    pairing (WithLp.toLp 2 fun _ => o) x z = ∑ h, pairing o (x h) (z h) := by
  simp only [pairing, PiLp.dist_sq_eq_sum, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

/-- The `ℓ²` product of copies of a cone, with the dilations in each coordinate. -/
@[expose] noncomputable def pi (ι : Type*) [Fintype ι] : EuclideanCone (PiLp 2 fun _ : ι => Y) where
  tip := WithLp.toLp 2 fun _ => C.tip
  dilate τ x := WithLp.toLp 2 fun h => C.dilate τ (x h)
  dist_dilate_sq τ hτ x z := by
    simp only [pairing_pi, PiLp.dist_sq_eq_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => C.dist_dilate_sq τ hτ _ _

/-- The squared norm in the product is the sum of the squared norms of the coordinates. -/
theorem dist_pi_tip_sq (x : PiLp 2 fun _ : ι => Y) :
    dist (C.pi ι).tip x ^ 2 = ∑ h, dist C.tip (x h) ^ 2 :=
  PiLp.dist_sq_eq_sum _ _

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

omit [NeZero d] in
/-- The squared norm of the symmetrized point is the mean of the squared norms. -/
theorem dist_tip_symmetrize_sq (x : Fin d → Y) :
    dist (C.pi (Fin d)).tip (C.symmetrize x) ^ 2 = (∑ h, dist C.tip (x h) ^ 2) / d := by
  rw [symmetrize, (C.pi (Fin d)).dist_tip_dilate sqrt_inv_nonneg', mul_pow, sqrt_inv_sq,
    dist_pi_tip_sq]
  ring

omit [NeZero d] in
/-- The pairing of two symmetrized points is the mean of the pairings of the coordinates. -/
theorem pairing_symmetrize (x z : Fin d → Y) :
    pairing (C.pi (Fin d)).tip (C.symmetrize x) (C.symmetrize z) =
      (∑ h, pairing C.tip (x h) (z h)) / d := by
  rw [symmetrize, symmetrize, (C.pi (Fin d)).pairing_dilate_left sqrt_inv_nonneg',
    (C.pi (Fin d)).pairing_dilate_right sqrt_inv_nonneg', ← mul_assoc, ← sq, sqrt_inv_sq,
    pairing_pi_tip]
  ring

/-- **Unit sites.** If `∑ᵢ |U_i|² = d`, the points `u_i = d^{-1/2} (U_{i+h})_h` are unit. -/
theorem symmetrize_unit (U : Fin d → Y) (hU : ∑ i, dist C.tip (U i) ^ 2 = d) (i : Fin d) :
    dist (C.pi (Fin d)).tip (C.symmetrize fun h => U (i + h)) = 1 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h := C.dist_tip_symmetrize_sq fun h => U (i + h)
  have e := Equiv.sum_comp (Equiv.addLeft i) (fun j => dist C.tip (U j) ^ 2)
  simp only [Equiv.coe_addLeft] at e
  rw [e, hU, div_self hd] at h
  exact (pow_left_inj₀ dist_nonneg zero_le_one two_ne_zero).1 (by rw [h, one_pow])

/-- **Centered sites.** If the `U_i` are centered, so are the `u_i = d^{-1/2} (U_{i+h})_h`. -/
theorem centered_symmetrize (U : Fin d → Y) (hU : C.Centered U) :
    (C.pi (Fin d)).Centered fun i => C.symmetrize fun h => U (i + h) := by
  intro v
  have hsum : ∑ i, pairing (C.pi (Fin d)).tip v (C.symmetrize fun h => U (i + h)) =
      (√(d : ℝ))⁻¹ * ∑ h, ∑ i, pairing C.tip (v h) (U (i + h)) := by
    simp only [symmetrize, (C.pi (Fin d)).pairing_dilate_right sqrt_inv_nonneg',
      ← Finset.mul_sum, pairing_pi_tip]
    rw [Finset.sum_comm]
  rw [hsum]
  refine mul_nonpos_of_nonneg_of_nonpos sqrt_inv_nonneg' (Finset.sum_nonpos fun h _ => ?_)
  have := Equiv.sum_comp (Equiv.addRight h) fun j => pairing C.tip (v h) (U j)
  simp only [Equiv.coe_addRight] at this
  rw [this]
  exact hU (v h)

/-- **Suppliers.** The squared norm of `Z_f = d^{-1/2} (Z_{f,h})_h` is at most the bound of the
coordinates. -/
theorem symmetrize_norm_sq_le (z : Fin d → Y) {R : ℝ} (hz : ∀ h, dist C.tip (z h) ^ 2 ≤ R) :
    dist (C.pi (Fin d)).tip (C.symmetrize z) ^ 2 ≤ R := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [C.dist_tip_symmetrize_sq, div_le_iff₀ hd]
  calc ∑ h, dist C.tip (z h) ^ 2 ≤ ∑ _h : Fin d, R := Finset.sum_le_sum fun h _ => hz h
    _ = R * d := by simp [mul_comm]

/-- **Every incidence.** If numbers `β_i` with `∑ᵢ β_i ≥ B d` are below `⟨U_i, Z_{f,h}⟩` whenever
`i ∈ S_f + h`, then `⟨u_i, Z_f⟩ ≥ B` for every `i ∈ S_f`. -/
theorem le_pairing_symmetrize {D : Type*} (S : D → Finset (Fin d)) (U : Fin d → Y)
    (Z : D → Fin d → Y) (β : Fin d → ℝ) {B : ℝ} (hβ : ∀ f h i, i - h ∈ S f →
      β i ≤ pairing C.tip (U i) (Z f h)) (hsum : B * d ≤ ∑ i, β i) (f : D) {i : Fin d}
    (hi : i ∈ S f) :
    B ≤ pairing (C.pi (Fin d)).tip (C.symmetrize fun h => U (i + h)) (C.symmetrize (Z f)) := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  rw [C.pairing_symmetrize, le_div_iff₀ hd]
  calc B * d ≤ ∑ j, β j := hsum
    _ = ∑ h, β (i + h) := (Equiv.sum_comp (Equiv.addLeft i) β).symm
    _ ≤ ∑ h, pairing C.tip (U (i + h)) (Z f h) := Finset.sum_le_sum fun h _ =>
        hβ f h (i + h) (by rwa [add_sub_cancel_right])

end Symmetrize

end EuclideanCone

end Cslib.CAT0
