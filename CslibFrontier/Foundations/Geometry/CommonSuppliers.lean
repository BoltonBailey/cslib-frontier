/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.Geometry.CAT0.Cone
import CslibFrontier.Foundations.Geometry.CAT0.CheapCenter
import CslibFrontier.Foundations.Geometry.CAT0.Exchange
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Common suppliers

The step "from the placement to a supplier for each list" in the proof of the pointwise certificate
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF], from a placement `z` of the arrays and the labels
in a complete CAT(0) space `X` (`Cslib.Placement.exists_commonSuppliers`).

Work in the `ℓ²` power `Y = X^G` over the arrays `G = (Fin d)^J`. Each list label `f` gives the
point `p_f = (z(g, f))_g`; label changes put them in the ball about the reference point `p_*` of
radius `ρ = √(|G| c_rep)`. Shifting digit `r` by the site `i` is an isometry `T_{r,i}` of `Y`, and
digit moves put `p_f` in the cheap set of `i` (displacement at most `√(|G| c_chp)`) whenever
`i ∈ S_f`. The *coordinate exchange* inequality [OpenAI2026HamiltonianPermanent, Equation (7.1)]
(`Cslib.CAT0.expect_dist_sq_le_sum_expect_update`) turns the spread of the placement into the
spread of every point of the ball under the `T_{r,i}`. The center `o` of the cheap sets
(`Cslib.CAT0.exists_cheapCenter`) and the tangent cone at `o`
[OpenAI2026HamiltonianPermanent, Section 7.4], a hypothesis here (`Cslib.CAT0.TangentCone`),
give centered points `U_i` with `∑ |U_i|² = d` and suppliers `Z_f` with `|Z_f|² ≤ 4 c_rep` and
`⟨U_i, Z_f⟩ ≥ β_i` whenever `i ∈ S_f`, where `∑ β_i ≥ d (κ / √J - √c_chp) / 2` if the spread of
the placement exceeds `|G| (κ + 2 √c_rep)` in `ℓ²` norm. The manuscript takes for the convex set
of `i` the closed convex hull of the `p_f` with `i ∈ S_f`; the cheap set contains it.

Distances in `Y` are not averaged over `G`, unlike the manuscript; the suppliers are dilated by
`|G|^{-1/2}` at the end.

The tangent cones are supplied as a hypothesis. The tangent cone theorem for Hadamard classes
constructs them for members of a Hadamard class.

## Main results

* `Cslib.Placement.exists_commonSuppliers`.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 8][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Equation (7.1) and
  Section 7.4][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Metric Cslib.CAT0
open Cslib.ForMathlib.PiLp (dist_sq_eq_sum)

namespace Cslib.Placement

/-! ### The spread in a power -/

/-- Minkowski for three nonnegative terms: if `a ≤ b + c + e`, then `‖a‖₂ ≤ ‖b‖₂ + ‖c‖₂ + ‖e‖₂`. -/
private theorem sqrt_sum_sq_le {ι : Type*} [Fintype ι] (a b c e : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (h : ∀ i, a i ≤ b i + c i + e i) :
    √(∑ i, a i ^ 2) ≤ √(∑ i, b i ^ 2) + √(∑ i, c i ^ 2) + √(∑ i, e i ^ 2) := by
  have hnorm (x : ι → ℝ) : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ = √(∑ i, x i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have h1 : √(∑ i, a i ^ 2) ≤ √(∑ i, (b i + c i + e i) ^ 2) :=
    Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (ha i) (h i) 2)
  have h2 : (WithLp.toLp 2 (fun i => b i + c i + e i) : EuclideanSpace ℝ ι) =
      WithLp.toLp 2 b + WithLp.toLp 2 c + WithLp.toLp 2 e := rfl
  calc √(∑ i, a i ^ 2) ≤ √(∑ i, (b i + c i + e i) ^ 2) := h1
    _ = ‖(WithLp.toLp 2 b + WithLp.toLp 2 c + WithLp.toLp 2 e : EuclideanSpace ℝ ι)‖ := by
        rw [← h2, hnorm]
    _ ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ ι)‖ + ‖(WithLp.toLp 2 c : EuclideanSpace ℝ ι)‖ +
          ‖(WithLp.toLp 2 e : EuclideanSpace ℝ ι)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ = _ := by rw [hnorm, hnorm, hnorm]

/-- Moving a point `u` of an `ℓ²` power to `w` changes the `ℓ²` norm of the distances between its
coordinates by at most `2 √|ι| |uw|`. -/
private theorem sqrt_sum_dist_sq_le {X ι : Type*} [MetricSpace X] [Fintype ι]
    (u w : PiLp 2 fun _ : ι => X) :
    √(∑ g, ∑ g', dist (u g) (u g') ^ 2) ≤
      √(∑ g, ∑ g', dist (w g) (w g') ^ 2) + 2 * √(Fintype.card ι) * dist u w := by
  have h := sqrt_sum_sq_le (ι := ι × ι) (fun q => dist (u q.1) (u q.2))
    (fun q => dist (u q.1) (w q.1)) (fun q => dist (w q.1) (w q.2))
    (fun q => dist (w q.2) (u q.2)) (fun _ => dist_nonneg) (fun q => dist_triangle4 _ _ _ _)
  simp only [Fintype.sum_prod_type] at h
  have h1 : ∑ g : ι, ∑ _g' : ι, dist (u g) (w g) ^ 2 = Fintype.card ι * dist u w ^ 2 := by
    simp [dist_sq_eq_sum, Finset.mul_sum]
  have h2 : ∑ _g : ι, ∑ g' : ι, dist (w g') (u g') ^ 2 = Fintype.card ι * dist u w ^ 2 := by
    rw [Finset.sum_comm]
    simp [dist_sq_eq_sum, Finset.mul_sum, dist_comm]
  rw [h1, h2, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq dist_nonneg] at h
  linarith

/-- Translating the coordinates of an `ℓ²` power over a finite additive group is an isometry. -/
private theorem isometry_translate {X G : Type*} [MetricSpace X] [Fintype G] [AddGroup G] (a : G) :
    Isometry fun w : PiLp 2 (fun _ : G => X) =>
      (WithLp.toLp 2 fun g => w (g + a) : PiLp 2 fun _ : G => X) :=
  Isometry.of_dist_eq fun w w' => (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
    rw [dist_sq_eq_sum, dist_sq_eq_sum]
    exact Equiv.sum_comp (Equiv.addRight a) fun g => dist (w g) (w' g) ^ 2)

/-- Points of an `ℓ²` power whose coordinates are within `√c` are within `√(|G| c)`. -/
private theorem dist_le_sqrt_card_mul {X G : Type*} [MetricSpace X] [Fintype G]
    {u w : PiLp 2 fun _ : G => X} {c : ℝ} (h : ∀ g, dist (u g) (w g) ^ 2 ≤ c) :
    dist u w ≤ √(Fintype.card G * c) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_sum]
  simpa using Finset.sum_le_card_nsmul univ _ c fun g _ => h g

/-- The coordinate exchange (`Cslib.CAT0.expect_dist_sq_le_sum_expect_update`) for the arrays of
`J` digits, with resampling written as shifts: resampling digit `r` of `g` is shifting it by a
uniform site. -/
private theorem sum_mul_le_sum_shift {X : Type*} [MetricSpace X] [CompleteCAT0Space X] {J d : ℕ}
    [NeZero d] (w : (Fin J → Fin d) → X) :
    (∑ g, ∑ g', dist (w g) (w g') ^ 2) * d ≤ (Fintype.card (Fin J → Fin d) : ℝ) *
      ∑ r, ∑ i : Fin d, ∑ g, dist (w g) (w (g + Pi.single r i)) ^ 2 := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hupd (g : Fin J → Fin d) (r : Fin J) (i : Fin d) :
      Function.update g r (g r + i) = g + Pi.single r i := by
    rw [Pi.update_eq_sub_add_single, Pi.single_add]; abel
  have hres (r : Fin J) : ∑ g, ∑ a, dist (w g) (w (Function.update g r a)) ^ 2 =
      ∑ i : Fin d, ∑ g, dist (w g) (w (g + Pi.single r i)) ^ 2 :=
    (Finset.sum_congr rfl fun g _ => by
      rw [← Equiv.sum_comp (Equiv.addLeft (g r)) fun a =>
        dist (w g) (w (Function.update g r a)) ^ 2]
      simp only [Equiv.coe_addLeft, hupd]).trans Finset.sum_comm
  have h := expect_dist_sq_le_sum_expect_update w
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, Fintype.card_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hres] at h
  simp only [Fintype.card_fun, Fintype.card_fin]
  push_cast at h ⊢
  have hpos : ∀ k : ℕ, (0 : ℝ) < (d : ℝ) ^ k := fun k => pow_pos hd0 k
  rw [div_div, div_div, div_le_div_iff₀ (mul_pos (hpos J) (hpos J)) (mul_pos hd0 (hpos J))] at h
  refine le_of_mul_le_mul_left (a := (d : ℝ) ^ J) ?_ (by positivity)
  linarith

/-- **The spread near a spread point.** If the coordinates of `u` have `ℓ²` spread at least
`|G| (κ + 2 √c)` and `|wu| ≤ √(|G| c)`, the shifts of the digits by the sites move `w` by
`∑_{r,i} |w T_{r,i}(w)|² ≥ κ² |G| d`, by the coordinate exchange. -/
private theorem le_sum_dist_shift_sq {X : Type*} [MetricSpace X] [CompleteCAT0Space X] {J d : ℕ}
    [NeZero d] {κ c : ℝ} (hκ : 0 ≤ κ)
    {u w : PiLp 2 fun _ : Fin J → Fin d => X}
    (hu : Fintype.card (Fin J → Fin d) * (κ + 2 * √c) ≤ √(∑ g, ∑ g', dist (u g) (u g') ^ 2))
    (hw : dist w u ≤ √(Fintype.card (Fin J → Fin d) * c)) :
    κ ^ 2 * Fintype.card (Fin J → Fin d) * d ≤
      ∑ r, ∑ i : Fin d, dist w (WithLp.toLp 2 fun g => w (g + Pi.single r i)) ^ 2 := by
  set nG : ℝ := (Fintype.card (Fin J → Fin d) : ℝ) with hnG
  have hnG0 : 0 < nG := by rw [hnG]; exact_mod_cast Fintype.card_pos
  have h1 := sqrt_sum_dist_sq_le u w
  rw [← hnG, dist_comm] at h1
  have hw' : √nG * dist w u ≤ nG * √c := by
    rw [show nG * √c = √nG * √(nG * c) by
      rw [Real.sqrt_mul hnG0.le, ← mul_assoc, Real.mul_self_sqrt hnG0.le]]
    exact mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg nG)
  have h2 : (nG * κ) ^ 2 ≤ ∑ g, ∑ g', dist (w g) (w g') ^ 2 :=
    (Real.le_sqrt (mul_nonneg hnG0.le hκ)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).1 (by linarith)
  have h3 := sum_mul_le_sum_shift fun g => w g
  rw [← hnG] at h3
  simp only [dist_sq_eq_sum]
  refine le_of_mul_le_mul_left ?_ hnG0
  calc nG * (κ ^ 2 * nG * d) = (nG * κ) ^ 2 * d := by ring
    _ ≤ (∑ g, ∑ g', dist (w g) (w g') ^ 2) * d := by gcongr
    _ ≤ _ := h3

/-! ### Common suppliers -/

variable {X : Type*} [MetricSpace X] [CompleteCAT0Space X] {J d : ℕ} {D : Type*}

/-- **Common suppliers.** From a placement `z` of the arrays with the labels `D` and the reference
label `none`, in which changing the label moves a point by at most `√c_rep` and shifting a digit by
an element of the list of the label moves it by at most `√c_chp`, with spread
`√(∑_{g,g'} |z(g, none) z(g', none)|²) ≥ |G| (κ + 2 √c_rep)` and `√c_chp < κ / √J`, and tangent
cones of `X^G`: some cone has centered points `U_i` with
`∑ |U_i|² = d`, and suppliers `Z_f` with `|Z_f|² ≤ 4 c_rep` and `⟨U_i, Z_f⟩ ≥ β_i` whenever
`i ∈ S_f`, where `∑ β_i ≥ d (κ / √J - √c_chp) / 2`. -/
theorem exists_commonSuppliers [NeZero d] [NeZero J] (S : D → Finset (Fin d))
    (hcover : ∀ i, ∃ f, i ∈ S f) (z : (Fin J → Fin d) × Option D → X) {crep cchp κ : ℝ}
    (hzrep : ∀ g f, dist (z (g, some f)) (z (g, none)) ^ 2 ≤ crep)
    (hzchp : ∀ f, ∀ i ∈ S f, ∀ (g : Fin J → Fin d) (r : Fin J),
      dist (z (g, some f)) (z (g + Pi.single r i, some f)) ^ 2 ≤ cchp)
    (tc : ∀ o : PiLp 2 (fun _ : Fin J → Fin d => X), TangentCone _ o)
    (hspread : (Fintype.card (Fin J → Fin d) : ℝ) * (κ + 2 * √crep) ≤
      √(∑ g, ∑ g', dist (z (g, none)) (z (g', none)) ^ 2))
    (hgap : √cchp < κ / √J) :
    ∃ o, ∃ (U : Fin d → (tc o).C) (Z : D → (tc o).C) (β : Fin d → ℝ),
      (tc o).cone.Centered U ∧ ∑ i, dist (tc o).cone.tip (U i) ^ 2 = d ∧
      (∀ f, dist (tc o).cone.tip (Z f) ^ 2 ≤ 4 * crep) ∧
      (∀ f i, i ∈ S f → β i ≤ pairing (tc o).cone.tip (U i) (Z f)) ∧
      d * (κ / √J - √cchp) / 2 ≤ ∑ i, β i := by
  classical
  set nG : ℝ := (Fintype.card (Fin J → Fin d) : ℝ) with hnG
  have hnG0 : 0 < nG := by rw [hnG]; exact_mod_cast Fintype.card_pos
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hJ0 : (0 : ℝ) < J := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne J))
  have hcrep : 0 ≤ crep := by
    obtain ⟨f, -⟩ := hcover 0
    exact (sq_nonneg _).trans (hzrep 0 f)
  have hκ0 : 0 ≤ κ :=
    ((div_pos_iff_of_pos_right (Real.sqrt_pos.2 hJ0)).1
      ((Real.sqrt_nonneg cchp).trans_lt hgap)).le
  -- The points of the reports and the shifts.
  set pt : Option D → PiLp 2 (fun _ : (Fin J → Fin d) => X) :=
    fun o' => WithLp.toLp 2 fun g => z (g, o')
  set shift : Fin J → Fin d → PiLp 2 (fun _ : (Fin J → Fin d) => X) →
      PiLp 2 (fun _ : (Fin J → Fin d) => X) :=
    fun r i w => WithLp.toLp 2 fun g => w (g + Pi.single r i)
  have hT : ∀ r i, Isometry (shift r i) := fun r i => isometry_translate _
  set ρ := √(nG * crep) with hρ
  set s := √(nG * cchp) with hs
  -- Label changes put the report points in the ball, and digit moves in the cheap sets.
  have hrep (f : D) : dist (pt (some f)) (pt none) ≤ ρ :=
    dist_le_sqrt_card_mul fun g => hzrep g f
  have hcheap (f : D) (i : Fin d) (hi : i ∈ S f) (r : Fin J) :
      dist (pt (some f)) (shift r i (pt (some f))) ≤ s :=
    dist_le_sqrt_card_mul fun g => hzchp f i hi g r
  have hne (i : Fin d) : (cheapSet (pt none) ρ s shift i).Nonempty := by
    obtain ⟨f, hf⟩ := hcover i
    exact ⟨pt (some f), mem_cheapSet.2 ⟨hrep f, hcheap f i hf⟩⟩
  -- The spread of every point of the ball.
  have hspread' : ∀ w ∈ closedBall (pt none) ρ,
      (κ * √(nG / J)) ^ 2 * (Fintype.card (Fin J) * Fintype.card (Fin d)) ≤
        ∑ r, ∑ i, dist w (shift r i w) ^ 2 := by
    intro w hw
    calc _ = κ ^ 2 * nG * d := by
          rw [mul_pow, Real.sq_sqrt (div_nonneg hnG0.le hJ0.le), Fintype.card_fin, Fintype.card_fin]
          field_simp
      _ ≤ _ := le_sum_dist_shift_sq (u := pt none) (w := w) hκ0 hspread
          (mem_closedBall.1 hw)
  -- The center.
  obtain ⟨o, hoB, v, hvK, hbary, hproj, hσ⟩ := exists_cheapCenter (pt none) ρ s (κ * √(nG / J))
    shift hT hne hspread'
  simp only [Fintype.card_fin] at hσ
  set σ := √((∑ i, dist o (v i) ^ 2) / d) with hσdef
  have hks : κ * √(nG / J) - s = √nG * (κ / √J - √cchp) := by
    rw [hs, Real.sqrt_mul hnG0.le, Real.sqrt_div hnG0.le]
    field_simp
  have hσpos : 0 < σ := by
    have : 0 < κ * √(nG / J) - s := by
      rw [hks]; exact mul_pos (Real.sqrt_pos.2 hnG0) (by linarith)
    linarith
  have hsumσ : ∑ i, dist o (v i) ^ 2 = d * σ ^ 2 := by
    rw [hσdef, Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd0.le)]
    field_simp
  -- The tangent cone at the center.
  have hσinv : 0 ≤ σ⁻¹ := inv_nonneg.2 hσpos.le
  have hGinv : 0 ≤ (√nG)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  refine ⟨o, fun i => (tc o).cone.dilate σ⁻¹ ((tc o).log (v i)),
      fun f => (tc o).cone.dilate (√nG)⁻¹ ((tc o).log (pt (some f))),
    fun i => dist o (v i) ^ 2 / (σ * √nG), ?_, ?_, ?_, ?_, ?_⟩
  · -- Centered.
    intro y
    simp only [(tc o).cone.pairing_dilate_right hσinv, ← Finset.mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos hσinv ((tc o).centered v hbary y)
  · -- Unit mean square.
    simp only [(tc o).cone.dist_tip_dilate hσinv, mul_pow, (tc o).dist_tip_log, ← Finset.mul_sum,
      inv_pow, hsumσ]
    field_simp
  · -- Bounded suppliers.
    intro f
    rw [(tc o).cone.dist_tip_dilate hGinv, (tc o).dist_tip_log, mul_pow, inv_pow,
      Real.sq_sqrt hnG0.le, inv_mul_le_iff₀ hnG0]
    calc dist o (pt (some f)) ^ 2 ≤ (2 * ρ) ^ 2 := by
          gcongr
          linarith [dist_triangle o (pt none) (pt (some f)), mem_closedBall.1 hoB, hrep f,
            dist_comm (pt none) (pt (some f))]
      _ = nG * (4 * crep) := by rw [mul_pow, hρ, Real.sq_sqrt (mul_nonneg hnG0.le hcrep)]; ring
  · -- Every incidence.
    intro f i hi
    rw [(tc o).cone.pairing_dilate_left hσinv, (tc o).cone.pairing_dilate_right hGinv]
    have hpr := hproj i _ (mem_cheapSet.2 ⟨hrep f, hcheap f i hi⟩)
    have hpair : dist o (v i) ^ 2 ≤
        pairing (tc o).cone.tip ((tc o).log (v i)) ((tc o).log (pt (some f))) :=
      le_trans (by rw [pairing]; linarith) ((tc o).pairing_le_pairing_log _ _)
    calc dist o (v i) ^ 2 / (σ * √nG) = σ⁻¹ * ((√nG)⁻¹ * dist o (v i) ^ 2) := by field_simp
      _ ≤ _ := by gcongr
  · -- The sum of the `β_i`.
    rw [← Finset.sum_div, hsumσ, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h2 : √nG * (κ / √J - √cchp) ≤ 2 * σ := by rw [← hks]; exact hσ
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ d * σ)]

end Cslib.Placement
