/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import CslibFrontier.Foundations.Analysis.Convex.OneSidedDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Diminishing increments of the threshold rank

Adjoining a supplier `u` gains at most as much rank on the larger list as on the smaller
one. For `L ⊆ L'` this gives `r(L' ∪ u) - r(L') ≤ r(L ∪ u) - r(L)`
(`Cslib.SubspaceExpr.SupplierValue.rank_submod_one`) [OpenAI2026HamiltonianPermanent,
Lemma 9.1].

Shortening `u` towards the root preserves the added rank by dilation invariance.
Lowering the ordinary biases by `x` and the bias of `u` by `z` gives a convex function
`F(x, z)` whose diagonal derivative is the negated rank. Sublinearity of one-sided
directional derivatives bounds the rank between the bias derivatives
of `u` and the derivative in the other biases. As the shortened supplier approaches the root it
becomes redundant, so the latter derivatives converge to the negated rank of the list without
`u`, at biases where the rooted value is differentiable. Raising the bias of `u` amounts to adding
a supplier, so its bias derivative decreases under enlargement of the list by the diminishing
increments of the value. The kinks of the convex functions involved are countable, so these
differentiability conditions hold after lowering the biases by small generic amounts, and right
continuity of the rank in the biases removes the perturbation.

## Main results

* `Cslib.SubspaceExpr.SupplierValue.rank_submod_one`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 9.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Filter Topology Module
open Cslib.ForMathlib.ConvexOn (countable_kinks rightDeriv_le_add_of_le rightDeriv_le_of_slope_le
  tendsto_rightDeriv_of_tendsto)

namespace Cslib.SubspaceExpr

universe u v

variable {K : Type*} [Field K]

namespace SupplierValue

variable {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y}
    (V : SupplierValue.{u, v, _, _} K C)
variable {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {σ : Type v} [Fintype σ]

/-! ### One-sided derivatives along shifted arguments -/

open scoped Pointwise

private theorem translate_Ioi (x : ℝ) : x +ᵥ Ioi (0 : ℝ) = Ioi x := by
  change (fun y => x + y) '' Ioi 0 = _
  simp

private theorem translate_Iio (x : ℝ) : x +ᵥ Iio (0 : ℝ) = Iio x := by
  change (fun y => x + y) '' Iio 0 = _
  simp

/-! ### Lowered values -/

variable (A : σ → Submodule K E) (lab : σ → Y × ℝ)

/-- `x ↦ λ_{L - x}(0)`: the rooted value after lowering every ordinary bias by `x`. -/
private noncomputable def lowVal (x : ℝ) : ℝ := V.rootVal A (lower lab x) 0

private theorem lowVal_eq (x : ℝ) : V.lowVal A lab x = V.rootVal A lab x - x * finrank K E := by
  have := V.rootVal_add A lab 0 x
  rw [zero_add] at this
  rw [lowVal]
  linarith

private theorem hasDerivWithinAt_lowVal (x : ℝ) (D : Set ℝ) (r : ℝ)
    (h : HasDerivWithinAt (V.rootVal A lab) r D x) :
    HasDerivWithinAt (V.lowVal A lab) (r - finrank K E) D x := by
  rw [funext (V.lowVal_eq A lab)]
  convert h.sub ((hasDerivWithinAt_id x D).mul_const (finrank K E : ℝ)) using 1
  · funext y
    simp
  · ring

/-- **The rank is the negated derivative of the lowered value.** -/
private theorem rank_eq_neg_rightDeriv_lowVal :
    V.rank A lab = -derivWithin (V.lowVal A lab) (Ioi 0) 0 := by
  have hr := (V.convexOn_rootVal A lab).hasDerivWithinAt_rightDeriv_of_mem_interior
    (x := 0) (by simp)
  rw [(V.hasDerivWithinAt_lowVal A lab 0 _ _ hr).derivWithin (uniqueDiffWithinAt_Ioi 0), rank]
  ring

private theorem lowVal_diff (h : derivWithin (V.rootVal A lab) (Iio 0) 0 =
    derivWithin (V.rootVal A lab) (Ioi 0) 0) :
    derivWithin (V.lowVal A lab) (Iio 0) 0 = derivWithin (V.lowVal A lab) (Ioi 0) 0 := by
  have hl := (V.convexOn_rootVal A lab).hasDerivWithinAt_leftDeriv_of_mem_interior
    (x := 0) (by simp)
  have hr := (V.convexOn_rootVal A lab).hasDerivWithinAt_rightDeriv_of_mem_interior
    (x := 0) (by simp)
  rw [(V.hasDerivWithinAt_lowVal A lab 0 _ _ hl).derivWithin (uniqueDiffWithinAt_Iio 0),
    (V.hasDerivWithinAt_lowVal A lab 0 _ _ hr).derivWithin (uniqueDiffWithinAt_Ioi 0), h]

/-! ### Two lowered biases -/

section

variable (W : Submodule K E) (y' : Y) (τ₀ : ℝ)

/-- `F(x, z)`: the rooted value of `L ∪ (W, y', τ₀)` at root bias `0` after lowering the ordinary
biases of `L` by `x` and the bias of the added supplier by `z`. -/
private noncomputable def twoVal (x z : ℝ) : ℝ :=
  V.rootVal (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim (lower lab x) fun _ => (y', τ₀ - z)) 0

/-- The rooted value of `L ∪ (W, y', τ)` as a function of the bias `τ`. -/
private noncomputable def psi (τ : ℝ) : ℝ :=
  V.rootVal (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y', τ)) 0

private theorem convexOn_twoVal_line (x₀ z₀ a b : ℝ) :
    ConvexOn ℝ univ fun t => V.twoVal A lab W y' τ₀ (x₀ + t * a) (z₀ + t * b) :=
  V.convexOn_val_affine _ (iSup_root _) _
    (Sum.elim (Sum.elim (fun s => (lab s).1) fun _ => y') fun _ => C.tip)
    (Sum.elim (Sum.elim (fun s => (lab s).2 - x₀) fun _ => τ₀ - z₀) fun _ => 0)
    (Sum.elim (Sum.elim (fun _ => -a) fun _ => -b) fun _ => 0) fun t i => by
      rcases i with (i | i) | i
      · simp only [Sum.elim_inl, lower]
        ext <;> simp only
        ring
      · simp only [Sum.elim_inl, Sum.elim_inr]
        ext <;> simp only
        ring
      · simp

private theorem twoVal_mid {x z x₁ z₁ x₂ z₂ : ℝ} (hx : x = (x₁ + x₂) / 2) (hz : z = (z₁ + z₂) / 2) :
    V.twoVal A lab W y' τ₀ x z ≤
      (V.twoVal A lab W y' τ₀ x₁ z₁ + V.twoVal A lab W y' τ₀ x₂ z₂) / 2 := by
  have h := (V.convexOn_twoVal_line A lab W y' τ₀ x₁ z₁ (x₂ - x₁) (z₂ - z₁)).2
    (mem_univ 0) (mem_univ 1) (half_pos zero_lt_one).le (half_pos zero_lt_one).le
    (add_halves _)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_mul, add_zero, one_mul,
    add_sub_cancel] at h
  rw [show x₁ + 1 / 2 * (x₂ - x₁) = x by linarith,
    show z₁ + 1 / 2 * (z₂ - z₁) = z by linarith] at h
  linarith

private theorem convexOn_psi : ConvexOn ℝ univ (V.psi A lab W y') :=
  V.convexOn_val_affine _ (iSup_root _) _
    (Sum.elim (Sum.elim (fun s => (lab s).1) fun _ => y') fun _ => C.tip)
    (Sum.elim (Sum.elim (fun s => (lab s).2) fun _ => 0) fun _ => 0)
    (Sum.elim (Sum.elim (fun _ => 0) fun _ => 1) fun _ => 0) fun t i => by
      rcases i with (i | i) | i <;> simp

private theorem lowVal_eq_twoVal : V.lowVal (Sum.elim A fun _ : PUnit.{v+1} => W)
    (Sum.elim lab fun _ => (y', τ₀)) = fun x => V.twoVal A lab W y' τ₀ x x := by
  funext x
  rw [lowVal, twoVal]
  congr 1
  funext i
  rcases i with i | i <;> rfl

private theorem twoVal_zero_left (z : ℝ) :
    V.twoVal A lab W y' τ₀ 0 z = V.psi A lab W y' (τ₀ - z) := by
  rw [twoVal, psi]
  congr 1
  funext i
  rcases i with i | i
  · simp [lower]
  · rfl

/-- **The rank of `L ∪ u` between the bias derivatives of `u`**, by the sublinearity of one-sided
directional derivatives of `F`. -/
private theorem rank_bounds :
    derivWithin (V.psi A lab W y') (Iio τ₀) τ₀ -
        derivWithin (fun x => V.twoVal A lab W y' τ₀ x 0) (Ioi 0) 0 ≤
      V.rank (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y', τ₀)) ∧
    V.rank (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y', τ₀)) ≤
      derivWithin (V.psi A lab W y') (Ioi τ₀) τ₀ -
        derivWithin (fun x => V.twoVal A lab W y' τ₀ x 0) (Ioi 0) 0 := by
  have hφ : ConvexOn ℝ univ fun x => V.twoVal A lab W y' τ₀ x x := by
    simpa using V.convexOn_twoVal_line A lab W y' τ₀ 0 0 1 1
  have hα : ConvexOn ℝ univ fun x => V.twoVal A lab W y' τ₀ x 0 := by
    simpa using V.convexOn_twoVal_line A lab W y' τ₀ 0 0 1 0
  have hβ : ConvexOn ℝ univ fun z => V.twoVal A lab W y' τ₀ 0 z := by
    simpa using V.convexOn_twoVal_line A lab W y' τ₀ 0 0 0 1
  have hγ : ConvexOn ℝ univ fun z => V.twoVal A lab W y' τ₀ 0 (-z) := by
    simpa using V.convexOn_twoVal_line A lab W y' τ₀ 0 0 0 (-1)
  have hrank : V.rank (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y', τ₀)) =
      -derivWithin (fun x => V.twoVal A lab W y' τ₀ x x) (Ioi 0) 0 := by
    rw [rank_eq_neg_rightDeriv_lowVal, lowVal_eq_twoVal]
  have hβd : derivWithin (fun z => V.twoVal A lab W y' τ₀ 0 z) (Ioi 0) 0 =
      -derivWithin (V.psi A lab W y') (Iio τ₀) τ₀ := by
    simp [twoVal_zero_left, derivWithin_comp_const_sub, translate_Iio]
  have hγd : derivWithin (fun z => V.twoVal A lab W y' τ₀ 0 (-z)) (Ioi 0) 0 =
      derivWithin (V.psi A lab W y') (Ioi τ₀) τ₀ := by
    simp [twoVal_zero_left, derivWithin_comp_const_add, translate_Ioi]
  have h2 := rightDeriv_le_add_of_le hφ hα hβ fun t _ => by
    have := V.twoVal_mid A lab W y' τ₀ (x := t) (z := t) (x₁ := 2 * t) (z₁ := 0) (x₂ := 0)
      (z₂ := 2 * t) (by ring) (by ring)
    linarith
  have h1 := rightDeriv_le_add_of_le hα hφ hγ fun t _ => by
    have := V.twoVal_mid A lab W y' τ₀ (x := t) (z := 0) (x₁ := 2 * t) (z₁ := 2 * t) (x₂ := 0)
      (z₂ := -(2 * t)) (by ring) (by ring)
    simp only [neg_zero] at *
    linarith
  rw [hrank]
  constructor <;> linarith

/-- Raising the bias of the added supplier from `τ` to `τ + h` amounts to adding
`(W, y', τ + h)`. -/
private theorem val_psi_add (τ : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    V.val (Sum.elim (Sum.elim (Sum.elim A fun _ : PUnit.{v+1} => W) fun _ : PUnit.{v+1} => ⊤)
      fun _ : PUnit.{v+1} => W) (Sum.elim (Sum.elim (Sum.elim lab fun _ => (y', τ))
        fun _ => (C.tip, 0)) fun _ => (y', τ + h)) = V.psi A lab W y' (τ + h) := by
  rw [psi, rootVal]
  have hred := V.val_add_redundant
    (Sum.elim (Sum.elim A fun _ : PUnit.{v+1} => W) fun _ : PUnit.{v+1} => ⊤)
    (Sum.elim (Sum.elim lab fun _ => (y', τ + h)) fun _ => (C.tip, 0)) (iSup_root _) W y'
    (θ := τ) (θ' := τ + h) (by linarith) (by
      rw [labSum_sumElim, labSum_sumElim, labSum_unit_self]
      exact le_sup_of_le_left le_sup_right)
  rw [← hred]
  refine V.val_congr _ _ _ _ fun ℓ => ?_
  simp only [labSum_sumElim]
  ac_rfl

/-- **The bias derivative of the added supplier decreases under enlargement of the list**, by
the diminishing increments of the value. -/
private theorem rightDeriv_psi_le {σ' : Type v} [Fintype σ'] (A' : σ' → Submodule K E)
    (lab' : σ' → Y × ℝ) (hLL' : ∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) (τ : ℝ) :
    derivWithin (V.psi A' lab' W y') (Ioi τ) τ ≤ derivWithin (V.psi A lab W y') (Ioi τ) τ := by
  refine rightDeriv_le_of_slope_le (V.convexOn_psi A' lab' W y') (V.convexOn_psi A lab W y') τ
    fun t ht => ?_
  rw [← V.val_psi_add A lab W y' τ ht.le, ← V.val_psi_add A' lab' W y' τ ht.le, psi, psi,
    rootVal, rootVal]
  refine V.val_submod _ _ _ _ _ _ (iSup_root _) fun ℓ => ?_
  simp only [labSum_sumElim]
  exact sup_le_sup_right (sup_le_sup_right (hLL' ℓ) _) _

/-- The shortening parameter `1 / (k + 1)`. -/
private noncomputable def tk (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

private theorem tk_pos (k : ℕ) : 0 < tk k := by unfold tk; positivity

private theorem tendsto_tk : Tendsto tk atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- **As the added supplier shortens to the root, the lowered values converge** to those of `L`. -/
private theorem tendsto_twoVal (y : Y) (θ x : ℝ) :
    Tendsto (fun k => V.twoVal A lab W (C.dil (tk k) y) (tk k * θ) x 0) atTop
      (𝓝 (V.lowVal A lab x)) := by
  have hlim : V.lowVal A lab x = V.val (Sum.elim (Sum.elim A fun _ : PUnit.{v+1} => W)
      fun _ : PUnit.{v+1} => (⊤ : Submodule K E)) (Sum.elim (Sum.elim (lower lab x)
        fun _ => (C.tip, 0)) fun _ => (C.tip, 0)) := by
    rw [lowVal, rootVal, val_swap]
    exact (V.val_add_redundant _ _ (iSup_root A) W C.tip le_rfl (by
      rw [labSum_sumElim, labSum_unit_self]; exact le_sup_of_le_right le_top)).symm
  rw [hlim]
  refine ((V.continuous_val _ (iSup_root _)).tendsto _).comp (tendsto_pi_nhds.mpr fun i => ?_)
  rcases i with (i | i) | i
  · exact tendsto_const_nhds
  · simp only [Sum.elim_inl, Sum.elim_inr, sub_zero]
    refine Tendsto.prodMk_nhds ?_ ?_
    · have := ((C.continuous_dil y).tendsto 0).comp tendsto_tk
      rwa [C.dil_zero] at this
    · simpa using tendsto_tk.mul_const θ
  · exact tendsto_const_nhds

private theorem rank_shorten_unit (y : Y) (θ : ℝ) {t : ℝ} (ht0 : 0 < t) :
    V.rank (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (C.dil t y, t * θ)) =
      V.rank (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y, θ)) := by
  classical
  have := V.rank_shorten_eq (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y, θ))
    (Sum.inr PUnit.unit) ht0
  rw [← this]
  congr 1
  funext i
  rcases i with i | i
  · rw [Function.update_of_ne (by simp)]
    rfl
  · rw [Function.update_self]
    rfl

/-- Diminishing increments at biases where the relevant convex functions are differentiable. -/
private theorem rank_submod_good {σ' : Type v} [Fintype σ']
    (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ)
    (hLL' : ∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) (y : Y) (θ : ℝ)
    (h1 : derivWithin (V.rootVal A lab) (Iio 0) 0 = derivWithin (V.rootVal A lab) (Ioi 0) 0)
    (h2 : derivWithin (V.rootVal A' lab') (Iio 0) 0 = derivWithin (V.rootVal A' lab') (Ioi 0) 0)
    (h3 : ∀ k, derivWithin (V.psi A lab W (C.dil (tk k) y)) (Iio (tk k * θ)) (tk k * θ) =
      derivWithin (V.psi A lab W (C.dil (tk k) y)) (Ioi (tk k * θ)) (tk k * θ)) :
    V.rank (Sum.elim A' fun _ : PUnit.{v+1} => W) (Sum.elim lab' fun _ => (y, θ)) - V.rank A' lab' ≤
      V.rank (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y, θ)) -
        V.rank A lab := by
  set R := V.rank (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y, θ))
  set a : ℕ → ℝ := fun k =>
    derivWithin (fun x => V.twoVal A lab W (C.dil (tk k) y) (tk k * θ) x 0) (Ioi 0) 0
  set a' : ℕ → ℝ := fun k =>
    derivWithin (fun x => V.twoVal A' lab' W (C.dil (tk k) y) (tk k * θ) x 0) (Ioi 0) 0
  have hk : ∀ k, V.rank (Sum.elim A' fun _ : PUnit.{v+1} => W) (Sum.elim lab' fun _ => (y, θ)) -
      V.rank A' lab' ≤ R + a k - a' k - V.rank A' lab' := fun k => by
    have hL := (V.rank_bounds A lab W (C.dil (tk k) y) (tk k * θ)).1
    have hL' := (V.rank_bounds A' lab' W (C.dil (tk k) y) (tk k * θ)).2
    rw [V.rank_shorten_unit A lab W y θ (tk_pos k)] at hL
    rw [V.rank_shorten_unit A' lab' W y θ (tk_pos k)] at hL'
    have hdi := V.rightDeriv_psi_le A lab W (C.dil (tk k) y) A' lab' hLL' (tk k * θ)
    rw [← h3 k] at hdi
    simp only [a, a', R]
    linarith
  have hconv : ∀ {σ₀ : Type v} [Fintype σ₀] (A₀ : σ₀ → Submodule K E) (lab₀ : σ₀ → Y × ℝ),
      derivWithin (V.rootVal A₀ lab₀) (Iio 0) 0 = derivWithin (V.rootVal A₀ lab₀) (Ioi 0) 0 →
      Tendsto (fun k => derivWithin (fun x => V.twoVal A₀ lab₀ W (C.dil (tk k) y) (tk k * θ) x 0)
        (Ioi 0) 0) atTop (𝓝 (-V.rank A₀ lab₀)) := fun A₀ lab₀ hd => by
    rw [rank_eq_neg_rightDeriv_lowVal, neg_neg]
    refine tendsto_rightDeriv_of_tendsto (fun k => ?_)
      (fun x => V.tendsto_twoVal A₀ lab₀ W y θ x) (V.lowVal_diff A₀ lab₀ hd)
    simpa using V.convexOn_twoVal_line A₀ lab₀ W (C.dil (tk k) y) (tk k * θ) 0 0 1 0
  have hlim : Tendsto (fun k => R + a k - a' k - V.rank A' lab') atTop
      (𝓝 (R + -V.rank A lab - -V.rank A' lab' - V.rank A' lab')) :=
    (((tendsto_const_nhds.add (hconv A lab h1)).sub (hconv A' lab' h2)).sub tendsto_const_nhds)
  have := ge_of_tendsto' hlim hk
  linarith

end

omit [Fintype σ] [TopologicalSpace Y] [FiniteDimensional K E] in
private theorem labSum_lower (c : ℝ) (y₀ : Y) (b : ℝ) :
    labSum A (lower lab c) (y₀, b) = labSum A lab (y₀, b + c) := by
  simp only [labSum, lower]
  refine iSup_congr fun s => iSup_congr_Prop ?_ fun _ => rfl
  simp only [Prod.ext_iff, sub_eq_iff_eq_add]

private theorem rootVal_lower_fun (c : ℝ) :
    V.rootVal A (lower lab c) = fun s => V.rootVal A lab (s + c) - c * finrank K E :=
  funext fun s => by rw [V.rootVal_add]; ring

/-- Differentiability of the rooted value moves with the biases. -/
private theorem rootVal_lower_diff {c : ℝ}
    (h : ¬ derivWithin (V.rootVal A lab) (Iio c) c < derivWithin (V.rootVal A lab) (Ioi c) c) :
    derivWithin (V.rootVal A (lower lab c)) (Iio 0) 0 =
      derivWithin (V.rootVal A (lower lab c)) (Ioi 0) 0 := by
  simpa [rootVal_lower_fun, derivWithin_comp_add_const, translate_Ioi, translate_Iio] using
    le_antisymm ((V.convexOn_rootVal A lab).leftDeriv_le_rightDeriv_of_mem_interior
    (by simp)) (not_lt.mp h)

private theorem exists_rank_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ c, 0 < c → c < δ → V.rank A lab - ε < V.rank A (lower lab c) := by
  have ht := V.tendsto_rank_lower A lab 0
  rw [show lower lab 0 = lab by ext <;> simp [lower]] at ht
  obtain ⟨δ, hδ, hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht (Ioi_mem_nhds (sub_lt_self _ hε)))
  exact ⟨δ, hδ, fun c hc hcd => hh ⟨hc, hcd⟩⟩

/-- Adjoining a supplier `(W, y, θ)` gains at most as much threshold rank on the larger
list as on the smaller one [OpenAI2026HamiltonianPermanent, Lemma 9.1]. -/
theorem rank_submod_one {σ' : Type v} [Fintype σ'] (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ)
    (hLL' : ∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) (W : Submodule K E) (y : Y) (θ : ℝ) :
    V.rank (Sum.elim A' fun _ : PUnit.{v+1} => W) (Sum.elim lab' fun _ => (y, θ)) - V.rank A' lab' ≤
      V.rank (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y, θ)) -
        V.rank A lab := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨δ₁, hδ₁, hM⟩ := V.exists_rank_lower (Sum.elim A' fun _ : PUnit.{v+1} => W)
    (Sum.elim lab' fun _ => (y, θ)) (half_pos hε)
  obtain ⟨δ₂, hδ₂, hL⟩ := V.exists_rank_lower A lab (half_pos hε)
  have hN := (countable_kinks (V.convexOn_rootVal A lab)).union
    (countable_kinks (V.convexOn_rootVal A' lab'))
  obtain ⟨c, hcN, hc⟩ := (hN.dense_compl ℝ).exists_between (lt_min hδ₁ hδ₂)
  have hN₂ : (⋃ k : ℕ, (fun d => tk k * (θ - d)) ⁻¹'
      {τ | derivWithin (V.psi A (lower lab c) W (C.dil (tk k) y)) (Iio τ) τ <
        derivWithin (V.psi A (lower lab c) W (C.dil (tk k) y)) (Ioi τ) τ}).Countable :=
    Set.countable_iUnion fun k => (countable_kinks (V.convexOn_psi _ _ W _)).preimage
      fun d d' hdd' => by
        have := (tk_pos k).ne'
        have := mul_left_cancel₀ this hdd'
        linarith
  obtain ⟨d, hdN, hd⟩ := (hN₂.dense_compl ℝ).exists_between (lt_min hδ₁ hδ₂)
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hcN
  simp only [mem_compl_iff, mem_iUnion, mem_preimage, mem_ofPred_eq, not_exists] at hdN
  have hgood := V.rank_submod_good A (lower lab c) W A' (lower lab' c)
    (fun ℓ => by rw [← Prod.mk.eta (p := ℓ), labSum_lower, labSum_lower]; exact hLL' _)
    y (θ - d) (V.rootVal_lower_diff A lab hcN.1) (V.rootVal_lower_diff A' lab' hcN.2)
    fun k => le_antisymm
      ((V.convexOn_psi _ _ W _).leftDeriv_le_rightDeriv_of_mem_interior (by simp))
      (not_lt.mp (hdN k))
  have hm := hM (max c d) (lt_max_of_lt_left hc.1)
    (max_lt (hc.2.trans_le (min_le_left _ _)) (hd.2.trans_le (min_le_left _ _)))
  have h1 : V.rank (Sum.elim A' fun _ : PUnit.{v+1} => W) (lower (Sum.elim lab' fun _ => (y, θ))
      (max c d)) ≤ V.rank (Sum.elim A' fun _ : PUnit.{v+1} => W)
        (Sum.elim (lower lab' c) fun _ => (y, θ - d)) :=
    V.rank_mono_bias _ _ _ fun i => by
      rcases i with i | i
      · exact ⟨rfl, by simp only [lower, Sum.elim_inl]; linarith [le_max_left c d]⟩
      · exact ⟨rfl, by simp only [lower, Sum.elim_inr]; linarith [le_max_right c d]⟩
  have h2 : V.rank A' (lower lab' c) ≤ V.rank A' lab' :=
    V.rank_mono_bias _ _ _ fun i => ⟨rfl, by simp only [lower]; linarith [hc.1]⟩
  have h3 : V.rank (Sum.elim A fun _ : PUnit.{v+1} => W)
        (Sum.elim (lower lab c) fun _ => (y, θ - d)) ≤
      V.rank (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y, θ)) :=
    V.rank_mono_bias _ _ _ fun i => by
      rcases i with i | i
      · exact ⟨rfl, by simp only [lower, Sum.elim_inl]; linarith [hc.1]⟩
      · exact ⟨rfl, by simp only [Sum.elim_inr]; linarith [hd.1]⟩
  have h4 := hL c hc.1 (hc.2.trans_le (min_le_right _ _))
  linarith

end SupplierValue

end Cslib.SubspaceExpr
