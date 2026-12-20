/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import CslibFrontier.Foundations.Analysis.Convex.OneSidedDeriv
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Supplier values and threshold ranks

The threshold rank estimates below are conditional on the supplier laws of
[OpenAI2026HamiltonianPermanent, Section 9.1]. A supplier is a subspace of a
finite-dimensional space `E` with a site and a real bias. `SiteCone` records a tip,
dilations for all real scalars and interpolation with prescribed values on the
diagonal and along rays from the tip.

`SupplierValue.val` accepts any finite list. Isomorphism invariance and agreement under
equal labelwise sums (`labSum`) also apply to nonspanning lists. The remaining laws
describe continuity, scaling, convexity, bias changes and diminishing increments on spanning lists.
The rank estimates do not need a direct-sum law. A concrete model on any site cone takes
the greatest bias among nonzero suppliers times the ambient dimension, or zero for an
empty support. This model need not be additive across spaces.

Adjoining the *root supplier* `(E, 0, s)` gives the convex function `s ↦ λ_L(s)`
(`Cslib.SubspaceExpr.SupplierValue.rootVal`); the *threshold rank* of `L` is
`r_E(L) = dim E - λ'_{L,+}(0)` (`Cslib.SubspaceExpr.SupplierValue.rank`), [Equation (9.1)]. It lies
in `[0, dim E]` and is monotone under adding suppliers and enlarging their subspaces
(`Cslib.SubspaceExpr.SupplierValue.rank_mono`), parts of [OpenAI2026HamiltonianPermanent,
Lemma 9.1].

## Main definitions

* `Cslib.SubspaceExpr.SiteCone`, `Cslib.SubspaceExpr.labSum`,
  `Cslib.SubspaceExpr.SupplierValue`.
* `Cslib.SubspaceExpr.SupplierValue.rootVal`, `Cslib.SubspaceExpr.SupplierValue.rank`.

## Main results

* `SupplierValue.convexOn_val_affine` gives convexity along affine changes in the biases.
* `SupplierValue.rank_nonneg` and `SupplierValue.rank_le` bound the threshold rank.
* `SupplierValue.rank_mono` and `SupplierValue.rank_map` give monotonicity and invariance.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 9.1 and
  Lemma 9.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Set Filter Topology Module
open Cslib.ForMathlib.ConvexOn (rightDeriv_le_of_slope_le)

namespace Cslib.SubspaceExpr

universe u v

/-- Site data with real dilations and interpolation along rays from the tip. -/
structure SiteCone (Y : Type*) [TopologicalSpace Y] where
  /-- The tip. -/
  tip : Y
  /-- Dilation `c • y`. -/
  dil : ℝ → Y → Y
  dil_one : ∀ y, dil 1 y = y
  dil_zero : ∀ y, dil 0 y = tip
  dil_mul : ∀ c c' y, dil c (dil c' y) = dil (c * c') y
  continuous_dil : ∀ y, Continuous fun c => dil c y
  /-- Interpolation, constrained on the diagonal and for the first site equal to the tip. -/
  geo : Y → Y → ℝ → Y
  geo_self : ∀ y t, geo y y t = y
  geo_tip : ∀ y t, geo tip y t = dil t y

/-- Dilation fixes the tip since the tip is the image of every site at scale zero. -/
theorem SiteCone.dil_tip {Y : Type*} [TopologicalSpace Y] (C : SiteCone Y) (c : ℝ) :
    C.dil c C.tip = C.tip := by
  rw [← C.dil_zero C.tip, C.dil_mul, mul_zero]

variable {K : Type*} [Field K]

/-- The subspace supplied at the label `ℓ`: the sum of the suppliers with that label. -/
@[expose] def labSum {E σ Λ : Type*} [AddCommGroup E] [Module K E] (A : σ → Submodule K E)
    (lab : σ → Λ) (ℓ : Λ) : Submodule K E :=
  ⨆ (s) (_ : lab s = ℓ), A s

/-- Grouping the suppliers by label commutes with linear images. -/
theorem labSum_map {E E' σ Λ : Type*} [AddCommGroup E] [Module K E]
    [AddCommGroup E'] [Module K E']
    (f : E →ₗ[K] E') (A : σ → Submodule K E) (lab : σ → Λ) (ℓ : Λ) :
    labSum (fun s => (A s).map f) lab ℓ = (labSum A lab ℓ).map f := by
  simp only [labSum, Submodule.map_iSup]

section labSum

variable {E σ τ Λ : Type*} [AddCommGroup E] [Module K E]

theorem labSum_sumElim (A : σ → Submodule K E) (A' : τ → Submodule K E) (lab : σ → Λ)
    (lab' : τ → Λ) (ℓ : Λ) :
    labSum (Sum.elim A A') (Sum.elim lab lab') ℓ = labSum A lab ℓ ⊔ labSum A' lab' ℓ := by
  simp only [labSum, iSup_sum, Sum.elim_inl, Sum.elim_inr]

theorem labSum_unit_self (V : Submodule K E) (ℓ : Λ) :
    labSum (fun _ : PUnit.{v+1} => V) (fun _ => ℓ) ℓ = V := by
  simp [labSum]

theorem labSum_unit_of_ne (V : Submodule K E) {ℓ₀ ℓ : Λ} (h : ℓ₀ ≠ ℓ) :
    labSum (fun _ : PUnit.{v+1} => V) (fun _ => ℓ₀) ℓ = ⊥ := by
  simp [labSum, h]

theorem le_labSum (A : σ → Submodule K E) (lab : σ → Λ) (s : σ) : A s ≤ labSum A lab (lab s) :=
  le_iSup₂_of_le s rfl le_rfl

theorem iSup_labSum (A : σ → Submodule K E) (lab : σ → Λ) : ⨆ ℓ, labSum A lab ℓ = ⨆ s, A s :=
  le_antisymm (iSup_le fun _ => iSup₂_le fun s _ => le_iSup A s)
    (iSup_le fun s => le_iSup_of_le (lab s) (le_labSum A lab s))

end labSum

/-- The supplier laws used for the rank bounds in Section 9.1 of
[OpenAI2026HamiltonianPermanent]. No direct-sum hypothesis is needed here. -/
structure SupplierValue (K : Type*) [Field K] {Y : Type*} [TopologicalSpace Y]
    (C : SiteCone Y) where
  /-- The value of a list of suppliers `A` with labels `lab`. -/
  val : ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {σ : Type v} [Fintype σ], (σ → Submodule K E) → (σ → Y × ℝ) → ℝ
  /-- Isomorphisms of `E` preserve value. -/
  val_map : ∀ {E E' : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup E'] [Module K E'] [FiniteDimensional K E'] {σ : Type v}
    [Fintype σ] (φ : E ≃ₗ[K] E')
    (A : σ → Submodule K E) (lab : σ → Y × ℝ),
      val (fun s => (A s).map φ.toLinearMap) lab = val A lab
  /-- Merging: the value depends only on the subspace supplied at each label. -/
  val_congr : ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ σ' : Type v}
    [Fintype σ] [Fintype σ'] (A : σ → Submodule K E) (lab : σ → Y × ℝ) (A' : σ' → Submodule K E)
    (lab' : σ' → Y × ℝ), (∀ ℓ, labSum A lab ℓ = labSum A' lab' ℓ) → val A lab = val A' lab'
  /-- Continuity in the labels. -/
  continuous_val : ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type v}
    [Fintype σ] (A : σ → Submodule K E), ⨆ s, A s = ⊤ → Continuous fun lab => val A lab
  /-- Positive homogeneity under common dilation of the labels. -/
  val_dilate : ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type v}
    [Fintype σ] (A : σ → Submodule K E) (lab : σ → Y × ℝ), ⨆ s, A s = ⊤ → ∀ c : ℝ, 0 < c →
      val A (fun s => (C.dil c (lab s).1, c * (lab s).2)) = c * val A lab
  /-- Convexity under simultaneous geodesic interpolation of sites and linear interpolation of
  biases. -/
  val_convex : ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type v}
    [Fintype σ] (A : σ → Submodule K E) (lab₀ lab₁ : σ → Y × ℝ), ⨆ s, A s = ⊤ → ∀ t : ℝ,
      0 ≤ t → t ≤ 1 →
      val A (fun s => (C.geo (lab₀ s).1 (lab₁ s).1 t, (1 - t) * (lab₀ s).2 + t * (lab₁ s).2)) ≤
        (1 - t) * val A lab₀ + t * val A lab₁
  /-- Increasing a bias can only increase value. -/
  val_mono_bias : ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type v}
    [Fintype σ] (A : σ → Submodule K E) (lab lab' : σ → Y × ℝ), ⨆ s, A s = ⊤ →
      (∀ s, (lab s).1 = (lab' s).1 ∧ (lab s).2 ≤ (lab' s).2) → val A lab ≤ val A lab'
  /-- Shifting every bias by `t` adds `t dim E`. -/
  val_shift : ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {σ : Type v}
    [Fintype σ] (A : σ → Submodule K E) (lab : σ → Y × ℝ), ⨆ s, A s = ⊤ → ∀ t : ℝ,
      val A (fun s => ((lab s).1, (lab s).2 + t)) = val A lab + t * finrank K E
  /-- **Diminishing increments**: adding suppliers gains less to a larger spanning base list. -/
  val_submod : ∀ {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {σ σ' τ : Type v} [Fintype σ] [Fintype σ'] [Fintype τ] (A : σ → Submodule K E)
    (lab : σ → Y × ℝ) (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ) (B : τ → Submodule K E)
    (labB : τ → Y × ℝ), ⨆ s, A s = ⊤ → (∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) →
      val (Sum.elim A' B) (Sum.elim lab' labB) - val A' lab' ≤
        val (Sum.elim A B) (Sum.elim lab labB) - val A lab

namespace SupplierValue

variable {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y} (V : SupplierValue.{u, v, _, _} K C)
variable {E : Type u} [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {σ τ : Type v} [Fintype σ] [Fintype τ]

/-- Adding a block to a spanning family increases value weakly. Adding the same block
a second time has zero gain, so the first gain is nonnegative. -/
theorem val_le_add (A : σ → Submodule K E) (lab : σ → Y × ℝ)
    (B : τ → Submodule K E) (m : τ → Y × ℝ) (hA : ⨆ s, A s = ⊤) :
    V.val A lab ≤ V.val (Sum.elim A B) (Sum.elim lab m) := by
  have h := V.val_submod A lab (Sum.elim A B) (Sum.elim lab m) B m hA
    (fun ℓ => by rw [labSum_sumElim]; exact le_sup_left)
  have he := V.val_congr (Sum.elim (Sum.elim A B) B) (Sum.elim (Sum.elim lab m) m)
    (Sum.elim A B) (Sum.elim lab m) fun ℓ => by simp [labSum_sumElim]
  rw [he, sub_self] at h
  exact sub_nonneg.mp h

/-- Enlarging the supplied subspaces can only increase value. -/
theorem val_mono {σ' : Type v} [Fintype σ'] (A : σ → Submodule K E) (lab : σ → Y × ℝ)
    (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ) (hA : ⨆ s, A s = ⊤)
    (h : ∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) : V.val A lab ≤ V.val A' lab' := by
  refine (V.val_le_add A lab A' lab' hA).trans (le_of_eq (V.val_congr _ _ _ _ fun ℓ => ?_))
  rw [labSum_sumElim]
  exact sup_eq_right.mpr (h ℓ)

/-- Reordering the last two blocks of a list. -/
theorem val_swap {τ₁ τ₂ : Type v} [Fintype τ₁] [Fintype τ₂] (A : σ → Submodule K E)
    (B₁ : τ₁ → Submodule K E) (B₂ : τ₂ → Submodule K E) (lab : σ → Y × ℝ) (l₁ : τ₁ → Y × ℝ)
    (l₂ : τ₂ → Y × ℝ) :
    V.val (Sum.elim (Sum.elim A B₁) B₂) (Sum.elim (Sum.elim lab l₁) l₂) =
      V.val (Sum.elim (Sum.elim A B₂) B₁) (Sum.elim (Sum.elim lab l₂) l₁) :=
  V.val_congr _ _ _ _ fun ℓ => by
    simp only [labSum_sumElim]
    rw [sup_right_comm]

/-- Redundant suppliers: each added supplier is supplied at the same site with a higher or equal
bias. -/
theorem val_add_redundant_list (A : σ → Submodule K E) (lab : σ → Y × ℝ)
    (hA : ⨆ s, A s = ⊤)
    (B : τ → Submodule K E) (labB : τ → Y × ℝ) (θ' : τ → ℝ) (hθ : ∀ j, (labB j).2 ≤ θ' j)
    (hB : ∀ j, B j ≤ labSum A lab ((labB j).1, θ' j)) :
    V.val (Sum.elim A B) (Sum.elim lab labB) = V.val A lab := by
  have hspan : ⨆ x, Sum.elim A B x = ⊤ :=
    eq_top_iff.mpr (hA ▸ iSup_le fun s => le_iSup_of_le (Sum.inl s) le_rfl)
  refine le_antisymm ?_ (V.val_le_add A lab B labB hA)
  refine (V.val_mono_bias _ _ (Sum.elim lab fun j => ((labB j).1, θ' j)) hspan ?_).trans
    (le_of_eq (V.val_congr _ _ _ _ fun ℓ => ?_))
  · rintro (s | j)
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨rfl, hθ j⟩
  · rw [labSum_sumElim]
    exact sup_eq_left.mpr (iSup₂_le fun j hj => hj ▸ hB j)

/-- **A redundant supplier** — one whose subspace is supplied at the same site with a higher or
equal bias — does not change the value. -/
theorem val_add_redundant (A : σ → Submodule K E) (lab : σ → Y × ℝ) (hA : ⨆ s, A s = ⊤)
    (W : Submodule K E) (y : Y) {θ θ' : ℝ} (hθ : θ ≤ θ') (hW : W ≤ labSum A lab (y, θ')) :
    V.val (Sum.elim A fun _ : PUnit.{v+1} => W) (Sum.elim lab fun _ => (y, θ)) = V.val A lab := by
  exact V.val_add_redundant_list A lab hA (fun _ : PUnit.{v+1} => W)
    (fun _ => (y, θ)) (fun _ => θ') (fun _ => hθ) (fun _ => hW)

/-- The value is convex along affine families of biases with fixed sites. -/
theorem convexOn_val_affine
    (A : τ → Submodule K E) (hA : ⨆ s, A s = ⊤)
    (labf : ℝ → τ → Y × ℝ) (ys : τ → Y) (b v : τ → ℝ)
    (h : ∀ x s, labf x s = (ys s, b s + x * v s)) :
    ConvexOn ℝ univ fun x => V.val A (labf x) := by
  refine ⟨convex_univ, fun x _ x' _ a a' ha ha' haa' => ?_⟩
  have hc := V.val_convex A (labf x) (labf x') hA a' ha' (by linarith)
  have hlab : (fun s => (C.geo (labf x s).1 (labf x' s).1 a', (1 - a') * (labf x s).2 +
      a' * (labf x' s).2)) = labf (a • x + a' • x') := by
    funext s
    rw [h, h, h]
    simp only [C.geo_self, smul_eq_mul]
    ext <;> simp only
    rw [show a = 1 - a' by linarith]
    ring
  rw [hlab, show 1 - a' = a by linarith] at hc
  simpa [smul_eq_mul] using hc

/-! ### The root supplier -/

/-- The value `λ_L(s)` of the list with the root supplier `(E, 0, s)` adjoined. -/
@[expose] noncomputable def rootVal (A : σ → Submodule K E) (lab : σ → Y × ℝ) (s : ℝ) : ℝ :=
  V.val (Sum.elim A fun _ : PUnit.{v+1} => (⊤ : Submodule K E)) (Sum.elim lab fun _ => (C.tip, s))

/-- **The threshold rank** `r_E(L) = dim E - λ'_{L,+}(0)` [OpenAI2026HamiltonianPermanent,
Equation (9.1)]. -/
@[expose] noncomputable def rank (A : σ → Submodule K E) (lab : σ → Y × ℝ) : ℝ :=
  finrank K E - derivWithin (V.rootVal A lab) (Ioi 0) 0

omit [FiniteDimensional K E] [Fintype σ] in
theorem iSup_root (A : σ → Submodule K E) :
    ⨆ x, Sum.elim A (fun _ : PUnit.{v+1} => (⊤ : Submodule K E)) x = ⊤ :=
  eq_top_iff.mpr (le_iSup_of_le (Sum.inr PUnit.unit) le_rfl)

variable (A : σ → Submodule K E) (lab : σ → Y × ℝ)

theorem convexOn_rootVal : ConvexOn ℝ univ (V.rootVal A lab) :=
  V.convexOn_val_affine _ (iSup_root A) _
    (Sum.elim (fun s => (lab s).1) fun _ => C.tip)
    (Sum.elim (fun s => (lab s).2) fun _ => 0)
    (Sum.elim (fun _ => 0) fun _ => 1) fun x s => by
      cases s <;> simp

theorem rootVal_mono : Monotone (V.rootVal A lab) := fun s s' hss' =>
  V.val_mono_bias _ _ _ (iSup_root A) fun x => by
    rcases x with x | x
    · exact ⟨rfl, le_rfl⟩
    · exact ⟨rfl, hss'⟩

/-- Lowering every ordinary bias by `c`. -/
@[expose] def lower (lab : σ → Y × ℝ) (c : ℝ) : σ → Y × ℝ := fun s => ((lab s).1, (lab s).2 - c)

/-- **Bias translation**: `λ_L(s + c) = λ_{L - c}(s) + c dim E`. -/
theorem rootVal_add (s c : ℝ) :
    V.rootVal A lab (s + c) = V.rootVal A (lower lab c) s + c * finrank K E := by
  have h := V.val_shift (Sum.elim A fun _ : PUnit.{v+1} => (⊤ : Submodule K E))
    (Sum.elim (lower lab c) fun _ => (C.tip, s)) (iSup_root A) c
  rw [rootVal, rootVal, ← h]
  congr 1
  funext x
  rcases x with x | x
  · simp [lower]
  · simp

private theorem rootVal_lower_anti {c c' : ℝ} (hcc' : c ≤ c') (s : ℝ) :
    V.rootVal A (lower lab c') s ≤ V.rootVal A (lower lab c) s :=
  V.val_mono_bias _ _ _ (iSup_root A) fun x => by
    rcases x with x | x
    · exact ⟨rfl, by simp only [Sum.elim_inl, lower]; linarith⟩
    · exact ⟨rfl, le_rfl⟩

private theorem rootVal_sub_le (s : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    V.rootVal A lab (s + h) - V.rootVal A lab s ≤ h * finrank K E := by
  have h1 := V.rootVal_add A lab s h
  have h2 := V.rootVal_lower_anti A lab hh s
  have h3 : V.rootVal A (lower lab 0) s = V.rootVal A lab s := by
    congr 1
    funext x
    simp [lower]
  linarith

theorem rightDeriv_rootVal_nonneg (x : ℝ) : 0 ≤ derivWithin (V.rootVal A lab) (Ioi x) x :=
  ((V.rootVal_mono A lab).monotoneOn _).derivWithin_nonneg

theorem rightDeriv_rootVal_le (x : ℝ) : derivWithin (V.rootVal A lab) (Ioi x) x ≤ finrank K E := by
  refine ((V.convexOn_rootVal A lab).rightDeriv_le_slope_of_mem_interior
    (by simp) (mem_univ _) (show x < x + 1 by linarith)).trans ?_
  rw [slope_def_field, show x + 1 - x = 1 by ring, div_one]
  have := V.rootVal_sub_le A lab x zero_le_one
  linarith

theorem rank_nonneg : 0 ≤ V.rank A lab :=
  sub_nonneg.mpr (V.rightDeriv_rootVal_le A lab 0)

theorem rank_le : V.rank A lab ≤ finrank K E := by
  have := V.rightDeriv_rootVal_nonneg A lab 0
  rw [rank]
  linarith

/-- Raising the root bias from `0` to `h ≥ 0` amounts to adding the root `(E, 0, h)`. -/
private theorem val_root_root {h : ℝ} (hh : 0 ≤ h) :
    V.val (Sum.elim (Sum.elim A fun _ : PUnit.{v+1} => (⊤ : Submodule K E))
      fun _ : PUnit.{v+1} => ⊤)
      (Sum.elim (Sum.elim lab fun _ => (C.tip, 0)) fun _ => (C.tip, h)) = V.rootVal A lab h := by
  rw [rootVal]
  have := V.val_add_redundant (Sum.elim A fun _ : PUnit.{v+1} => (⊤ : Submodule K E))
    (Sum.elim lab fun _ => (C.tip, h)) (iSup_root A) ⊤ C.tip hh
    (le_iSup₂_of_le (Sum.inr PUnit.unit) rfl le_rfl)
  rw [← this, val_swap]

/-- **The threshold rank is monotone** under adding suppliers and enlarging their subspaces
[OpenAI2026HamiltonianPermanent, Lemma 9.1]. -/
theorem rank_mono {σ' : Type v} [Fintype σ'] (A' : σ' → Submodule K E) (lab' : σ' → Y × ℝ)
    (h : ∀ ℓ, labSum A lab ℓ ≤ labSum A' lab' ℓ) : V.rank A lab ≤ V.rank A' lab' := by
  rw [rank, rank, sub_le_sub_iff_left]
  refine rightDeriv_le_of_slope_le (V.convexOn_rootVal A' lab') (V.convexOn_rootVal A lab) 0
    fun t ht => ?_
  simp only [zero_add]
  rw [← V.val_root_root A lab ht.le, ← V.val_root_root A' lab' ht.le]
  refine V.val_submod _ _ _ _ _ _ (iSup_root A) fun ℓ => ?_
  rw [labSum_sumElim, labSum_sumElim]
  exact sup_le_sup_right (h ℓ) _

/-- Changing coordinates by a linear isomorphism preserves the entire rooted value function. -/
theorem rootVal_map {E' : Type u} [AddCommGroup E'] [Module K E'] [FiniteDimensional K E']
    (φ : E ≃ₗ[K] E') :
    V.rootVal (fun s => (A s).map φ.toLinearMap) lab = V.rootVal A lab := by
  funext s
  have hA : (fun x => (Sum.elim A (fun _ : PUnit.{v+1} => (⊤ : Submodule K E)) x).map
      φ.toLinearMap) =
      Sum.elim (fun s => (A s).map φ.toLinearMap) fun _ : PUnit.{v+1} => ⊤ := by
    funext x
    rcases x with x | x
    · rfl
    · simp [Submodule.map_top, LinearEquiv.range]
  rw [rootVal, rootVal, ← hA, V.val_map φ]

/-- Isomorphisms of `E` preserve threshold rank. -/
theorem rank_map {E' : Type u} [AddCommGroup E'] [Module K E'] [FiniteDimensional K E']
    (φ : E ≃ₗ[K] E') : V.rank (fun s => (A s).map φ.toLinearMap) lab = V.rank A lab := by
  rw [rank, rank, V.rootVal_map A lab φ, φ.finrank_eq]

/-! ### A concrete model for the rank laws -/

section Model

variable {E : Type u} [AddCommGroup E] [Module K E]
  {σ τ : Type v} [Fintype σ] [Fintype τ] {Z : Type*}

open scoped Classical in
private noncomputable def support (A : σ → Submodule K E) : Finset σ :=
  Finset.univ.filter fun s => A s ≠ ⊥

private theorem mem_support {A : σ → Submodule K E} {s : σ} :
    s ∈ support A ↔ A s ≠ ⊥ := by simp [support]

open scoped Classical in
private noncomputable def peak (A : σ → Submodule K E) (l : σ → Z × ℝ) : ℝ :=
  if h : (support A).Nonempty then
    (support A).sup' h fun s => (l s).2 * finrank K E
  else 0

private theorem le_peak {A : σ → Submodule K E} (l : σ → Z × ℝ) (s : σ) (hs : A s ≠ ⊥) :
    (l s).2 * finrank K E ≤ peak A l := by
  have hm := mem_support.mpr hs
  rw [peak, dite_eq_left (show (support A).Nonempty from ⟨s, hm⟩)]
  exact Finset.le_sup' (f := fun i => (l i).2 * (finrank K E : ℝ)) hm

private theorem peak_cases (A : σ → Submodule K E) (l : σ → Z × ℝ) :
    ((∀ s, A s = ⊥) ∧ peak A l = 0) ∨
    ∃ s, A s ≠ ⊥ ∧ peak A l = (l s).2 * finrank K E := by
  unfold peak
  split
  · rename_i h
    obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup' h (fun i => (l i).2 * (finrank K E : ℝ))
    exact .inr ⟨s, mem_support.mp hs, he⟩
  · rename_i h
    exact .inl ⟨fun s => Classical.byContradiction fun hs => h ⟨s, mem_support.mpr hs⟩, rfl⟩

private theorem peak_bot {A : σ → Submodule K E} (l : σ → Z × ℝ) (h : ∀ s, A s = ⊥) :
    peak A l = 0 := by simp [peak, support, h]

omit [Fintype σ] [Fintype τ] in
private theorem match_label {A : σ → Submodule K E} {l : σ → Z × ℝ}
    {B : τ → Submodule K E} {k : τ → Z × ℝ} (h : ∀ x, labSum A l x ≤ labSum B k x)
    (s : σ) (hs : A s ≠ ⊥) : ∃ t, B t ≠ ⊥ ∧ k t = l s := by
  by_contra! hn
  refine hs (bot_unique ((le_labSum A l s).trans ((h _).trans ?_)))
  exact iSup₂_le fun t ht => le_of_eq (Classical.byContradiction fun hB => hn t hB ht)

private theorem peak_mono {A : σ → Submodule K E} {l : σ → Z × ℝ}
    {B : τ → Submodule K E} {k : τ → Z × ℝ} (h : ∀ x, labSum A l x ≤ labSum B k x)
    (hz : (∀ s, A s = ⊥) → ∀ t, B t = ⊥) : peak A l ≤ peak B k := by
  rcases peak_cases A l with ⟨ha, he⟩ | ⟨s, hs, he⟩
  · rw [he, peak_bot k (hz ha)]
  obtain ⟨t, ht, et⟩ := match_label h s hs
  rw [he, ← et]
  exact le_peak k t ht

private theorem peak_span {A : σ → Submodule K E} {l : σ → Z × ℝ}
    {B : τ → Submodule K E} {k : τ → Z × ℝ} (ha : ⨆ s, A s = ⊤)
    (h : ∀ x, labSum A l x ≤ labSum B k x) : peak A l ≤ peak B k := by
  refine peak_mono h fun hz t => bot_unique ((le_top : B t ≤ ⊤).trans ?_)
  rw [← ha]
  exact iSup_le fun s => (hz s).le

private theorem peak_add (A : σ → Submodule K E) (l : σ → Z × ℝ)
    (B : τ → Submodule K E) (k : τ → Z × ℝ) (ha : ⨆ s, A s = ⊤) :
    peak A l ≤ peak (Sum.elim A B) (Sum.elim l k) :=
  peak_span ha fun x => by rw [labSum_sumElim]; exact le_sup_left

variable {ι : Type v} [Fintype ι]

private theorem peak_submod (A : σ → Submodule K E) (l : σ → Z × ℝ)
    (B : τ → Submodule K E) (k : τ → Z × ℝ) (D : ι → Submodule K E) (m : ι → Z × ℝ)
    (ha : ⨆ s, A s = ⊤) (h : ∀ x, labSum A l x ≤ labSum B k x) :
    peak (Sum.elim B D) (Sum.elim k m) - peak B k ≤
      peak (Sum.elim A D) (Sum.elim l m) - peak A l := by
  have hn := sub_nonneg.mpr (peak_add A l D m ha)
  rcases peak_cases (Sum.elim B D) (Sum.elim k m) with ⟨hz, he⟩ | ⟨t | i, ht, he⟩
  · rwa [he, peak_bot k (A := B) (fun t => hz (.inl t)), sub_zero]
  · rw [he]
    exact (sub_nonpos.mpr (le_peak k t ht)).trans hn
  · rw [he]
    exact sub_le_sub (le_peak (Sum.elim l m) (.inr i) (A := Sum.elim A D) ht) (peak_span ha h)

private theorem peak_affine (A : σ → Submodule K E) (l : σ → Z × ℝ) (ha : ⨆ s, A s = ⊤)
    (f : Z → Z) (c t : ℝ) (hc : 0 ≤ c) :
    peak A (fun s => (f (l s).1, c * (l s).2 + t)) = c * peak A l + t * finrank K E := by
  let k := fun s => (f (l s).1, c * (l s).2 + t)
  rcases peak_cases A l with ⟨hz, he⟩ | ⟨s, hs, he⟩
  · have ht : (⊤ : Submodule K E) = ⊥ := ha.symm.trans (by simp [hz])
    have hd : finrank K E = 0 := by rw [← finrank_top, ht, finrank_bot]
    rw [peak_bot _ hz, he, hd]
    simp
  apply le_antisymm
  · rcases peak_cases A k with ⟨hz, _⟩ | ⟨i, hi, hi'⟩
    · exact (hs (hz s)).elim
    rw [show peak A _ = _ from hi']
    dsimp [k]
    rw [add_mul, mul_assoc]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (le_peak l i hi) hc) _
  · rw [he, ← mul_assoc, ← add_mul]
    exact le_peak k s hs

private theorem peak_convex (A : σ → Submodule K E) (l k : σ → Y × ℝ) (t : ℝ)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    peak A (fun s => (C.geo (l s).1 (k s).1 t, (1 - t) * (l s).2 + t * (k s).2)) ≤
      (1 - t) * peak A l + t * peak A k := by
  rcases peak_cases A (fun s => (C.geo (l s).1 (k s).1 t,
    (1 - t) * (l s).2 + t * (k s).2)) with ⟨hz, he⟩ | ⟨s, hs, he⟩
  · simp [he, peak_bot l hz, peak_bot k hz]
  rw [he, add_mul, mul_assoc, mul_assoc t]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_peak l s hs) (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left (le_peak k s hs) ht)

private theorem peak_congr (A : σ → Submodule K E) (l : σ → Z × ℝ)
    (B : τ → Submodule K E) (k : τ → Z × ℝ) (h : ∀ x, labSum A l x = labSum B k x) :
    peak A l = peak B k := by
  apply le_antisymm
  · refine peak_mono (fun x => (h x).le) fun hz t => ?_
    exact bot_unique ((le_labSum B k t).trans (by rw [← h]; simp [labSum, hz]))
  · refine peak_mono (fun x => (h x).ge) fun hz s => ?_
    exact bot_unique ((le_labSum A l s).trans (by rw [h]; simp [labSum, hz]))

/-- A model of the single-space rank laws using the largest active bias. -/
private noncomputable def peakValue (K : Type*) [Field K] (C : SiteCone Y) :
    SupplierValue.{u, v, _, _} K C where
  val := peak
  val_map φ A l := by
    have he : support (fun s => (A s).map φ.toLinearMap) = support A := by
      ext s
      simp [mem_support]
    simp only [peak, he, φ.finrank_eq]
  val_congr := peak_congr
  continuous_val A _ := by
    unfold peak
    split
    · exact Continuous.finset_sup'_apply _ (f := fun s (l : _ → Y × ℝ) =>
        (l s).2 * _) fun i _ =>
        ((continuous_apply i).snd.mul continuous_const)
    · exact continuous_const
  val_dilate A l ha c hc := by simpa using peak_affine A l ha (C.dil c) c 0 hc.le
  val_convex A l k _ t := peak_convex (C := C) A l k t
  val_mono_bias A l k _ h := by
    rcases peak_cases A l with ⟨hz, he⟩ | ⟨s, hs, he⟩
    · rw [he, peak_bot k hz]
    rw [he]
    exact (mul_le_mul_of_nonneg_right (h s).2 (by positivity)).trans (le_peak k s hs)
  val_shift A l ha t := by simpa using peak_affine A l ha id 1 t zero_le_one
  val_submod := peak_submod

private def pointCone : SiteCone Unit where
  tip := ()
  dil _ _ := ()
  dil_one _ := rfl
  dil_zero _ := rfl
  dil_mul _ _ _ := rfl
  continuous_dil _ := continuous_const
  geo _ _ _ := ()
  geo_self _ _ := rfl
  geo_tip _ _ := rfl

example (K : Type*) [Field K] : Nonempty (SupplierValue.{u, v, _, _} K pointCone) :=
  ⟨peakValue K pointCone⟩

end Model

end SupplierValue

end Cslib.SubspaceExpr
