/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.MvPolynomial.Hessian
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

/-!
# Restricted Hessian Bilinear Forms and Subspace Rank-Drop Bounds

Defines the polar Hessian bilinear form `hessianBilin`, its restriction `hessianRestrict` to a
linear subspace `W ≤ (ι → K)`, the restricted Hessian rank `hessianRankOn`, and coordinate
subspaces `coordSubspace` for any finite coordinate type `ι`. Proves all-field (including
characteristic `2`) codimension rank-drop bounds, dual-coannihilator rank-drop bounds, and basic
subadditivity and negation invariants.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.hessianBilin`: polar Hessian bilinear form of `Q` at `0`.
* `Cslib.ForMathlib.MvPolynomial.hessianRestrict`: restriction of `hessianBilin Q` to
  `W : Submodule K (ι → K)`.
* `Cslib.ForMathlib.MvPolynomial.hessianRankOn`: restricted Hessian rank
  `dim_K(range (hessianRestrict W Q))`.
* `Cslib.ForMathlib.MvPolynomial.coordSubspace`: coordinate subspace supported on `S : Set ι`.

## Main results

* `Cslib.ForMathlib.MvPolynomial.bilinMap_subspace_rank_drop`: restricting any linear map
  `W →ₗ[K] Module.Dual K W` to `W' ≤ W` drops its rank by at most
  `2 * (finrank K W - finrank K W')`.
* `Cslib.ForMathlib.MvPolynomial.hessianRankOn_subspace_drop`: all-field subspace rank-drop bound
  for `hessianRankOn`.
* `Cslib.ForMathlib.MvPolynomial.hessianRankOn_inf_dualCoannihilator_drop` and
  `Cslib.ForMathlib.MvPolynomial.hessianRankOn_dualCoannihilator_drop`: rank drop under
  intersecting with the common kernel `E.dualCoannihilator` of a dual subspace `E`.
* `Cslib.ForMathlib.MvPolynomial.hessianRankOn_zero`,
  `Cslib.ForMathlib.MvPolynomial.hessianRankOn_add_le`,
  `Cslib.ForMathlib.MvPolynomial.hessianRankOn_sum_le`,
  `Cslib.ForMathlib.MvPolynomial.hessianRankOn_neg`: basic algebraic bounds.
-/

public section

open MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

open scoped BigOperators

/-- Polar Hessian bilinear form `∑_{i, j} H_Q(0)(i, j) * u_i * v_j` of `Q` at `0`. -/
@[expose] noncomputable def hessianBilin {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι]
    (Q : MvPolynomial ι K) (u v : ι → K) : K :=
  ∑ i : ι, ∑ j : ι, MvPolynomial.hessian 0 Q i j * u i * v j

/-- Restriction of the polar Hessian bilinear form of `Q` at `0` to a subspace `W ≤ (ι → K)` as a
linear map `W →ₗ[K] Module.Dual K W`. -/
@[expose] noncomputable def hessianRestrict {K : Type*} [CommSemiring K] {ι : Type*} [Fintype ι]
    (W : Submodule K (ι → K)) (Q : MvPolynomial ι K) :
    W →ₗ[K] Module.Dual K W where
  toFun u :=
    { toFun := fun v => hessianBilin Q u.val v.val
      map_add' := fun v₁ v₂ => by
        simp only [hessianBilin, Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [hessianBilin, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hessianBilin,
      Submodule.coe_add, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, hessianBilin,
      SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Polar / Hessian rank `dim_K(range (hessianRestrict W Q))` of `Q` restricted to `W`. -/
@[expose] noncomputable def hessianRankOn {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (W : Submodule K (ι → K)) (Q : MvPolynomial ι K) : Nat :=
  Module.finrank K (LinearMap.range (hessianRestrict W Q))

/-- General all-field bilinear-operator codimension rank-drop bound: restricting any linear map
`f : W →ₗ[K] Module.Dual K W` to a subspace `W' ≤ W` drops its rank by at most
`2 * (finrank K W - finrank K W')`. Holds over every field `K` (including characteristic `2`),
without requiring symmetry. -/
theorem bilinMap_subspace_rank_drop {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {W' W : Submodule K V} (hLe : W' ≤ W)
    (f : W →ₗ[K] Module.Dual K W) :
    Module.finrank K (LinearMap.range f) ≤
      Module.finrank K
        (LinearMap.range ((Submodule.inclusion hLe).dualMap ∘ₗ f ∘ₗ Submodule.inclusion hLe)) +
        2 * (Module.finrank K W - Module.finrank K W') := by
  let ι : W' →ₗ[K] W := Submodule.inclusion hLe
  have hInj : Function.Injective ι := Submodule.inclusion_injective hLe
  have hW'LeW : Module.finrank K W' ≤ Module.finrank K W := Submodule.finrank_mono hLe
  have hKerSub : (LinearMap.ker (f ∘ₗ ι)).map ι ≤ LinearMap.ker f := by
    rintro w ⟨u, hu, rfl⟩; exact hu
  have hKerLe : Module.finrank K (LinearMap.ker (f ∘ₗ ι)) ≤ Module.finrank K (LinearMap.ker f) := by
    rw [(Submodule.equivMapOfInjective ι hInj (LinearMap.ker (f ∘ₗ ι))).finrank_eq]
    exact Submodule.finrank_mono hKerSub
  have hRN_f := LinearMap.finrank_range_add_finrank_ker f
  have hRN_fi := LinearMap.finrank_range_add_finrank_ker (f ∘ₗ ι)
  have hRN_f' := LinearMap.finrank_range_add_finrank_ker (ι.dualMap ∘ₗ f ∘ₗ ι)
  let U : Submodule K V := (LinearMap.ker (ι.dualMap ∘ₗ f ∘ₗ ι)).map W'.subtype
  have hULeW' : U ≤ W' := fun _ ⟨u, _, hu⟩ => hu ▸ u.property
  have hULeW : U ≤ W := hULeW'.trans hLe
  have hUDim : Module.finrank K U = Module.finrank K (LinearMap.ker (ι.dualMap ∘ₗ f ∘ₗ ι)) :=
    Submodule.finrank_map_subtype_eq W' _
  let g : U →ₗ[K] Module.Dual K W := f ∘ₗ Submodule.inclusion hULeW
  have hRangeGLe : Module.finrank K (LinearMap.range g) ≤
      Module.finrank K (LinearMap.ker ι.dualMap) := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨_, ⟨u, hu, rfl⟩⟩, rfl⟩
    exact hu
  have hKerGLe : Module.finrank K (LinearMap.ker g) ≤
      Module.finrank K (LinearMap.ker (f ∘ₗ ι)) := by
    rw [(Submodule.equivMapOfInjective (Submodule.inclusion hULeW')
      (Submodule.inclusion_injective hULeW') (LinearMap.ker g)).finrank_eq]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨_, _⟩, hg0, rfl⟩
    exact hg0
  have hRN_g := LinearMap.finrank_range_add_finrank_ker g
  obtain ⟨π, hπ⟩ := ι.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hInj)
  have hDualSurj : Function.Surjective ι.dualMap := by
    intro ψ
    refine ⟨π.dualMap ψ, ?_⟩
    ext u
    exact congrArg ψ (LinearMap.congr_fun hπ u)
  have hRN_dual := LinearMap.finrank_range_add_finrank_ker ι.dualMap
  have hRangeDual : Module.finrank K (LinearMap.range ι.dualMap) = Module.finrank K W' := by
    rw [LinearMap.range_eq_top.mpr hDualSurj, finrank_top, Subspace.dual_finrank_eq]
  have hDualW : Module.finrank K (Module.Dual K W) = Module.finrank K W :=
    Subspace.dual_finrank_eq
  change Module.finrank K (LinearMap.range f) ≤
    Module.finrank K (LinearMap.range (ι.dualMap ∘ₗ f ∘ₗ ι)) +
      2 * (Module.finrank K W - Module.finrank K W')
  omega

/-- All-field subspace restriction rank-drop bound for `hessianRankOn`: restricting a polynomial's
Hessian polar form from `W` to `W' ≤ W` drops rank by at most `2 * (finrank K W - finrank K W')`.
-/
theorem hessianRankOn_subspace_drop {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    {W' W : Submodule K (ι → K)} (hLe : W' ≤ W) (Q : MvPolynomial ι K) :
    hessianRankOn W Q ≤
      hessianRankOn W' Q + 2 * (Module.finrank K W - Module.finrank K W') := by
  have hFact : hessianRestrict W' Q =
      (Submodule.inclusion hLe).dualMap ∘ₗ hessianRestrict W Q ∘ₗ Submodule.inclusion hLe := by
    ext u v; rfl
  dsimp only [hessianRankOn]
  rw [hFact]
  exact bilinMap_subspace_rank_drop hLe (hessianRestrict W Q)

/-- Intersecting `W` with the common kernel `E.dualCoannihilator` of a dual subspace `E` drops
`hessianRankOn` by at most `2 * finrank K E`. -/
theorem hessianRankOn_inf_dualCoannihilator_drop {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (W : Submodule K (ι → K)) (E : Submodule K (Module.Dual K (ι → K)))
    (Q : MvPolynomial ι K) :
    hessianRankOn W Q ≤
      hessianRankOn (W ⊓ E.dualCoannihilator) Q + 2 * Module.finrank K E := by
  have hDrop := hessianRankOn_subspace_drop (inf_le_left : W ⊓ E.dualCoannihilator ≤ W) Q
  have hMod := Submodule.finrank_sup_add_finrank_inf_eq W E.dualCoannihilator
  have hSupLe : Module.finrank K (W ⊔ E.dualCoannihilator : Submodule K (ι → K)) ≤
      Module.finrank K (ι → K) := Submodule.finrank_le _
  have hDual := Subspace.finrank_add_finrank_dualCoannihilator_eq E
  omega

/-- Specializing `hessianRankOn_inf_dualCoannihilator_drop` to `W = ⊤`: restricting to the common
kernel `E.dualCoannihilator` of `E` drops ambient Hessian rank by at most `2 * finrank K E`. -/
theorem hessianRankOn_dualCoannihilator_drop {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (E : Submodule K (Module.Dual K (ι → K))) (Q : MvPolynomial ι K) :
    hessianRankOn (⊤ : Submodule K (ι → K)) Q ≤
      hessianRankOn E.dualCoannihilator Q + 2 * Module.finrank K E := by
  have h := hessianRankOn_inf_dualCoannihilator_drop (⊤ : Submodule K (ι → K)) E Q
  rwa [top_inf_eq] at h

/-- The zero polynomial has restricted Hessian rank `0` on every subspace. -/
theorem hessianRankOn_zero {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (W : Submodule K (ι → K)) :
    hessianRankOn W (0 : MvPolynomial ι K) = 0 := by
  have hZero : hessianRestrict W (0 : MvPolynomial ι K) = 0 := by
    ext u v
    simp only [hessianRestrict, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      hessianBilin, ← MvPolynomial.C_0, MvPolynomial.hessian_C, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero]
  dsimp only [hessianRankOn]
  rw [hZero, LinearMap.range_zero, finrank_bot]

/-- Subadditivity of `hessianRankOn W` with respect to polynomial addition. -/
theorem hessianRankOn_add_le {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (W : Submodule K (ι → K)) (P Q : MvPolynomial ι K) :
    hessianRankOn W (P + Q) ≤ hessianRankOn W P + hessianRankOn W Q := by
  have hSub : LinearMap.range (hessianRestrict W (P + Q)) ≤
      LinearMap.range (hessianRestrict W P) ⊔ LinearMap.range (hessianRestrict W Q) := by
    rintro _ ⟨u, rfl⟩
    have hEq : hessianRestrict W (P + Q) u = hessianRestrict W P u + hessianRestrict W Q u := by
      ext v
      simp only [hessianRestrict, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        hessianBilin, MvPolynomial.hessian_add, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rw [hEq]
    exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨u, rfl⟩
  have hSup : Module.finrank K
      (↥(LinearMap.range (hessianRestrict W P) ⊔ LinearMap.range (hessianRestrict W Q))) ≤
      hessianRankOn W P + hessianRankOn W Q := by
    have hEq := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (hessianRestrict W P)) (LinearMap.range (hessianRestrict W Q))
    exact Nat.le_of_add_right_le hEq.le
  exact (Submodule.finrank_mono hSub).trans hSup

/-- Finite-sum subadditivity of `hessianRankOn W`. -/
theorem hessianRankOn_sum_le {K : Type*} [Field K] {ι α : Type*} [Fintype ι]
    (W : Submodule K (ι → K)) (s : Finset α) (Q : α → MvPolynomial ι K) :
    hessianRankOn W (∑ a ∈ s, Q a) ≤ ∑ a ∈ s, hessianRankOn W (Q a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hessianRankOn_zero, le_refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hessianRankOn_add_le W (Q a) (∑ b ∈ s, Q b)).trans (Nat.add_le_add_left ih _)

/-- Negation preserves `hessianRankOn W`. -/
theorem hessianRankOn_neg {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (W : Submodule K (ι → K)) (Q : MvPolynomial ι K) :
    hessianRankOn W (-Q) = hessianRankOn W Q := by
  have hNeg : hessianRestrict W (-Q) = -hessianRestrict W Q := by
    ext u v
    change hessianBilin (-Q) u.val v.val = -hessianBilin Q u.val v.val
    have h0 : hessianBilin (Q + -Q) u.val v.val = 0 := by
      rw [add_neg_cancel]
      simp only [hessianBilin, ← MvPolynomial.C_0, MvPolynomial.hessian_C,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
    have hAdd : hessianBilin (Q + -Q) u.val v.val =
        hessianBilin Q u.val v.val + hessianBilin (-Q) u.val v.val := by
      simp only [hessianBilin, MvPolynomial.hessian_add, Matrix.add_apply, add_mul,
        Finset.sum_add_distrib]
    rw [hAdd] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have hRange : LinearMap.range (-hessianRestrict W Q) = LinearMap.range (hessianRestrict W Q) := by
    ext φ
    simp only [LinearMap.mem_range, LinearMap.neg_apply]
    constructor
    · rintro ⟨u, hu⟩; exact ⟨-u, by rw [map_neg, hu]⟩
    · rintro ⟨u, hu⟩; exact ⟨-u, by rw [map_neg, neg_neg, hu]⟩
  dsimp only [hessianRankOn]
  rw [hNeg, hRange]

/-- Coordinate subspace `{v : ι → K | ∀ i ∉ S, v i = 0}` supported on `S : Set ι`. -/
@[expose] def coordSubspace (K : Type*) [CommSemiring K] {ι : Type*} (S : Set ι) :
    Submodule K (ι → K) where
  carrier := {v : ι → K | ∀ i, i ∉ S → v i = 0}
  add_mem' {a b} ha hb i hi := by simp only [Pi.add_apply, ha i hi, hb i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c {v} hv i hi := by simp only [Pi.smul_apply, smul_eq_mul, hv i hi, mul_zero]

/-- If `ℓ₁` and `ℓ₂` vanish at the origin, the restricted Hessian of `ℓ₁ * ℓ₂` on any subspace `W`
has rank at most `2`. -/
theorem hessianRankOn_mul_le_two {K : Type*} [Field K] {ι : Type*} [Fintype ι]
    (W : Submodule K (ι → K)) {ℓ₁ ℓ₂ : MvPolynomial ι K}
    (h₁ : eval (0 : ι → K) ℓ₁ = 0) (h₂ : eval (0 : ι → K) ℓ₂ = 0) :
    hessianRankOn W (ℓ₁ * ℓ₂) ≤ 2 := by
  let mkDual (ℓ : MvPolynomial ι K) : Module.Dual K W :=
    { toFun := fun v => ∑ j : ι, gradient (0 : ι → K) ℓ j * v.val j
      map_add' := fun u v => by simp only [Submodule.coe_add, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      map_smul' := fun c v => by simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  let φ₁ := mkDual ℓ₁
  let φ₂ := mkDual ℓ₂
  have hSub : LinearMap.range (hessianRestrict W (ℓ₁ * ℓ₂)) ≤
      Submodule.span K ({φ₁, φ₂} : Set (Module.Dual K W)) := by
    rintro _ ⟨u, rfl⟩
    have hEq : hessianRestrict W (ℓ₁ * ℓ₂) u = φ₁ u • φ₂ + φ₂ u • φ₁ := by
      ext v
      change hessianBilin (ℓ₁ * ℓ₂) u.val v.val = φ₁ u * φ₂ v + φ₂ u * φ₁ v
      simp only [hessianBilin, hessian_mul, h₁, h₂, zero_smul, zero_add, add_zero,
        Matrix.add_apply, Matrix.zero_apply, Matrix.vecMulVec_apply, φ₁, φ₂, mkDual,
        LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_ <;>
        (rw [Finset.sum_comm]
         exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    rw [hEq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  refine (Submodule.finrank_mono hSub).trans ?_
  classical
  let s : Finset (Module.Dual K W) := {φ₁, φ₂}
  have hEq : (s : Set (Module.Dual K W)) = {φ₁, φ₂} := by
    simp only [s, Finset.coe_insert, Finset.coe_singleton]
  rw [← hEq]
  exact (finrank_span_finset_le_card s).trans Finset.card_le_two

end Cslib.ForMathlib.MvPolynomial
