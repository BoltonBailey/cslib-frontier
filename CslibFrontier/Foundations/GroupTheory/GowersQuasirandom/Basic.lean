/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Algebraic Foundations of Gowers Quasirandom Finite Groups

This module defines the augmentation (mean-zero) space `groupAugSpace` and Gowers's algebraic
`d`-quasirandomness predicate `IsQuasirandomGroup` (after W. T. Gowers, *Quasirandom groups*,
*Combin. Probab. Comput.* 2008), and establishes the core representation-theoretic equivalences and
structural consequences.

## Main definitions

* `Cslib.GroupTheory.groupAugSpace`: the mean-zero (augmentation) subspace
  `{f : G → K | ∑ g : G, f g = 0}`.
* `Cslib.GroupTheory.IsQuasirandomGroup`: algebraic `d`-quasirandomness, requiring every nonzero
  left-`G`-invariant subspace of `groupAugSpace K G` over an algebraically closed field `K` of
  characteristic zero to have dimension at least `d`.

## Main results

* `Cslib.GroupTheory.finrank_groupAugSpace`: `dim_K (groupAugSpace K α) = |α| - 1` for every
  finite index type `α`.
* `Cslib.GroupTheory.isQuasirandomGroup_one` and `Cslib.GroupTheory.IsQuasirandomGroup.mono`:
  trivial `1`-quasirandomness and monotonicity in `d`.
* `Cslib.GroupTheory.isQuasirandomGroup_iff_forall_nontrivial_rep`: equivalence between
  `IsQuasirandomGroup d G` and every nontrivial finite-dimensional `K`-representation of `G` having
  dimension at least `d`.
* `Cslib.GroupTheory.IsQuasirandomGroup.of_surjective`: preservation under surjective group
  homomorphisms.
* `Cslib.GroupTheory.IsQuasirandomGroup.le_card_sub_one_of_nontrivial_permRep`: every nontrivial
  permutation representation `G →* Equiv.Perm α` bounds `d ≤ |α| - 1`.
* `Cslib.GroupTheory.not_isQuasirandomGroup_two_of_commGroup` and
  `Cslib.GroupTheory.commutator_eq_top_of_isQuasirandomGroup_two`: abelian collapse (via
  Pontryagin duality) and perfection (`[G, G] = G`) of `2`-quasirandom groups.
* `Cslib.GroupTheory.linearIndependent_of_joint_eigenvectors`: nonzero joint eigenvectors with
  pairwise distinct characters of a family of endomorphisms are linearly independent.

## Implementation notes

The public API keeps `Real` and `Complex` out of public signatures and public imports, using `ℂ`
only privately inside proofs (Pontryagin duality for abelian collapse, and the complex augmentation
representation for the permutation-action upper bound). The representation-theoretic equivalence
factors through the Reynolds averaging projector `repAvgProj` and the matrix-coefficient embedding
`matrixCoeffMap` on a minimal nonzero invariant subspace of its kernel.
-/

public section

namespace Cslib.GroupTheory

open Finset
open scoped BigOperators

universe u v

/-! ### Augmentation Space and Definition of `IsQuasirandomGroup` -/

/-- The mean-zero (augmentation) subspace `{f : G → K | ∑ g : G, f g = 0}`. -/
@[expose] def groupAugSpace (K : Type*) [CommRing K] (G : Type u) [Fintype G] :
    Submodule K (G → K) where
  carrier := {f : G → K | ∑ g : G, f g = 0}
  zero_mem' := Finset.sum_const_zero
  add_mem' {f₁ f₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    simp [Finset.sum_add_distrib, h₁, h₂]
  smul_mem' c f hf := by
    rw [Set.mem_ofPred_eq] at hf ⊢
    simp [← Finset.mul_sum, hf]

/-- The mean-zero (augmentation) subspace on a finite index type `α` has dimension `|α| - 1`
(equalling `0` when `α` is empty). -/
theorem finrank_groupAugSpace (K : Type*) [Field K] (α : Type*) [Fintype α] :
    Module.finrank K (groupAugSpace K α) = Fintype.card α - 1 := by
  classical
  rcases isEmpty_or_nonempty α with h | h
  · rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero]
  · let sumMap : (α → K) →ₗ[K] K :=
      { toFun := fun f => ∑ p : α, f p
        map_add' := fun _ _ => Finset.sum_add_distrib
        map_smul' := fun c f => by
          simp [← Finset.mul_sum] }
    have hker : LinearMap.ker sumMap = groupAugSpace K α := by
      ext f
      rfl
    have hsurj : LinearMap.range sumMap = ⊤ := eq_top_iff.mpr fun r _ =>
      ⟨Pi.single (Classical.arbitrary α) r, by
        simp [sumMap]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [hsurj, finrank_top, Module.finrank_self, hker, Module.finrank_pi] at hrn
    omega

/-- **Gowers's (2008) `d`-Quasirandom Finite Group** (algebraic formulation): every nonzero
left-`G`-invariant `K`-subspace of `groupAugSpace K G` over an algebraically closed field `K` of
characteristic zero has dimension at least `d`. -/
@[expose] def IsQuasirandomGroup (d : ℕ) (G : Type u) [Group G] [Fintype G] : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (W : Submodule K (G → K)),
    W ≠ ⊥ → W ≤ groupAugSpace K G →
    (∀ (g : G) (f : G → K), f ∈ W → (fun x => f (g⁻¹ * x)) ∈ W) →
    d ≤ Module.finrank K W

/-- Every finite group is `1`-quasirandom. -/
theorem isQuasirandomGroup_one (G : Type u) [Group G] [Fintype G] :
    IsQuasirandomGroup 1 G := by
  intro K _ _ _ W hW _ _
  obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  exact Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨f, hf_mem⟩, fun h => hf_ne (congrArg Subtype.val h)⟩

/-- Monotonicity of `d`-quasirandomness in the lower-bound parameter `d`. -/
theorem IsQuasirandomGroup.mono {d₁ d₂ : ℕ} {G : Type u} [Group G] [Fintype G]
    (hle : d₁ ≤ d₂) (hG : IsQuasirandomGroup d₂ G) :
    IsQuasirandomGroup d₁ G :=
  fun K _ _ _ W hW hAug hInv => le_trans hle (hG K W hW hAug hInv)

/-! ### Representation-Theoretic Equivalence -/

section RepEquivalence

variable {K : Type} [Field K] {G : Type u} [Group G]
variable {V : Type u} [AddCommGroup V] [Module K V]

/-- Left-translation action of `G` on `G → K`. -/
private def leftTranslateHom : G →* ((G → K) →ₗ[K] (G → K)) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ * x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f x
    simp
  map_mul' g₁ g₂ := by
    ext f x
    simp [mul_assoc]

/-- The Reynolds averaging operator `|G|⁻¹ • ∑ g : G, ρ g` of a `G`-representation `ρ`. -/
private def repAvgProj [Fintype G] (ρ : G →* (V →ₗ[K] V)) : V →ₗ[K] V :=
  ((Fintype.card G : K)⁻¹) • ∑ g : G, ρ g

private theorem repAvgProj_comp [Fintype G] (ρ : G →* (V →ₗ[K] V)) (g : G) :
    (repAvgProj ρ).comp (ρ g) = repAvgProj ρ := by
  ext v
  simp only [repAvgProj, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  calc
    ∑ h : G, ρ h (ρ g v) = ∑ h : G, ρ (h * g) v := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [map_mul, mul_apply_eq_comp]
    _ = ∑ h : G, ρ h v :=
      Fintype.sum_equiv (Equiv.mulRight g) _ _ fun _ => rfl

private theorem ker_repAvgProj_ne_bot [Fintype G] {ρ : G →* (V →ₗ[K] V)}
    (hnt : ∃ g : G, ρ g ≠ LinearMap.id) :
    LinearMap.ker (repAvgProj ρ) ≠ ⊥ := by
  obtain ⟨g₀, hg₀⟩ := hnt
  intro hbot
  apply hg₀
  ext v
  have hv : ρ g₀ v - v ∈ LinearMap.ker (repAvgProj ρ) := by
    rw [LinearMap.mem_ker, map_sub]
    have h1 : repAvgProj ρ (ρ g₀ v) = repAvgProj ρ v := by
      simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (repAvgProj_comp ρ g₀) v
    rw [h1, sub_self]
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hv
  exact hv

private theorem ker_repAvgProj_invariant [Fintype G] (ρ : G →* (V →ₗ[K] V))
    (g : G) {v : V} (hv : v ∈ LinearMap.ker (repAvgProj ρ)) :
    ρ g v ∈ LinearMap.ker (repAvgProj ρ) := by
  rw [LinearMap.mem_ker] at hv ⊢
  have h1 : repAvgProj ρ (ρ g v) = repAvgProj ρ v := by
    simpa only [LinearMap.comp_apply] using LinearMap.congr_fun (repAvgProj_comp ρ g) v
  rw [h1, hv]

/-- Matrix-coefficient map `u ↦ (g ↦ φ (ρ g⁻¹ u))` embedding an invariant subspace `U` into
`G → K` given a linear functional `φ : U →ₗ[K] K`. -/
private def matrixCoeffMap (ρ : G →* (V →ₗ[K] V)) {U : Submodule K V}
    (hU_inv : ∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) (φ : U →ₗ[K] K) :
    U →ₗ[K] (G → K) where
  toFun v g := φ ⟨ρ g⁻¹ v.val, hU_inv g⁻¹ v.val v.property⟩
  map_add' v₁ v₂ := by
    ext g
    have hadd : (⟨ρ g⁻¹ (v₁ + v₂).val, hU_inv g⁻¹ (v₁ + v₂).val (v₁ + v₂).property⟩ : U) =
        ⟨ρ g⁻¹ v₁.val, hU_inv g⁻¹ v₁.val v₁.property⟩ +
        ⟨ρ g⁻¹ v₂.val, hU_inv g⁻¹ v₂.val v₂.property⟩ :=
      Subtype.ext (map_add (ρ g⁻¹) v₁.val v₂.val)
    change φ ⟨ρ g⁻¹ (v₁ + v₂).val, _⟩ = φ _ + φ _
    rw [hadd, map_add]
  map_smul' c v := by
    ext g
    have hsm : (⟨ρ g⁻¹ (c • v).val, hU_inv g⁻¹ (c • v).val (c • v).property⟩ : U) =
        c • ⟨ρ g⁻¹ v.val, hU_inv g⁻¹ v.val v.property⟩ :=
      Subtype.ext (map_smul (ρ g⁻¹) c v.val)
    change φ ⟨ρ g⁻¹ (c • v).val, _⟩ = c • φ _
    rw [hsm, map_smul]

private theorem matrixCoeffMap_apply_one (ρ : G →* (V →ₗ[K] V)) {U : Submodule K V}
    (hU_inv : ∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) (φ : U →ₗ[K] K) (u : U) :
    matrixCoeffMap ρ hU_inv φ u 1 = φ u := by
  change φ ⟨ρ (1 : G)⁻¹ u.val, _⟩ = φ u
  congr 1
  apply Subtype.ext
  simp

private theorem matrixCoeffMap_range_le_groupAugSpace [Fintype G] [CharZero K]
    (ρ : G →* (V →ₗ[K] V)) {U : Submodule K V}
    (hU_ker : U ≤ LinearMap.ker (repAvgProj ρ))
    (hU_inv : ∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) (φ : U →ₗ[K] K) :
    LinearMap.range (matrixCoeffMap ρ hU_inv φ) ≤ groupAugSpace K G := by
  have hcardK : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rintro f ⟨u, rfl⟩
  rw [groupAugSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq]
  have hsum : (∑ g : G, matrixCoeffMap ρ hU_inv φ u g) =
      φ (∑ g : G, (⟨ρ g⁻¹ u.val, hU_inv g⁻¹ u.val u.property⟩ : U)) :=
    (map_sum φ _ _).symm
  rw [hsum]
  have hzero : (∑ g : G, (⟨ρ g⁻¹ u.val, hU_inv g⁻¹ u.val u.property⟩ : U)) = 0 := by
    apply Subtype.ext
    rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
    have hinv_sum : ∑ g : G, ρ g⁻¹ u.val = ∑ g : G, ρ g u.val :=
      Fintype.sum_equiv (Equiv.inv G) _ _ fun _ => rfl
    rw [hinv_sum]
    have hPu : repAvgProj ρ u.val = 0 := LinearMap.mem_ker.mp (hU_ker u.property)
    simp only [repAvgProj, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_zero] at hPu
    exact hPu.resolve_left (inv_ne_zero hcardK)
  rw [hzero, map_zero]

private theorem matrixCoeffMap_range_invariant (ρ : G →* (V →ₗ[K] V)) {U : Submodule K V}
    (hU_inv : ∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) (φ : U →ₗ[K] K) :
    ∀ (g : G) (f : G → K), f ∈ LinearMap.range (matrixCoeffMap ρ hU_inv φ) →
      (fun x => f (g⁻¹ * x)) ∈ LinearMap.range (matrixCoeffMap ρ hU_inv φ) := by
  rintro g _ ⟨u, rfl⟩
  refine ⟨⟨ρ g u.val, hU_inv g u.val u.property⟩, ?_⟩
  ext x
  change φ ⟨ρ x⁻¹ (ρ g u.val), _⟩ = φ ⟨ρ (g⁻¹ * x)⁻¹ u.val, _⟩
  congr 1
  apply Subtype.ext
  change ρ x⁻¹ (ρ g u.val) = ρ (g⁻¹ * x)⁻¹ u.val
  rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]

private theorem matrixCoeffMap_ker_eq_bot_of_simple (ρ : G →* (V →ₗ[K] V)) {U : Submodule K V}
    (hU_inv : ∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U)
    (hU_simple : ∀ U' : Submodule K V, U' ≤ U →
      (∀ (g : G) (v : V), v ∈ U' → ρ g v ∈ U') → U' = ⊥ ∨ U' = U)
    {φ : U →ₗ[K] K} {u₀ : U} (hφ_ne : φ u₀ ≠ 0) :
    LinearMap.ker (matrixCoeffMap ρ hU_inv φ) = ⊥ := by
  let Φ := matrixCoeffMap ρ hU_inv φ
  let Ksub : Submodule K V := (LinearMap.ker Φ).map U.subtype
  have hKsub_le : Ksub ≤ U := Submodule.map_subtype_le U (LinearMap.ker Φ)
  have hKsub_inv : ∀ (g : G) (v : V), v ∈ Ksub → ρ g v ∈ Ksub := by
    intro g v hv
    rw [Submodule.mem_map] at hv ⊢
    obtain ⟨u, hu_ker, rfl⟩ := hv
    refine ⟨⟨ρ g u.val, hU_inv g u.val u.property⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker] at hu_ker ⊢
    ext x
    change φ ⟨ρ x⁻¹ (ρ g u.val), _⟩ = 0
    have hmul : ρ x⁻¹ (ρ g u.val) = ρ (g⁻¹ * x)⁻¹ u.val := by
      rw [mul_inv_rev, inv_inv, map_mul, mul_apply_eq_comp]
    have heq : (⟨ρ x⁻¹ (ρ g u.val), hU_inv x⁻¹ (ρ g u.val) (hU_inv g u.val u.property)⟩ : U) =
        ⟨ρ (g⁻¹ * x)⁻¹ u.val, hU_inv (g⁻¹ * x)⁻¹ u.val u.property⟩ :=
      Subtype.ext hmul
    rw [heq]
    exact congrFun hu_ker (g⁻¹ * x)
  rcases hU_simple Ksub hKsub_le hKsub_inv with hbot | htop
  · rw [Submodule.eq_bot_iff]
    intro u hu
    have hu_mem : u.val ∈ Ksub := Submodule.mem_map_of_mem hu
    rw [hbot, Submodule.mem_bot] at hu_mem
    exact Subtype.ext hu_mem
  · exfalso
    have hu₀_in : u₀.val ∈ Ksub := htop.symm ▸ u₀.property
    rw [Submodule.mem_map] at hu₀_in
    obtain ⟨u, hu_ker, hu_eq⟩ := hu₀_in
    have hu_sub : u = u₀ := Subtype.ext hu_eq
    rw [hu_sub, LinearMap.mem_ker] at hu_ker
    have h1 : Φ u₀ 1 = 0 := congrFun hu_ker 1
    rw [matrixCoeffMap_apply_one] at h1
    exact hφ_ne h1

/-- Every nonzero finite-dimensional invariant subspace of `ker (repAvgProj ρ)` contains a
minimal (simple) nonzero invariant subspace. -/
private theorem exists_simple_subspace_of_ne_bot [Module.Finite K V]
    (ρ : G →* (V →ₗ[K] V)) {W₀ : Submodule K V} (hW₀_ne : W₀ ≠ ⊥)
    (hW₀_inv : ∀ (g : G) (v : V), v ∈ W₀ → ρ g v ∈ W₀) :
    ∃ U : Submodule K V, U ≠ ⊥ ∧ U ≤ W₀ ∧ (∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) ∧
      ∀ U' : Submodule K V, U' ≤ U → (∀ (g : G) (v : V), v ∈ U' → ρ g v ∈ U') →
        U' = ⊥ ∨ U' = U := by
  classical
  let invPred : ℕ → Prop := fun n =>
    ∃ U : Submodule K V, U ≠ ⊥ ∧ U ≤ W₀ ∧
      (∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) ∧ Module.finrank K U = n
  have hex : ∃ n : ℕ, invPred n :=
    ⟨Module.finrank K W₀, W₀, hW₀_ne, le_rfl, hW₀_inv, rfl⟩
  obtain ⟨U, hU_ne, hU_le, hU_inv, hU_dim⟩ := Nat.find_spec hex
  refine ⟨U, hU_ne, hU_le, hU_inv, fun U' hU'_le hU'_inv => ?_⟩
  by_cases hU'_bot : U' = ⊥
  · exact Or.inl hU'_bot
  · right
    have hle_dim : Module.finrank K U ≤ Module.finrank K U' := by
      rw [hU_dim]
      exact Nat.find_min' hex ⟨U', hU'_bot, le_trans hU'_le hU_le, hU'_inv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hU'_le hle_dim

end RepEquivalence

/-- Equivalence with Gowers's representation-theoretic definition: `G` is `d`-quasirandom iff every
nontrivial finite-dimensional `K`-representation of `G` has dimension at least `d`. -/
theorem isQuasirandomGroup_iff_forall_nontrivial_rep {d : ℕ} {G : Type u} [Group G] [Fintype G] :
    IsQuasirandomGroup d G ↔
      ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
        (V : Type u) [AddCommGroup V] [Module K V] [Module.Finite K V]
        (ρ : G →* (V →ₗ[K] V)), (∃ g : G, ρ g ≠ LinearMap.id) → d ≤ Module.finrank K V := by
  constructor
  · -- Forward: embed a minimal invariant subspace of `ker (repAvgProj ρ)` into `groupAugSpace K G`
    intro hG K _ _ _ V _ _ _ ρ hnt
    classical
    obtain ⟨U, hU_ne, hU_ker, hU_inv, hU_simple⟩ :=
      exists_simple_subspace_of_ne_bot ρ (ker_repAvgProj_ne_bot hnt) (ker_repAvgProj_invariant ρ)
    obtain ⟨u₀_val, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    let u₀ : U := ⟨u₀_val, hu₀_mem⟩
    let bU := Module.Basis.ofVectorSpace K U
    have hu₀_sub_ne : u₀ ≠ 0 := fun h => hu₀_ne (congrArg Subtype.val h)
    have hcoord_ex : ∃ i, bU.coord i u₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu₀_sub_ne
      apply bU.repr.injective
      ext i
      rw [map_zero, FunLike.coe_zero, Pi.zero_apply]
      exact hall i
    obtain ⟨i₀, hφ_ne⟩ := hcoord_ex
    let Φ := matrixCoeffMap ρ hU_inv (bU.coord i₀)
    have hΦ_ne_bot : LinearMap.range Φ ≠ ⊥ := by
      intro hbot
      have hmem : Φ u₀ ∈ LinearMap.range Φ := ⟨u₀, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 : Φ u₀ 1 = 0 := congrFun hmem 1
      rw [matrixCoeffMap_apply_one] at h1
      exact hφ_ne h1
    have hΦ_ker : LinearMap.ker Φ = ⊥ :=
      matrixCoeffMap_ker_eq_bot_of_simple ρ hU_inv hU_simple hφ_ne
    have hd_le : d ≤ Module.finrank K (LinearMap.range Φ) :=
      hG K (LinearMap.range Φ) hΦ_ne_bot
        (matrixCoeffMap_range_le_groupAugSpace ρ hU_ker hU_inv _)
        (matrixCoeffMap_range_invariant ρ hU_inv _)
    calc
      d ≤ Module.finrank K (LinearMap.range Φ) := hd_le
      _ = Module.finrank K U := LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hΦ_ker)
      _ ≤ Module.finrank K V := Submodule.finrank_le U
  · -- Backward: restrict the left-translation representation to `W ≤ groupAugSpace K G`
    intro hrep K _ _ _ W hW hAug hInv
    let ρ : G →* (W →ₗ[K] W) :=
      { toFun := fun g => (leftTranslateHom (K := K) g).restrict fun f hf => hInv g f hf
        map_one' := by
          ext ⟨f, hf⟩ x
          simp [leftTranslateHom]
        map_mul' := fun g₁ g₂ => by
          ext ⟨f, hf⟩ x
          simp [leftTranslateHom, mul_assoc] }
    have hnt : ∃ g : G, ρ g ≠ LinearMap.id := by
      by_contra hall
      push Not at hall
      obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hconst : ∀ g : G, f g = f 1 := fun g => by
        have hfg := congrArg (fun T : W →ₗ[K] W => (T ⟨f, hf_mem⟩).val 1) (hall g⁻¹)
        simpa [ρ, leftTranslateHom] using hfg
      have hsum0 : ∑ g : G, f g = 0 := hAug hf_mem
      have hsum_eq : ∑ g : G, f g = (Fintype.card G : K) * f 1 := by
        calc
          ∑ g : G, f g = ∑ _g : G, f 1 := Finset.sum_congr rfl fun g _ => hconst g
          _ = (Fintype.card G : K) * f 1 := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_eq, mul_eq_zero] at hsum0
      have hf1 : f 1 = 0 := hsum0.resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      apply hf_ne
      ext g
      rw [hconst g, hf1, Pi.zero_apply]
    exact hrep K W ρ hnt

/-! ### Quotients, Permutation Ceilings, and Abelian Collapse -/

/-- Surjective homomorphisms preserve `d`-quasirandomness (`PSL₂(F)` and all simple quotients). -/
theorem IsQuasirandomGroup.of_surjective {d : ℕ} {G : Type u} {H : Type v}
    [Group G] [Fintype G] [Group H] [Fintype H]
    {φ : G →* H} (hφ : Function.Surjective φ) (hG : IsQuasirandomGroup d G) :
    IsQuasirandomGroup d H := by
  intro K _ _ _ W hW hAug hInv
  let pull : (H → K) →ₗ[K] (G → K) :=
    { toFun := fun f g => f (φ g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull_inj : Function.Injective pull := by
    intro f₁ f₂ hEq
    ext y
    obtain ⟨x, rfl⟩ := hφ y
    exact congrFun hEq x
  let W' : Submodule K (G → K) := W.map pull
  have hW'_ne : W' ≠ ⊥ := by
    intro hbot
    obtain ⟨f, hf_mem, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have hmem : pull f ∈ W' := Submodule.mem_map_of_mem hf_mem
    rw [hbot, Submodule.mem_bot] at hmem
    exact hf_ne (hpull_inj (hmem.trans (map_zero pull).symm))
  -- Pulling back along a surjective homomorphism multiplies sums by `|ker φ|`
  have hW'_aug : W' ≤ groupAugSpace K G := by
    rintro _ ⟨f, hf_mem, rfl⟩
    rw [groupAugSpace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
      Set.mem_ofPred_eq]
    classical
    have hfib : ∀ y : H, #{x : G | φ x = y} = #{x : G | φ x = 1} := by
      intro y
      obtain ⟨g₀, rfl⟩ := hφ y
      refine Finset.card_bij (fun x _ => g₀⁻¹ * x) ?_ (fun _ _ _ _ => mul_left_cancel) ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [map_mul, map_inv, hx, inv_mul_cancel]
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨g₀ * z, ?_, by rw [inv_mul_cancel_left]⟩
        simp [map_mul, hz]
    have hsum : ∑ x : G, f (φ x) = (#{x : G | φ x = 1} : K) * ∑ y : H, f y := by
      calc
        ∑ x : G, f (φ x) = ∑ y : H, ∑ x ∈ Finset.univ.filter (fun x : G => φ x = y), f (φ x) :=
          (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
        _ = ∑ y : H, ∑ _x ∈ Finset.univ.filter (fun x : G => φ x = y), f y :=
          Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x hx => by
            rw [(Finset.mem_filter.mp hx).right]
        _ = ∑ y : H, (#{x : G | φ x = 1} : K) * f y :=
          Finset.sum_congr rfl fun y _ => by
            rw [Finset.sum_const, hfib y, nsmul_eq_mul]
        _ = (#{x : G | φ x = 1} : K) * ∑ y : H, f y := (Finset.mul_sum _ _ _).symm
    have hfy : ∑ y : H, f y = 0 := hAug hf_mem
    change ∑ x : G, f (φ x) = 0
    rw [hsum, hfy, mul_zero]
  have hW'_inv : ∀ (g : G) (f' : G → K), f' ∈ W' → (fun x => f' (g⁻¹ * x)) ∈ W' := by
    rintro g _ ⟨f, hf_mem, rfl⟩
    refine ⟨fun y => f ((φ g)⁻¹ * y), hInv (φ g) f hf_mem, ?_⟩
    ext x
    simp [pull, map_mul, map_inv]
  have hd_le : d ≤ Module.finrank K W' := hG K W' hW'_ne hW'_aug hW'_inv
  have hdim_eq : Module.finrank K W' = Module.finrank K W := by
    have heq : LinearMap.range (pull.comp W.subtype) = W' := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    rw [← heq]
    exact LinearMap.finrank_range_of_inj (hpull_inj.comp Subtype.val_injective)
  rw [← hdim_eq]
  exact hd_le

/-- Two-point alternating function `1_a - 1_b` has sum `0` over any finite type. -/
private theorem sum_indicator_sub_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {K : Type*} [Ring K] {a b : α} (hab : a ≠ b) :
    ∑ x : α, (if x = a then (1 : K) else if x = b then -1 else 0) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b,
      (if x = a then (1 : K) else if x = b then -1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxb : x ≠ b := (Finset.mem_erase.mp hx).left
    have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).right).left
    simp [hxa, hxb]
  simp [hab.symm, hrest]

/-- Every nontrivial permutation representation `act : G →* Equiv.Perm α` yields a nontrivial
representation on `groupAugSpace ℂ α` of dimension `|α| - 1`, giving the upper bound
`d ≤ |α| - 1` on quasirandomness. -/
theorem IsQuasirandomGroup.le_card_sub_one_of_nontrivial_permRep {d : ℕ}
    {G : Type u} [Group G] [Fintype G] {α : Type u} [Fintype α]
    (hG : IsQuasirandomGroup d G) (act : G →* Equiv.Perm α)
    (hnt : ∃ (g : G) (x : α), act g⁻¹ x ≠ x) :
    d ≤ Fintype.card α - 1 := by
  classical
  rw [isQuasirandomGroup_iff_forall_nontrivial_rep] at hG
  let V := groupAugSpace ℂ α
  have hinv : ∀ (g : G) (f : α → ℂ), f ∈ V → (fun p => f (act g⁻¹ p)) ∈ V := fun g f hf =>
    (Fintype.sum_equiv (act g⁻¹) _ _ fun _ => rfl).trans hf
  let ρ : G →* (V →ₗ[ℂ] V) :=
    { toFun := fun g =>
        { toFun := fun f => ⟨fun p => f.val (act g⁻¹ p), hinv g f.val f.property⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by
        ext f p
        simp
      map_mul' := fun g₁ g₂ => by
        ext f p
        simp [mul_inv_rev] }
  -- A two-point alternating function `1_{p₀} - 1_{act g⁻¹ p₀}` witnesses nontriviality of `ρ`
  have hρ_nt : ∃ g : G, ρ g ≠ LinearMap.id := by
    obtain ⟨g, p₀, hp₀⟩ := hnt
    refine ⟨g, fun hEq => ?_⟩
    let p₁ : α := act g⁻¹ p₀
    let f : α → ℂ := fun p => if p = p₀ then 1 else if p = p₁ then -1 else 0
    have hf_mem : f ∈ V := sum_indicator_sub_eq_zero hp₀.symm
    have hval := congrArg (fun T : V →ₗ[ℂ] V => (T ⟨f, hf_mem⟩).val p₀) hEq
    change f p₁ = f p₀ at hval
    have hfp1 : f p₁ = -1 := by simp only [f, p₁, hp₀, ite_false, ite_true]
    have hfp0 : f p₀ = 1 := by simp only [f, ite_true]
    rw [hfp1, hfp0] at hval
    norm_num at hval
  have hle := hG ℂ V ρ hρ_nt
  rwa [finrank_groupAugSpace] at hle

/-- Unit-exact abelian collapse: no nontrivial finite abelian group is `2`-quasirandom. -/
theorem not_isQuasirandomGroup_two_of_commGroup (G : Type u)
    [CommGroup G] [Fintype G] [Nontrivial G] :
    ¬ IsQuasirandomGroup 2 G := by
  intro hG
  obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
  have hofMul_ne : Additive.ofMul g₀ ≠ 0 := fun h => hg₀ (Additive.ofMul.injective h)
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hofMul_ne
  let f : G → ℂ := fun g => ψ (Additive.ofMul g)
  let W : Submodule ℂ (G → ℂ) := Submodule.span ℂ {f}
  have hf_ne : f ≠ 0 := fun h0 => (one_ne_zero : (1 : ℂ) ≠ 0) <| by
    simpa only [f, ofMul_one, AddChar.map_zero_eq_one, Pi.zero_apply] using congrFun h0 1
  have hW_ne : W ≠ ⊥ := fun hbot =>
    hf_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton f)))
  have hW_aug : W ≤ groupAugSpace ℂ G := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    change ∑ g : G, ψ (Additive.ofMul g) = 0
    have hψ_ne : ψ ≠ 0 := fun h0 => hψ <| by
      rw [h0]
      rfl
    simpa only [Fintype.sum_equiv Additive.ofMul _ (fun a => ψ a) fun _ => rfl] using
      AddChar.sum_eq_zero_iff_ne_zero.mpr hψ_ne
  have hW_inv : ∀ (g : G) (v : G → ℂ), v ∈ W → (fun x => v (g⁻¹ * x)) ∈ W := by
    intro g v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    obtain ⟨c, rfl⟩ := hv
    refine ⟨c * ψ (Additive.ofMul g⁻¹), funext fun x => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, f, ofMul_mul, AddChar.map_add_eq_mul]
    ring
  have hdim_le : Module.finrank ℂ W ≤ 1 := (finrank_span_singleton hf_ne).le
  have htwo_le : 2 ≤ Module.finrank ℂ W := hG ℂ W hW_ne hW_aug hW_inv
  omega

/-- Every `2`-quasirandom finite group is perfect (`[G, G] = G`). -/
theorem commutator_eq_top_of_isQuasirandomGroup_two {G : Type u} [Group G] [Fintype G]
    (hG : IsQuasirandomGroup 2 G) :
    commutator G = ⊤ := by
  classical
  by_contra hne
  have hnt : Nontrivial (G ⧸ commutator G) := by
    have hex : ∃ g : G, g ∉ commutator G := by
      by_contra hall
      push Not at hall
      exact hne (eq_top_iff.mpr fun x _ => hall x)
    obtain ⟨g, hg⟩ := hex
    refine ⟨⟨QuotientGroup.mk g, 1, fun heq => hg ((QuotientGroup.eq_one_iff g).mp heq)⟩⟩
  let commInst : CommGroup (G ⧸ commutator G) :=
    { (inferInstance : Group (G ⧸ commutator G)) with
      mul_comm := fun x y => by
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
        change QuotientGroup.mk (a * b) = QuotientGroup.mk (b * a)
        rw [QuotientGroup.eq]
        have hcomm : (a * b)⁻¹ * (b * a) = (@commutatorElement G _).bracket b⁻¹ a⁻¹ := by
          simp [commutatorElement_def, mul_assoc]
        rw [hcomm]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹) }
  have hQ : IsQuasirandomGroup 2 (G ⧸ commutator G) :=
    hG.of_surjective (QuotientGroup.mk'_surjective (commutator G))
  exact @not_isQuasirandomGroup_two_of_commGroup (G ⧸ commutator G) commInst _ hnt hQ

/-! ### Linear Independence of Joint Eigenvectors -/

/-- Nonzero joint eigenvectors for pairwise distinct characters of a family of endomorphisms are
linearly independent over `K`. -/
theorem linearIndependent_of_joint_eigenvectors {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] {α : Type*} {I : Type*}
    (T : α → (V →ₗ[K] V)) (χ : I → α → K) (v : I → V)
    (hv_ne : ∀ i : I, v i ≠ 0)
    (hv_eig : ∀ (i : I) (a : α), T a (v i) = χ i a • v i)
    (hχ_inj : Function.Injective χ) :
    LinearIndependent K v := by
  classical
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _ _ hi
    exact absurd hi (Finset.notMem_empty _)
  | @insert i₀ s hi₀ ih =>
    intro c hc
    -- Eliminate `v i₀` by applying `T a' - χ i₀ a' • id` for an `a'` separating `χ i₀` from `χ j`
    have hc_all_s : ∀ j ∈ s, c j = 0 := by
      intro j hj
      have hij' : i₀ ≠ j := fun h => hi₀ (h ▸ hj)
      have hex_a' : ∃ a' : α, χ i₀ a' ≠ χ j a' := by
        by_contra hall
        push Not at hall
        exact hij' (hχ_inj (funext hall))
      obtain ⟨a', ha'⟩ := hex_a'
      have hcomb' : ∑ k ∈ s, (c k * (χ k a' - χ i₀ a')) • v k = 0 := by
        have hT := congrArg (T a') hc
        rw [map_sum, map_zero, Finset.sum_insert hi₀, map_smul, hv_eig i₀ a'] at hT
        have hscaled := congrArg (fun x => χ i₀ a' • x) hc
        rw [smul_zero, Finset.smul_sum, Finset.sum_insert hi₀] at hscaled
        have hdiff : (c i₀ • (χ i₀ a' • v i₀) + ∑ x ∈ s, T a' (c x • v x)) -
            (χ i₀ a' • (c i₀ • v i₀) + ∑ x ∈ s, χ i₀ a' • (c x • v x)) = 0 := by
          rw [hT, hscaled, sub_self]
        have hcancel : c i₀ • (χ i₀ a' • v i₀) = χ i₀ a' • (c i₀ • v i₀) := by
          rw [smul_smul, smul_smul, mul_comm]
        rw [hcancel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hdiff
        rw [← hdiff]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, hv_eig k a', smul_smul, smul_smul, ← sub_smul]
        congr 1
        ring
      exact (mul_eq_zero.mp (ih _ hcomb' j hj)).resolve_right (sub_ne_zero.mpr ha'.symm)
    have hci₀ : c i₀ = 0 := by
      rw [Finset.sum_insert hi₀,
        Finset.sum_eq_zero fun j hj => by rw [hc_all_s j hj, zero_smul], add_zero] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hv_ne i₀)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hci₀
    · exact hc_all_s i his

end Cslib.GroupTheory
