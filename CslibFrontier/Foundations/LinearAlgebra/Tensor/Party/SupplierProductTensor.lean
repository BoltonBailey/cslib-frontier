/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierIsomorphism
import Cslib.Foundations.Data.Fin.Tuple
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductSectors

/-!
# Product of exterior sector tensors on complementary summands

Splitting the copied ambient space into the copies of its two summands factors each
sector tensor, up to mutual restriction. Each factor keeps its own tensor parties.

## Main definitions

* `summandSuppliers` embeds two supplier families into a product of spaces.

## Main results

* `supplierSector_productSummands` factors a sector on the two complementary summands.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Exterior price rules][OpenAI2026HamiltonianPermanent]
-/

public section

open Module

namespace Cslib.PartyTensor
variable {K : Type*} {E H : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup H] [Module K H] {n m : ℕ}

private noncomputable def splitIndexEquiv (α : Fin (n + m) → Type) (k : Fin (n + m)) :
    α k ≃ ((j : {i : Fin n // i.castAdd m = k}) → α (j.val.castAdd m)) ×
      ((j : {i : Fin m // i.natAdd n = k}) → α (j.val.natAdd n)) :=
  let F (k : Fin (n + m)) := ((j : {i : Fin n // i.castAdd m = k}) → α (j.val.castAdd m)) ×
    ((j : {i : Fin m // i.natAdd n = k}) → α (j.val.natAdd n))
  let pack (k : Fin (n + m)) (x : α k) : F k :=
    ((fun j : {i : Fin n // i.castAdd m = k} => j.property.symm ▸ x),
      (fun j : {i : Fin m // i.natAdd n = k} => j.property.symm ▸ x))
  Equiv.ofBijective (pack k) (by
    refine Fin.addCases (motive := fun k => Function.Bijective (pack k)) ?_ ?_ k
    · intro u
      refine ⟨fun _ _ he => congrFun (congrArg Prod.fst he) ⟨u, rfl⟩,
        fun x => ⟨x.1 ⟨u, rfl⟩, ?_⟩⟩
      apply Prod.ext <;> funext ⟨j, hj⟩
      · have he : j = u := Fin.castAdd_injective _ _ hj
        subst j
        rfl
      · exact absurd hj.symm (Fin.castAdd_ne_natAdd u j)
    · intro v
      refine ⟨fun _ _ he => congrFun (congrArg Prod.snd he) ⟨v, rfl⟩,
        fun x => ⟨x.2 ⟨v, rfl⟩, ?_⟩⟩
      apply Prod.ext <;> funext ⟨j, hj⟩
      · exact absurd hj (Fin.castAdd_ne_natAdd j v)
      · have he : j = v := Fin.natAdd_injective _ _ hj
        subst j
        rfl)

variable [FiniteDimensional K E] [FiniteDimensional K H]

/-- On complementary summands the exterior tensor is equivalent to the product of the separate
sector tensors, with each factor pushed to its own parties. -/
private theorem exteriorSectorTensor_productSummands {Z : Fin (n + m) → Type*}
    [∀ i, AddCommGroup (Z i)] [∀ i, Module K (Z i)] [∀ i, FiniteDimensional K (Z i)]
    (A : ∀ i : Fin n, Z (i.castAdd m) →ₗ[K] E) (B : ∀ i : Fin m, Z (i.natAdd n) →ₗ[K] H)
    (C : ∀ i, Z i →ₗ[K] E × H)
    (hA : ∀ i, C (i.castAdd m) = (LinearMap.inl K E H).comp (A i))
    (hB : ∀ i, C (i.natAdd n) = (LinearMap.inr K E H).comp (B i))
    (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K) (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K)
    (p : Fin (n + m) → ℕ) :
    AntisymmRel (· ≤ ·) (exteriorSectorTensor C p (productVolume v w))
      (push (Fin.castAdd m) (exteriorSectorTensor A (fun i => p (i.castAdd m)) v) *
       push (Fin.natAdd n) (exteriorSectorTensor B (fun i => p (i.natAdd n)) w)) := by
  let U := exteriorSectorTensor C p (productVolume v w)
  refine antisymmRel_of_equiv (splitIndexEquiv U.Index) ?_
  intro x
  exact exteriorSectorForm_productSummands A B C hA hB v w p
    (fun i => finBasis K (⋀[K]^(p i) (Z i)) (x i))

/-- The list supplying the two summands from separate parties. -/
@[expose] def summandSuppliers (A : Fin n → Submodule K E) (B : Fin m → Submodule K H) :
    Fin (n + m) → Submodule K (E × H) :=
  Fin.append (fun i => (A i).map (LinearMap.inl K E H))
    (fun j => (B j).map (LinearMap.inr K E H))

/-- The copied sector on complementary summands has the restriction class of the product
of its two copied sectors at their corresponding parties. -/
theorem supplierSector_productSummands [Nonempty (Fin (n + m))]
    (A : Fin n → Submodule K E) (B : Fin m → Submodule K H) (k : ℕ) (p : Fin (n + m) → ℕ)
    (u : ⋀[K]^(finrank K (Fin k → E × H)) (Fin k → E × H) ≃ₗ[K] K)
    (v : ⋀[K]^(finrank K (Fin k → E)) (Fin k → E) ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K (Fin k → H)) (Fin k → H) ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (supplierSector (summandSuppliers A B) k p u)
      (push (Fin.castAdd m) (supplierSector A k (fun i => p (i.castAdd m)) v) *
       push (Fin.natAdd n) (supplierSector B k (fun i => p (i.natAdd n)) w)) := by
  let D := summandSuppliers A B
  let a (i : Fin n) := (LinearMap.fst K E H).comp (D (i.castAdd m)).subtype
  let b (i : Fin m) := (LinearMap.snd K E H).comp (D (i.natAdd n)).subtype
  let c (i) := (D i).subtype.compLeft (Fin k)
  let e : (Fin k → E × H) ≃ₗ[K] (Fin k → E) × (Fin k → H) :=
    { Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => E) (fun _ => H) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L (i : Fin n) := (a i).compLeft (Fin k)
  let R (i : Fin m) := (b i).compLeft (Fin k)
  have hl (i : Fin n) : (a i).range = A i := by
    simp [a, D, summandSuppliers, LinearMap.range_comp]
  have hr (i : Fin m) : (b i).range = B i := by
    simp [b, D, summandSuppliers, LinearMap.range_comp]
  have hL (i : Fin n) : e.toLinearMap.comp (c (i.castAdd m)) =
      (LinearMap.inl K _ _).comp (L i) := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> funext t
    · rfl
    · have hsub : D (i.castAdd m) ≤ (A i).prod (⊥ : Submodule K H) := by
        simp [D, summandSuppliers]
      exact (hsub (x t).property).2
  have hR (i : Fin m) : e.toLinearMap.comp (c (i.natAdd n)) =
      (LinearMap.inr K _ _).comp (R i) := by
    apply LinearMap.ext
    intro x
    apply Prod.ext <;> funext t
    · have hsub : D (i.natAdd n) ≤ (⊥ : Submodule K E).prod (B i) := by
        simp [D, summandSuppliers]
      exact (hsub (x t).property).1
    · rfl
  refine (exteriorSectorTensor_postcomp_equiv e c p u (productVolume v w)).symm.trans ?_
  refine (exteriorSectorTensor_productSummands L R (fun i => e.toLinearMap.comp (c i))
    hL hR v w p).trans ?_
  have l := exteriorSectorTensor_compLeft_equiv_supplierSector A a hl k
    (fun i => p (i.castAdd m)) v
  have r := exteriorSectorTensor_compLeft_equiv_supplierSector B b hr k
    (fun i => p (i.natAdd n)) w
  exact antisymmRel_mul (l.image (monotone_push _)) (r.image (monotone_push _))

end Cslib.PartyTensor
