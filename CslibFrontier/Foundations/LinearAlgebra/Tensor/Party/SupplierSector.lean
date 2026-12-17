/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Order.Antisymmetrization

/-!
# Coordinate tensors of multilinear forms and exterior sectors for supplier spaces

Evaluating a multilinear form on lists of local vectors gives a party tensor (`multilinearTensor`),
and expanding in local bases restricts the coordinate tensor (`multilinearTensor_le_basis`).

Map each fixed-degree exterior power into a common exterior algebra, multiply in supplier
order, project to degree `finrank K E`, and apply a volume form. This degree is the top degree
when the ambient space is finite-dimensional. For infinite-dimensional `E`, the general form
projects to degree zero. The supplier-space construction uses a finite-dimensional ambient
space. On `h` copies its local input at supplier `i` is the degree-`pᵢ` exterior power
of `Fin h → Aᵢ`.
Substituting local linear maps gives a restriction of the resulting party tensor. This
allows linear maps and inclusions of their images to represent the same sector
[OpenAI2026HamiltonianPermanent, Section 8].

## Main results

* `Cslib.PartyTensor.multilinearTensor_le_basis`: evaluating on local lists restricts the basis
  coordinate tensor.
* `Cslib.PartyTensor.exteriorSectorTensor_comp_le`: precomposing the supplier maps restricts the
  sector tensor.
* `Cslib.PartyTensor.exteriorSectorTensor_equiv_range`: factoring through the ranges gives
  mutually restricting tensors.
* `Cslib.PartyTensor.supplierSector_mono`: enlarging supplier spaces can only enlarge the tensor
  in the restriction preorder.
* `Cslib.PartyTensor.exteriorSectorTensor_compLeft_equiv_supplierSector`: copies of linear maps
  onto the supplier spaces give a sector equivalent to the supplier sector.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8][OpenAI2026HamiltonianPermanent]
-/

public section

open Module

namespace Cslib.PartyTensor

section Multilinear

variable {K : Type*} [CommSemiring K]

/-- The coordinate tensor of a multilinear form on lists of local input vectors. -/
@[expose] def multilinearTensor {ι : Type} {X : ι → Type*} [∀ i, AddCommMonoid (X i)]
    [∀ i, Module K (X i)] {α : ι → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (F : MultilinearMap (RingHom.id K) X K) (a : ∀ i, α i → X i) : PartyTensor K ι where
  Index := α
  entry x := F fun i => a i (x i)

/-- Evaluating a multilinear form on local lists restricts its tensor in local bases. -/
theorem multilinearTensor_le_basis {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    [∀ i, AddCommMonoid (X i)] [∀ i, Module K (X i)] {α β : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (F : MultilinearMap (RingHom.id K) X K) (a : ∀ i, α i → X i) (b : ∀ i, Basis (β i) K (X i)) :
    multilinearTensor F a ≤ multilinearTensor F (fun i => b i) := by
  refine ⟨⟨fun i => Matrix.of fun u v => (b i).repr (a i u) v⟩, funext fun x => ?_⟩
  symm
  change F (fun i => a i (x i)) = ∑ z : ∀ i, β i,
    (∏ i, (b i).repr (a i (x i)) (z i)) * F (fun i => b i (z i))
  calc
    _ = F (fun i => ∑ j, (b i).repr (a i (x i)) j • b i j) := by simp only [Basis.sum_repr]
    _ = _ := by rw [F.map_sum]; simp only [F.map_smul_univ, RingHom.id_apply, smul_eq_mul]

end Multilinear

variable {K : Type*} [Field K]

variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module K E]
variable {X : Fin n → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]

/-- The fixed-degree exterior sector form, projected to `finrank K E` before applying the given
volume form. This is the top-degree projection for finite-dimensional `E`. -/
@[expose] noncomputable def exteriorSectorForm
    (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ)
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    MultilinearMap (RingHom.id K) (fun i => ⋀[K]^(p i) (X i)) K :=
  let G := fun j : ℕ => ⋀[K]^j E
  let top := (DFinsupp.lapply (finrank K E)).comp (DirectSum.decomposeLinearEquiv G).toLinearMap
  (vol.toLinearMap.comp top).compMultilinearMap <|
    (MultilinearMap.mkPiAlgebraFin K n (ExteriorAlgebra K E)).compLinearMap
      fun i => (G (p i)).subtype.comp (exteriorPower.map (p i) (A i))

/-- Substitution of local linear maps commutes with forming the exterior sector. -/
theorem exteriorSectorForm_comp {W : Fin n → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (A : ∀ i, X i →ₗ[K] E) (f : ∀ i, W i →ₗ[K] X i) (p : Fin n → ℕ)
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    exteriorSectorForm (fun i => (A i).comp (f i)) p vol =
      (exteriorSectorForm A p vol).compLinearMap (fun i => exteriorPower.map (p i) (f i)) := by
  ext x
  simp [exteriorSectorForm]

/-- A sector form vanishes unless the input degrees sum to the projection degree `finrank K E`. -/
theorem exteriorSectorForm_eq_zero (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ)
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) (h : ∑ i, p i ≠ finrank K E) :
    exteriorSectorForm A p vol = 0 := by
  ext x
  let v (i : Fin n) := exteriorPower.map (p i) (A i) (x i)
  have hw := SetLike.list_prod_ofFn_mem_graded (A := fun j : ℕ => ⋀[K]^j E) p
    (fun i => (v i : ExteriorAlgebra K E)) (fun i => (v i).property)
  rw [List.sum_ofFn] at hw
  have hz := DirectSum.decompose_of_mem_ne (fun j : ℕ => ⋀[K]^j E) hw h
  exact (congrArg vol (Subtype.ext hz)).trans (map_zero vol)

variable [∀ i, FiniteDimensional K (X i)]

/-- The sector tensor in finite bases of the local exterior powers. -/
@[expose] noncomputable def exteriorSectorTensor
    (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ)
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) : PartyTensor K (Fin n) :=
  multilinearTensor (exteriorSectorForm A p vol) (fun i => finBasis K (⋀[K]^(p i) (X i)))

/-- Precomposing suppliers by arbitrary linear maps restricts their sector tensor. -/
theorem exteriorSectorTensor_comp_le {W : Fin n → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] [∀ i, FiniteDimensional K (W i)]
    (A : ∀ i, X i →ₗ[K] E) (f : ∀ i, W i →ₗ[K] X i) (p : Fin n → ℕ)
    (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    exteriorSectorTensor (fun i => (A i).comp (f i)) p vol ≤ exteriorSectorTensor A p vol := by
  unfold exteriorSectorTensor
  rw [exteriorSectorForm_comp]
  exact multilinearTensor_le_basis _ (fun i j =>
    exteriorPower.map (p i) (f i) (finBasis K (⋀[K]^(p i) (W i)) j)) _

/-- A local map and the inclusion of its image give mutually restricting exterior sectors. -/
theorem exteriorSectorTensor_equiv_range
    (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ) (vol : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (exteriorSectorTensor A p vol)
      (exteriorSectorTensor (fun i => (LinearMap.range (A i)).subtype) p vol) := by
  let R := fun i => (LinearMap.range (A i)).subtype
  let f := fun i => (A i).rangeRestrict
  choose g hg using fun i => (f i).exists_rightInverse_of_surjective (A i).range_rangeRestrict
  refine ⟨exteriorSectorTensor_comp_le R f p vol, ?_⟩
  have he (i) : (A i).comp (g i) = R i := by
    change ((R i).comp (f i)).comp (g i) = _
    rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]
  simpa only [he, R] using exteriorSectorTensor_comp_le A g p vol

/-- The `h`-copy sector of a list of subspaces, with one party for each supplier. -/
@[expose] noncomputable def supplierSector [FiniteDimensional K E] (A : Fin n → Submodule K E)
    (h : ℕ) (p : Fin n → ℕ) (vol : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K) :
    PartyTensor K (Fin n) :=
  exteriorSectorTensor (fun i => LinearMap.piMap (fun _ : Fin h => (A i).subtype)) p vol

/-- The input at supplier `i` has the binomial dimension for `h` copies of its subspace. -/
theorem card_supplierSector_index [FiniteDimensional K E] (A : Fin n → Submodule K E)
    (h : ℕ) (p : Fin n → ℕ) (vol : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K)
    (i : Fin n) :
    Fintype.card ((supplierSector A h p vol).Index i) = (h * finrank K (A i)).choose (p i) := by
  change Fintype.card (Fin (finrank K (⋀[K]^(p i) (Fin h → A i)))) = _
  simp [Module.finrank_pi_fintype]

/-- Any nonzero coordinate of an `h`-copy sector uses exactly `h dim E` degrees. -/
theorem sum_degree_of_supplierSector_ne_zero [FiniteDimensional K E] (A : Fin n → Submodule K E)
    (h : ℕ) (p : Fin n → ℕ) (vol : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K)
    (x : ∀ i, (supplierSector A h p vol).Index i) (hx : (supplierSector A h p vol).entry x ≠ 0) :
    ∑ i, p i = h * finrank K E := by
  contrapose! hx
  have hd : ∑ i, p i ≠ finrank K (Fin h → E) := by simpa [Module.finrank_pi_fintype] using hx
  change exteriorSectorForm _ p vol _ = 0
  rw [exteriorSectorForm_eq_zero _ _ _ hd]
  rfl

/-- Enlarging supplier spaces can only enlarge their sector in the tensor restriction order. -/
theorem supplierSector_mono [FiniteDimensional K E] {A B : Fin n → Submodule K E}
    (hAB : ∀ i, A i ≤ B i) (h : ℕ) (p : Fin n → ℕ)
    (vol : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K) :
    supplierSector A h p vol ≤ supplierSector B h p vol :=
  exteriorSectorTensor_comp_le (fun i => LinearMap.piMap (fun _ : Fin h => (B i).subtype))
    (fun i => LinearMap.piMap (fun _ : Fin h => Submodule.inclusion (hAB i))) p vol

/-- Copies of linear maps onto the subspaces `A i` and copies of the inclusions of the `A i`
give mutually restricting sector tensors. -/
theorem exteriorSectorTensor_compLeft_equiv_supplierSector [FiniteDimensional K E]
    (A : Fin n → Submodule K E) (f : ∀ i, X i →ₗ[K] E) (hA : ∀ i, (f i).range = A i) (h : ℕ)
    (p : Fin n → ℕ) (vol : ⋀[K]^(finrank K (Fin h → E)) (Fin h → E) ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (exteriorSectorTensor (fun i => (f i).compLeft (Fin h)) p vol)
      (supplierSector A h p vol) := by
  let a (i) := (f i).compLeft (Fin h)
  let b (i) := (A i).subtype.compLeft (Fin h)
  have he : (fun i => (a i).range) = (fun i => (b i).range) := by
    funext i
    simp only [a, b, LinearMap.range_compLeft, Submodule.range_subtype, hA]
  refine (exteriorSectorTensor_equiv_range a p vol).trans ?_
  have ht := congrArg (fun U : Fin n → Submodule K (Fin h → E) =>
    exteriorSectorTensor (fun i => (U i).subtype) p vol) he
  exact ht ▸ (exteriorSectorTensor_equiv_range b p vol).symm

end Cslib.PartyTensor
