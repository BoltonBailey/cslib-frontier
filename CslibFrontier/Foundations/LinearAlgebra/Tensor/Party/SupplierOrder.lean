/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierExteriorValue
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierProductSectors
import Mathlib.LinearAlgebra.ExteriorAlgebra.Product

/-!
# Exterior values on finite supplier families

Permuting fixed-degree exterior inputs changes their ordered wedge product by a sign
depending only on the degrees and the permutation. Returning the tensor legs to their
original parties preserves the restriction class, since a single leg can absorb the sign.
Consequently any enumeration of a finite supplier family gives the same biased value.

For an empty set of admissible sectors the real supremum is zero.

## Main definitions

* `finiteSupplierExteriorValue` evaluates a finite family using an enumeration.

## Main results

* `exteriorSectorTensor_perm` transports the ordered wedge tensor back to its original parties.
* `finiteSupplierExteriorValue_eq_enumeration` allows any enumeration.
* `finiteSupplierExteriorValue_reindex` transports along a bijection of finite types.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 8, Equation (8.1)][OpenAI2026HamiltonianPermanent]
-/

public section

open Module
namespace Cslib.PartyTensor

section

variable {K : Type*} {E : Type*} [CommRing K] [AddCommGroup E] [Module K E]

/-- Reordering homogeneous factors changes their product by one sign for all inputs
of the given degrees. -/
theorem perm_wedge_prod {J : Type*} (p : J → ℕ) {l l' : List J} (h : l.Perm l') :
    ∃ u : ℤˣ, ∀ v : ∀ i, ⋀[K]^(p i) E,
      (l.map (fun i => (v i : ExteriorAlgebra K E))).prod =
        u • (l'.map (fun i => (v i : ExteriorAlgebra K E))).prod := by
  induction h with
  | nil => exact ⟨1, fun _ => by simp⟩
  | cons a _ ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun v => by simp only [List.map_cons, List.prod_cons, hs v, mul_smul_comm]⟩
  | swap a b l =>
    refine ⟨(-1 : ℤˣ) ^ (p a * p b), fun v => ?_⟩
    have hsw := congrArg (ExteriorAlgebra.map (LinearMap.coprod LinearMap.id LinearMap.id))
      (ExteriorAlgebra.map_inl_inr_anticomm K (p b) (p a) (v b) (v a))
    simp only [map_zsmul, map_mul, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      LinearMap.coprod_inl, LinearMap.coprod_inr, ExteriorAlgebra.map_id, AlgHom.id_apply] at hsw
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, hsw, Units.smul_def,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, smul_mul_assoc]
  | trans _ _ ih ih' =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := ih'
    exact ⟨s * t, fun v => by rw [hs v, ht v, mul_smul]⟩

end

variable {K : Type*} {E : Type*} [Field K] [AddCommGroup E] [Module K E]
variable {n : ℕ} {X : Fin n → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
variable [∀ i, FiniteDimensional K (X i)]

/-- Permuting the suppliers and then returning the legs to their original parties
preserves the restriction class of every exterior sector. -/
theorem exteriorSectorTensor_perm (e : Equiv.Perm (Fin n))
    (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ) (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (push e (exteriorSectorTensor (fun i => A (e i)) (p ∘ e) v))
      (exteriorSectorTensor A p v) := by
  rcases isEmpty_or_nonempty (Fin n) with h | h
  · rw [Subsingleton.elim e (Equiv.refl _)]
    exact antisymmRel_push_id _
  obtain ⟨s, hs⟩ := perm_wedge_prod (K := K) (E := E) p e.map_finRange_perm
  let T := exteriorSectorTensor A p v
  refine (antisymmRel_of_equiv (s := T.withEntry fun x => ((s : ℤ) : K) * T.entry x)
    (t := push e (exteriorSectorTensor (fun i => A (e i)) (p ∘ e) v))
    (fun q =>
      have hq : e (e.symm q) = q := e.apply_symm_apply q
      { toFun := fun a j => cast (congrArg T.Index j.property.symm) a
        invFun := fun y => cast (congrArg T.Index hq) (y ⟨e.symm q, hq⟩)
        left_inv := fun _ => cast_cast _ _ _
        right_inv := fun y => funext fun ⟨j, hj⟩ => by
          obtain rfl : j = e.symm q := e.injective (hj.trans hq.symm)
          exact cast_cast _ _ _ }) fun x => ?_).symm.trans
    (antisymmRel_withEntry_mul T (Units.map (Int.castRingHom K).toMonoidHom s).isUnit)
  let y (i : Fin n) := exteriorPower.map (p i) (A i) (finBasis K (⋀[K]^(p i) (X i)) (x i))
  have hprod := hs y
  simp only [← List.ofFn_eq_map, List.map_ofFn] at hprod
  change ((s : ℤ) : K) * topFunctional v (List.ofFn fun i => (y i : ExteriorAlgebra K E)).prod =
    topFunctional v (List.ofFn fun i => (y (e i) : ExteriorAlgebra K E)).prod
  rw [show (List.ofFn fun i => (y (e i) : ExteriorAlgebra K E)).prod = _ from hprod,
    Units.smul_def, map_zsmul, zsmul_eq_mul]

variable [FiniteDimensional K E]

/-- Renumbering the suppliers, their biases and the parties of the spectral point
together preserves the exterior value. -/
theorem supplierExteriorValue_perm (e : Equiv.Perm (Fin n)) (A : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) :
    supplierExteriorValue (A ∘ e) (F.pull e) r (θ ∘ e) = supplierExteriorValue A F r θ := by
  have hsect (h) (p : Fin n → ℕ) :
      AntisymmRel (· ≤ ·) (push e (supplierSector (A ∘ e) h (p ∘ e) (topVolume K (Fin h → E))))
        (supplierSector A h p (topVolume K (Fin h → E))) :=
    exteriorSectorTensor_perm e (fun i => LinearMap.piMap fun _ : Fin h => (A i).subtype) p _
  let φ : SupplierSectorIndex A ≃ SupplierSectorIndex (A ∘ e) :=
    { toFun := fun w => ⟨w.copies, w.copies_pos, w.degree ∘ e,
        (exists_push_entry_ne_zero_iff e _).mp
          ((CoveredBy.single (hsect _ _).2).exists_entry_ne_zero w.nonzero.choose_spec).choose_spec⟩
      invFun := fun w => ⟨w.copies, w.copies_pos, w.degree ∘ e.symm, by
        have hcomp : (w.degree ∘ e.symm) ∘ e = w.degree := funext fun i => by simp
        have hle := (hcomp ▸ hsect w.copies (w.degree ∘ e.symm)).1
        exact ((CoveredBy.single hle).exists_entry_ne_zero
          ((exists_push_entry_ne_zero_iff e _).mpr w.nonzero).choose_spec).choose_spec⟩
      left_inv := fun ⟨_, _, _, _⟩ => by
        dsimp only
        congr 1
        exact funext fun i => congrArg _ (e.apply_symm_apply i)
      right_inv := fun ⟨_, _, _, _⟩ => by
        dsimp only
        congr 1
        exact funext fun i => congrArg _ (e.symm_apply_apply i) }
  refine (Equiv.iSup_congr φ fun w => ?_).symm
  dsimp only [φ, Equiv.coe_fn_mk, SupplierSectorIndex.score, SupplierSectorIndex.tensor]
  rw [SpectralPoint.pull_apply, F.congr (hsect w.copies w.degree)]
  congr 2
  exact Equiv.sum_comp e fun i => θ i * w.degree i

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Equation (8.1) for a family indexed by an arbitrary finite type, using a finite
enumeration to take the ordered product in the exterior algebra. -/
@[expose] noncomputable def finiteSupplierExteriorValue (A : J → Submodule K E)
    (F : SpectralPoint K J) (r : ℝ) (θ : J → ℝ) : ℝ :=
  let e := (Fintype.equivFin J).symm
  supplierExteriorValue (A ∘ e) (F.pull e) r (θ ∘ e)

/-- Any enumeration computes the same exterior value. The permutation contributes a
single sign depending only on the sector degrees. -/
theorem finiteSupplierExteriorValue_eq_enumeration (e : Fin n ≃ J) (A : J → Submodule K E)
    (F : SpectralPoint K J) (r : ℝ) (θ : J → ℝ) :
    finiteSupplierExteriorValue A F r θ = supplierExteriorValue (A ∘ e) (F.pull e) r (θ ∘ e) := by
  obtain rfl : n = Fintype.card J := by simpa using Fintype.card_congr e
  have h := supplierExteriorValue_perm (e.trans (Fintype.equivFin J))
    (A ∘ (Fintype.equivFin J).symm) (F.pull (Fintype.equivFin J).symm) r
    (θ ∘ (Fintype.equivFin J).symm)
  rw [Function.comp_assoc, Function.comp_assoc, SpectralPoint.pull_comp] at h
  have he : (Fintype.equivFin J).symm ∘ ⇑(e.trans (Fintype.equivFin J)) = ⇑e :=
    funext fun i => (Fintype.equivFin J).symm_apply_apply (e i)
  rw [he] at h
  exact h.symm

/-- Relabeling the parties of a finite supplier family by a bijection preserves its value. -/
theorem finiteSupplierExteriorValue_reindex {I : Type} [Fintype I] [DecidableEq I]
    (e : I ≃ J) (A : J → Submodule K E) (F : SpectralPoint K J) (r : ℝ) (θ : J → ℝ) :
    finiteSupplierExteriorValue (A ∘ e) (F.pull e) r (θ ∘ e) =
      finiteSupplierExteriorValue A F r θ := by
  rw [finiteSupplierExteriorValue_eq_enumeration ((Fintype.equivFin I).symm.trans e) A F r θ]
  dsimp only [finiteSupplierExteriorValue]
  rw [SpectralPoint.pull_comp]
  rfl

end Cslib.PartyTensor
