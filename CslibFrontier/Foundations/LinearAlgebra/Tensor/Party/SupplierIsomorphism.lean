/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierExteriorValue

/-!
# Change of target for supplier exterior values

A linear equivalence on the target carries each homogeneous sector to the corresponding
sector of the image suppliers. Changing the top-degree volume scales all coordinates by
one invertible scalar, which any supplier can absorb.

These are supporting lemmas for the supplier construction in
[OpenAI2026HamiltonianPermanent, Section 8].

## Main results

* `exteriorSectorTensor_postcomp_equiv` transports a sector through a target isomorphism.
* `nonempty_supplierSectorIndex_iff` characterizes the spanning families.
* `supplierExteriorValue_map` preserves the value at arbitrary rates and biases.
-/

public section

open Module Finset
namespace Cslib.PartyTensor

variable {K : Type*} [Field K]
variable {n : ℕ} {E : Type*} [AddCommGroup E] [Module K E]
variable {X : Fin n → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module K (X i)]
    [∀ i, FiniteDimensional K (X i)]

/-- Any two top-degree volume forms differ by an invertible scalar, hence give the
same restriction class for a nonempty list of suppliers. -/
theorem exteriorSectorTensor_volume_equiv [Nonempty (Fin n)] (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ)
    (v w : ⋀[K]^(finrank K E) E ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (exteriorSectorTensor A p v) (exteriorSectorTensor A p w) := by
  have he (x : ⋀[K]^(finrank K E) E) : v x = v (w.symm 1) * w x := by
    simpa only [map_smul, smul_eq_mul, mul_comm] using
      congrArg v (show x = w x • w.symm 1 by simp [← map_smul])
  have hentry : exteriorSectorTensor A p v = (exteriorSectorTensor A p w).withEntry
      (fun x => v (w.symm 1) * (exteriorSectorTensor A p w).entry x) :=
    congrArg (exteriorSectorTensor A p w).withEntry (funext fun _ => he _)
  exact hentry ▸ antisymmRel_withEntry_mul _ (isUnit_iff_ne_zero.mpr (by simp))

variable {H : Type*} [AddCommGroup H] [Module K H]

private theorem map_project (f : E →ₗ[K] H) (d : ℕ) (x : ExteriorAlgebra K E) :
    exteriorPower.map d f ((DirectSum.decompose (fun j : ℕ => ⋀[K]^j E) x) d) =
      (DirectSum.decompose (fun j : ℕ => ⋀[K]^j H) (ExteriorAlgebra.map f x)) d := by
  induction x using DirectSum.Decomposition.inductionOn (fun j : ℕ => ⋀[K]^j E) with
  | zero => simp
  | @homogeneous i m =>
    apply Subtype.ext
    rw [exteriorPower.coe_map, ← exteriorPower.coe_map (n := i),
      DirectSum.decompose_coe, DirectSum.decompose_coe]
    rcases eq_or_ne i d with rfl | hd
    · simp
    · simp [DirectSum.of_eq_of_ne _ _ _ hd.symm]
  | add x y hx hy => simp [hx, hy]

omit [∀ i, FiniteDimensional K (X i)] in
private theorem sectorForm_postcomp_apply (f : E →ₗ[K] H) (A : ∀ i, X i →ₗ[K] E)
    (p : Fin n → ℕ) (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) (x : ∀ i, ⋀[K]^(p i) (X i)) :
    exteriorSectorForm (fun i => f.comp (A i)) p w x =
      w (exteriorPower.map (finrank K H) f ((DirectSum.decompose (fun j : ℕ => ⋀[K]^j E)
        (List.ofFn (fun i => (exteriorPower.map (p i) (A i) (x i) : ExteriorAlgebra K E))).prod)
        (finrank K H))) := by
  change w ((DirectSum.decompose (fun j : ℕ => ⋀[K]^j H) (List.ofFn fun i =>
    (exteriorPower.map (p i) (f.comp (A i)) (x i) : ExteriorAlgebra K H)).prod) _) = _
  rw [map_project, map_list_prod (ExteriorAlgebra.map f), List.map_ofFn]
  simp [Function.comp_def]

private noncomputable def pullVolume {a b : ℕ} (h : a = b) (e : E ≃ₗ[K] H)
    (w : ⋀[K]^b H ≃ₗ[K] K) : ⋀[K]^a E ≃ₗ[K] K :=
  (LinearEquiv.ofBijective (exteriorPower.map a e.toLinearMap)
    ⟨exteriorPower.map_injective_field e.injective,
      exteriorPower.map_surjective e.surjective⟩).trans (h.symm ▸ w)

/-- Changing target coordinates and choosing a new volume preserves the restriction
class of a sector. -/
theorem exteriorSectorTensor_postcomp_equiv [Nonempty (Fin n)] (e : E ≃ₗ[K] H)
    (A : ∀ i, X i →ₗ[K] E) (p : Fin n → ℕ) (v : ⋀[K]^(finrank K E) E ≃ₗ[K] K)
    (w : ⋀[K]^(finrank K H) H ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (exteriorSectorTensor (fun i => e.toLinearMap.comp (A i)) p w)
      (exteriorSectorTensor A p v) := by
  have hf : exteriorSectorForm (fun i => e.toLinearMap.comp (A i)) p w =
      exteriorSectorForm A p (pullVolume e.finrank_eq e w) := by
    ext x
    rw [sectorForm_postcomp_apply]
    suffices ∀ {b} (h : finrank K E = b) (w : ⋀[K]^b H ≃ₗ[K] K)
        (z : DirectSum ℕ (fun j => ⋀[K]^j E)),
        w (exteriorPower.map b e.toLinearMap (z b)) = pullVolume h e w (z (finrank K E)) from
      this e.finrank_eq w _
    rintro _ rfl _ _
    rfl
  rw [exteriorSectorTensor, hf]
  exact exteriorSectorTensor_volume_equiv A p _ v

variable [FiniteDimensional K E] [FiniteDimensional K H]

/-- A positive-copy exterior sector is nonzero for some degree vector exactly when the
supplier list spans its target. -/
theorem nonempty_supplierSectorIndex_iff (A : Fin n → Submodule K E) :
    Nonempty (SupplierSectorIndex A) ↔ ⨆ i, A i = ⊤ := by
  refine ⟨?_, SupplierSectorIndex.nonempty_of_spanning⟩
  rintro ⟨s⟩
  by_contra hA
  have hlt : finrank K (Fin s.copies → ↥(⨆ i, A i)) < finrank K (Fin s.copies → E) := by
    simpa [Module.finrank_pi_fintype] using
      Nat.mul_lt_mul_of_pos_left (Submodule.finrank_lt hA) s.copies_pos
  have : Subsingleton (⋀[K]^(finrank K (Fin s.copies → E)) (Fin s.copies → ↥(⨆ i, A i))) :=
    (Module.finrank_zero_iff (R := K)).mp (by simp [Nat.choose_eq_zero_of_lt hlt])
  obtain ⟨x, hx⟩ := s.nonzero
  apply hx
  change exteriorSectorForm
    (fun i => (LinearMap.piMap fun _ : Fin s.copies => (⨆ j, A j).subtype).comp
      (LinearMap.piMap fun _ : Fin s.copies => Submodule.inclusion (le_iSup A i))) s.degree _ _ = 0
  rw [sectorForm_postcomp_apply, Subsingleton.elim (DirectSum.decompose _ _ _) 0, map_zero,
    map_zero]

/-- For a nonspanning list the real supremum defining the exterior value is empty. -/
theorem supplierExteriorValue_of_not_spanning (A : Fin n → Submodule K E)
    (hA : ⨆ i, A i ≠ ⊤) (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) :
    supplierExteriorValue A F r θ = 0 := by
  have : IsEmpty (SupplierSectorIndex A) :=
    not_nonempty_iff.mp (mt (nonempty_supplierSectorIndex_iff A).mp hA)
  simp [supplierExteriorValue, Real.sSup_empty]

/-- With no suppliers the value is zero at any rate. The nonspanning case uses
the real supremum of the empty set. -/
theorem supplierExteriorValue_fin_zero (A : Fin 0 → Submodule K E) (F : SpectralPoint K (Fin 0))
    (r : ℝ) (θ : Fin 0 → ℝ) : supplierExteriorValue A F r θ = 0 := by
  have h (w : SupplierSectorIndex A) : Real.log (F w.tensor) = 0 :=
    le_antisymm (by simpa using (w.price_bounds F).2) (Real.log_nonneg (w.price_bounds F).1)
  cases isEmpty_or_nonempty (SupplierSectorIndex A) <;>
    simp [supplierExteriorValue, SupplierSectorIndex.score, h, Real.sSup_empty]

private theorem score_mem_range_of_equiv (A : Fin n → Submodule K E)
    (B : Fin n → Submodule K H) (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ)
    (w : SupplierSectorIndex A)
    (he : AntisymmRel (· ≤ ·) w.tensor
      (supplierSector B w.copies w.degree (topVolume K _))) :
    w.score F r θ ∈ Set.range fun v : SupplierSectorIndex B => v.score F r θ := by
  obtain ⟨_, hnz⟩ := (CoveredBy.single he.1).exists_entry_ne_zero w.nonzero.choose_spec
  let v : SupplierSectorIndex B := ⟨w.copies, w.copies_pos, w.degree, hnz⟩
  refine ⟨v, ?_⟩
  simp only [SupplierSectorIndex.score, F.congr he]
  rfl

/-- Transporting all suppliers along a linear equivalence preserves their exterior value. -/
theorem supplierExteriorValue_map (e : E ≃ₗ[K] H) (A : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) :
    supplierExteriorValue (fun i => (A i).map e.toLinearMap) F r θ =
      supplierExteriorValue A F r θ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [supplierExteriorValue_fin_zero]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  let B i := (A i).map e.toLinearMap
  have he (h : ℕ) (p : Fin n → ℕ) :
      AntisymmRel (· ≤ ·) (supplierSector B h p (topVolume K _))
        (supplierSector A h p (topVolume K _)) := by
    have hmap : (fun i => (e.toLinearMap.comp (A i).subtype).compLeft (Fin h)) =
        fun i => (LinearEquiv.piCongrRight fun _ : Fin h => e).toLinearMap.comp
          (LinearMap.piMap fun _ : Fin h => (A i).subtype) :=
      funext fun _ => LinearMap.ext fun _ => rfl
    exact (exteriorSectorTensor_compLeft_equiv_supplierSector B
      (fun i => e.toLinearMap.comp (A i).subtype)
      (fun i => by rw [LinearMap.range_comp, Submodule.range_subtype]) h p _).symm.trans
      (hmap.symm ▸ exteriorSectorTensor_postcomp_equiv
        (LinearEquiv.piCongrRight fun _ => e) _ p _ _)
  apply congrArg sSup
  ext t
  exact ⟨fun ⟨w, hw⟩ => hw ▸ score_mem_range_of_equiv _ A F r θ w (he _ _),
    fun ⟨w, hw⟩ => hw ▸ score_mem_range_of_equiv A _ F r θ w (he _ _).symm⟩

end Cslib.PartyTensor
