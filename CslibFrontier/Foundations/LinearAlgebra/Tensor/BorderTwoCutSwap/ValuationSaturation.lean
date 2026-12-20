/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Valuation.ValuationSubring
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Valuation-Subring Lattice Saturation and Rank Lower-Semicontinuity

This module develops general linear algebra over an arbitrary valuation subring `A` of a field `F`
(with maximal ideal `IsLocalRing.maximalIdeal A` and residue field `IsLocalRing.ResidueField A`),
together with the canonical valuation subring `K⟦X⟧ ⊆ K⸨X⸩`:

1. **Maximum-divisibility pivot (`exists_div_mem_of_ne_zero`):** Every finite nonzero family in `F`
   admits an element dividing all others over `A`.
2. **Valuation-subring lattice saturation (`exists_saturated_matrix_of_subspace`):** Any
   `F`-subspace `W ⊆ F^M` of dimension `≥ r` admits an `M × r` matrix `B` over `A` whose columns
   lie in `W` and which contains an `r × r` submatrix of determinant `1` (hence full rank `r` over
   the residue field `κ` and an integral left inverse over `A`).
3. **Residue-image dimension bound (`finrank_le_finrank_residue_image`):** If every `A`-integral
   vector in `W` reduces modulo the maximal ideal into `S ⊆ κ^M`, then
   `finrank F W ≤ finrank κ S`.
4. **Lower-semicontinuity of matrix rank (`rank_map_residue_le_rank`):** For any matrix `B` over
   `A`, `(B.map (IsLocalRing.residue A)).rank ≤ (B.map A.subtype).rank`.
5. **Uniqueness of saturated residue image (`residue_range_eq_of_colSpan_eq`):** Any two full-rank
   saturated `A`-bases of the same `F`-column space have identical residue column spaces over `κ`.
6. **Power-series valuation subring (`powerSeriesValuationSubring K`):** Realization of `K⟦X⟧` as
   a `ValuationSubring K⸨X⸩` with residue field canonically isomorphic to `K`.

## Main definitions

* `Cslib.Tensor.powerSeriesValuationSubring`
* `Cslib.Tensor.powerSeriesToValuationSubring`
* `Cslib.Tensor.powerSeriesResidueEquiv`

## Main results

* `Cslib.Tensor.exists_div_mem_of_ne_zero`
* `Cslib.Tensor.exists_saturated_matrix_of_subspace`
* `Cslib.Tensor.finrank_le_finrank_residue_image`
* `Cslib.Tensor.rank_map_residue_le_rank`
* `Cslib.Tensor.residue_range_eq_of_colSpan_eq`
* `Cslib.Tensor.exists_left_inv_of_submatrix_det_isUnit`
-/

public section

namespace Cslib.Tensor

open Finset _root_.Matrix
open scoped PowerSeries LaurentSeries

section GeneralValuation

variable {F : Type*} [Field F] (A : ValuationSubring F)

/-- For any nonzero finite family `f : ι → F`, some index `i₀` has `f i₀ ≠ 0` and `f i / f i₀ ∈ A`
for every `i`. -/
theorem exists_div_mem_of_ne_zero {ι : Type*} [Finite ι] (f : ι → F) (hne : f ≠ 0) :
    ∃ i₀ : ι, f i₀ ≠ 0 ∧ ∀ i : ι, f i / f i₀ ∈ A := by
  have := Fintype.ofFinite ι
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  obtain ⟨i₀, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun i => A.valuation (f i)) ⟨j, Finset.mem_univ j⟩
  have hi₀ : A.valuation (f i₀) ≠ 0 :=
    ne_of_gt <| (A.valuation.pos_iff.mpr hj).trans_le (hmax j (Finset.mem_univ j))
  refine ⟨i₀, A.valuation.ne_zero_iff.mp hi₀, fun i => ?_⟩
  rw [← A.valuation_le_one_iff, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr hi₀)]
  exact hmax i (Finset.mem_univ i)

/-- **Valuation-subring lattice saturation**: any `F`-subspace `W ⊆ F^M` of dimension at least `r`
admits an `M × r` matrix `B` over `A` whose columns lie in `W` and which contains an `r × r`
submatrix of determinant `1`. -/
theorem exists_saturated_matrix_of_subspace {M r : ℕ} (W : Submodule F (Fin M → F))
    (hr : r ≤ Module.finrank F W) :
    ∃ (B : Matrix (Fin M) (Fin r) A) (rowIdx : Fin r ↪ Fin M),
      (∀ j : Fin r, (fun i => (B i j : F)) ∈ W) ∧
      (B.submatrix rowIdx id).det = 1 := by
  induction r generalizing W with
  | zero =>
    exact ⟨Matrix.of fun _ => Fin.elim0, ⟨Fin.elim0, fun a => a.elim0⟩, fun j => j.elim0,
      Matrix.det_fin_zero⟩
  | succ r ih =>
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W) fun h => by
      rw [h, finrank_bot] at hr
      omega
    obtain ⟨i₀, hwi₀, hdiv⟩ := exists_div_mem_of_ne_zero A w hw0
    let v : Fin M → A := fun i => ⟨w i / w i₀, hdiv i⟩
    have hvW : (fun i => (v i : F)) ∈ W := by
      simpa [v, Pi.smul_def, smul_eq_mul, div_eq_inv_mul] using W.smul_mem (w i₀)⁻¹ hwW
    let φ : W →ₗ[F] F := (LinearMap.proj i₀).comp W.subtype
    have hW'_dim : r ≤ Module.finrank F ((LinearMap.ker φ).map W.subtype) := by
      rw [Submodule.finrank_map_subtype_eq]
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hran : Module.finrank F (LinearMap.range φ) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
      omega
    obtain ⟨B', rowIdx', hB'W', hdet'⟩ := ih ((LinearMap.ker φ).map W.subtype) hW'_dim
    have hB'i₀ : ∀ j : Fin r, B' i₀ j = 0 := fun j => by
      obtain ⟨u, huKer, hu⟩ := hB'W' j
      exact Subtype.ext (congrFun hu i₀ ▸ LinearMap.mem_ker.mp huKer)
    have hnotmem : ∀ k : Fin r, rowIdx' k ≠ i₀ := fun k hk =>
      zero_ne_one <| (Matrix.det_eq_zero_of_row_eq_zero k fun j => by
        simp only [Matrix.submatrix_apply, hk, id_eq, hB'i₀]).symm.trans hdet'
    have hrowInj : Function.Injective (Fin.cons i₀ rowIdx') := by
      intro a b
      refine Fin.cases (Fin.cases (fun _ => rfl) (fun b' h => (hnotmem b' h.symm).elim) b)
        (fun a' => Fin.cases (fun h => (hnotmem a' h).elim)
          (fun b' h => congrArg Fin.succ (rowIdx'.injective h)) b) a
    let B : Matrix (Fin M) (Fin (r + 1)) A := Matrix.of fun i => Fin.cons (v i) (B' i)
    refine ⟨B, ⟨Fin.cons i₀ rowIdx', hrowInj⟩, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simpa only [B, Matrix.of_apply, Fin.cons_zero] using hvW
      · obtain ⟨⟨_, huW⟩, _, hu⟩ := hB'W' j'
        simpa only [B, Matrix.of_apply, Fin.cons_succ] using hu ▸ huW
    · rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      have hsub : (Matrix.of fun i => Fin.cons (v i) (B' i)).submatrix rowIdx' Fin.succ =
          B'.submatrix rowIdx' id := rfl
      have hvi₀ : v i₀ = 1 := Subtype.ext (div_self hwi₀)
      simp [B, hvi₀, hB'i₀, hsub, hdet']

/-- **Residue-image dimension bound**: if every `A`-integral vector lying in `W ⊆ F^M` reduces
modulo the maximal ideal of `A` into `S ⊆ κ^M`, then `finrank F W ≤ finrank κ S`. -/
theorem finrank_le_finrank_residue_image {M : ℕ} (W : Submodule F (Fin M → F))
    (S : Submodule (IsLocalRing.ResidueField A) (Fin M → IsLocalRing.ResidueField A))
    (hred : ∀ v : Fin M → A, (fun i => (v i : F)) ∈ W →
      (fun i => IsLocalRing.residue A (v i)) ∈ S) :
    Module.finrank F W ≤ Module.finrank (IsLocalRing.ResidueField A) S := by
  let res := IsLocalRing.residue A
  obtain ⟨B, rowIdx, hBW, hdet⟩ := exists_saturated_matrix_of_subspace A W le_rfl
  let cols : Fin (Module.finrank F W) → S := fun j => ⟨fun i => res (B i j), hred _ (hBW j)⟩
  let π : S →ₗ[IsLocalRing.ResidueField A]
      (Fin (Module.finrank F W) → IsLocalRing.ResidueField A) :=
    (LinearMap.funLeft _ _ rowIdx).comp S.subtype
  have hdet_res : ((B.submatrix rowIdx id).map res).det = 1 := by
    change (res.mapMatrix (B.submatrix rowIdx id)).det = 1
    rw [← RingHom.map_det res, hdet, map_one]
  have hli_cols : LinearIndependent (IsLocalRing.ResidueField A) (π ∘ cols) :=
    Matrix.linearIndependent_col_iff_isUnit.mpr <|
      (Matrix.isUnit_iff_isUnit_det _).mpr (hdet_res ▸ isUnit_one)
  simpa only [Fintype.card_fin] using (LinearIndependent.of_comp π hli_cols).fintype_card_le_finrank

/-- **Lower-semicontinuity of matrix rank over any valuation subring**: reducing an `A`-matrix
modulo the maximal ideal cannot increase its rank. -/
theorem rank_map_residue_le_rank {α β : Type*} [Finite α] [Finite β]
    (B : Matrix α β A) :
    (B.map (IsLocalRing.residue A)).rank ≤ (B.map A.subtype).rank :=
  Matrix.rank_map_le_rank_map_of_injective B (IsLocalRing.residue A) A.subtype A.subtype_injective

/-- Any `M × r` matrix over `A` containing an `r × r` submatrix with unit determinant admits an
`A`-integral left inverse `L₀ * U = 1`. -/
theorem exists_left_inv_of_submatrix_det_isUnit {M r : ℕ} (U : Matrix (Fin M) (Fin r) A)
    (rowIdx : Fin r ↪ Fin M) (hunit : IsUnit (U.submatrix rowIdx id).det) :
    ∃ L₀ : Matrix (Fin r) (Fin M) A, L₀ * U = 1 := by
  refine ⟨(U.submatrix rowIdx id)⁻¹ *
    (1 : Matrix (Fin M) (Fin M) A).submatrix rowIdx (Equiv.refl _), ?_⟩
  rw [Matrix.mul_assoc, Matrix.one_submatrix_mul]
  exact Matrix.nonsing_inv_mul _ hunit

/-- **Uniqueness of saturated residue column space**: if two `M × r` matrices over `A` span the
same `F`-column space and both retain full rank `r` over the residue field `κ`, then they have the
exact same residue column space over `κ`. -/
theorem residue_range_eq_of_colSpan_eq {M r : ℕ} (B₁ B₂ : Matrix (Fin M) (Fin r) A)
    (hspan : LinearMap.range (B₁.map A.subtype).mulVecLin =
      LinearMap.range (B₂.map A.subtype).mulVecLin)
    (hr₁ : (B₁.map (IsLocalRing.residue A)).rank = r)
    (hr₂ : (B₂.map (IsLocalRing.residue A)).rank = r) :
    LinearMap.range (B₁.map (IsLocalRing.residue A)).mulVecLin =
      LinearMap.range (B₂.map (IsLocalRing.residue A)).mulVecLin := by
  let res := IsLocalRing.residue A
  obtain ⟨rIdx, cIdx, hrInj, _, hdet_res⟩ := Matrix.exists_submatrix_det_ne_zero (B₁.map res)
  let e := finCongr hr₁.symm
  let r' : Fin r ↪ Fin M := ⟨rIdx ∘ e, hrInj.comp e.injective⟩
  have hdet_ne : res (B₁.submatrix r' id).det ≠ 0 := by
    apply left_ne_zero_of_mul (b := res ((1 : Matrix (Fin r) (Fin r) A).submatrix
      (Equiv.refl _) (cIdx ∘ e)).det)
    rw [← map_mul, ← Matrix.det_mul, Matrix.mul_submatrix_one, RingHom.map_det res]
    change (((B₁.map res).submatrix rIdx cIdx).submatrix e e).det ≠ 0
    rwa [Matrix.det_submatrix_equiv_self]
  have hunit : IsUnit (B₁.submatrix r' id).det := by
    simpa [res, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal] using hdet_ne
  obtain ⟨L₀, hL₀⟩ := exists_left_inv_of_submatrix_det_isUnit A B₁ r' hunit
  have hB₂A : B₁ * (L₀ * B₂) = B₂ := by
    have hmap : (B₁ * (L₀ * B₂)).map A.subtype = B₂.map A.subtype :=
      Matrix.toLin'.injective <| LinearMap.ext fun v => by
        obtain ⟨c, hc⟩ := hspan.ge ⟨v, rfl⟩
        simp only [Matrix.toLin'_apply', Matrix.map_mul, Matrix.mulVecLin_apply] at hc ⊢
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hc,
          Matrix.mulVec_mulVec c (L₀.map A.subtype), ← Matrix.map_mul, hL₀,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
    exact Matrix.ext fun i j => A.subtype_injective (congrFun (congrFun hmap i) j)
  have hle : LinearMap.range (B₂.map res).mulVecLin ≤
      LinearMap.range (B₁.map res).mulVecLin := by
    rw [← hB₂A, Matrix.map_mul, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  exact (Submodule.eq_of_le_of_finrank_eq hle (by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, hr₁, hr₂])).symm

end GeneralValuation

section PowerSeriesValuation

variable (K : Type*) [Field K]

/-- The canonical valuation subring `K⟦X⟧ ⊆ K⸨X⸩` inside the Laurent series field. -/
@[expose] noncomputable def powerSeriesValuationSubring : ValuationSubring K⸨X⸩ :=
  ValuationSubring.ofSubring (algebraMap K⟦X⟧ K⸨X⸩).range fun x => by
    rcases ValuationRing.isInteger_or_isInteger K⟦X⟧ x with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr ⟨a, ha⟩

/-- Canonical ring isomorphism `K⟦X⟧ ≃+* powerSeriesValuationSubring K`. -/
@[expose] noncomputable def powerSeriesToValuationSubring :
    K⟦X⟧ ≃+* powerSeriesValuationSubring K :=
  RingEquiv.ofBijective (algebraMap K⟦X⟧ K⸨X⸩).rangeRestrict
    ⟨fun _ _ h => HahnSeries.ofPowerSeries_injective (congrArg Subtype.val h),
      (algebraMap K⟦X⟧ K⸨X⸩).rangeRestrict_surjective⟩

@[simp] theorem powerSeriesToValuationSubring_coe (f : K⟦X⟧) :
    ((powerSeriesToValuationSubring K f : powerSeriesValuationSubring K) : K⸨X⸩) =
      algebraMap K⟦X⟧ K⸨X⸩ f := rfl

/-- Canonical ring isomorphism `ResidueField (powerSeriesValuationSubring K) ≃+* K` sending the
residue class of `f : K⟦X⟧` to `PowerSeries.constantCoeff f`. -/
@[expose] noncomputable def powerSeriesResidueEquiv :
    IsLocalRing.ResidueField (powerSeriesValuationSubring K) ≃+* K :=
  (IsLocalRing.ResidueField.mapEquiv (powerSeriesToValuationSubring K).symm).trans
    PowerSeries.residueFieldOfPowerSeries

@[simp] theorem powerSeriesResidueEquiv_residue (f : K⟦X⟧) :
    powerSeriesResidueEquiv K (IsLocalRing.residue (powerSeriesValuationSubring K)
      (powerSeriesToValuationSubring K f)) = PowerSeries.constantCoeff f := by
  let _ : IsLocalHom (powerSeriesToValuationSubring K).symm.toRingHom :=
    IsLocalHom.of_surjective _ (powerSeriesToValuationSubring K).symm.surjective
  change PowerSeries.residueFieldOfPowerSeries
    (IsLocalRing.ResidueField.map (powerSeriesToValuationSubring K).symm.toRingHom
      (IsLocalRing.residue (powerSeriesValuationSubring K) (powerSeriesToValuationSubring K f))) = _
  rw [IsLocalRing.ResidueField.map_residue, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  rfl

end PowerSeriesValuation

end Cslib.Tensor
