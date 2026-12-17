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
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Valuation.ValuationRing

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

/-- On any finite nonempty set `s` where `f` is not identically zero, there exists `i₀ ∈ s` with
`f i₀ ≠ 0` such that `f i / f i₀ ∈ A` for every `i ∈ s`. -/
private theorem exists_div_mem_finset {ι : Type*} (s : Finset ι) (f : ι → F)
    (hne : ∃ i ∈ s, f i ≠ 0) :
    ∃ i₀ ∈ s, f i₀ ≠ 0 ∧ ∀ i ∈ s, f i / f i₀ ∈ A := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨_, hi, _⟩ := hne
    exact absurd hi (Finset.notMem_empty _)
  | insert a s ha ih =>
    by_cases hs : ∃ i ∈ s, f i ≠ 0
    · obtain ⟨j, hj, hfj, hdiv⟩ := ih hs
      by_cases hfa : f a = 0
      · refine ⟨j, Finset.mem_insert_of_mem hj, hfj, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [hfa, zero_div]; exact A.zero_mem
        · exact hdiv i his
      · rcases A.mem_or_inv_mem (f a / f j) with hle | hge
        · refine ⟨j, Finset.mem_insert_of_mem hj, hfj, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact hle
          · exact hdiv i his
        · rw [inv_div] at hge
          refine ⟨a, Finset.mem_insert_self a s, hfa, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | his
          · rw [div_self hfa]; exact A.one_mem
          · have hmul : f i / f a = (f i / f j) * (f j / f a) := by
              field_simp [hfj, hfa]
            rw [hmul]
            exact A.mul_mem _ _ (hdiv i his) hge
    · obtain ⟨i, hi, hfi⟩ := hne
      rcases Finset.mem_insert.mp hi with rfl | his
      · refine ⟨i, Finset.mem_insert_self i s, hfi, fun k hk => ?_⟩
        rcases Finset.mem_insert.mp hk with rfl | hks
        · rw [div_self hfi]; exact A.one_mem
        · have hfk : f k = 0 := not_not.mp fun h => hs ⟨k, hks, h⟩
          rw [hfk, zero_div]; exact A.zero_mem
      · exact absurd ⟨i, his, hfi⟩ hs

/-- For any nonzero finite family `f : ι → F`, some index `i₀` has `f i₀ ≠ 0` and `f i / f i₀ ∈ A`
for every `i`. -/
theorem exists_div_mem_of_ne_zero {ι : Type*} [Finite ι] (f : ι → F) (hne : f ≠ 0) :
    ∃ i₀ : ι, f i₀ ≠ 0 ∧ ∀ i : ι, f i / f i₀ ∈ A := by
  have := Fintype.ofFinite ι
  have hex : ∃ i ∈ (Finset.univ : Finset ι), f i ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun i => h i (Finset.mem_univ i))
  obtain ⟨i₀, _, hne0, hdiv⟩ := exists_div_mem_finset A Finset.univ f hex
  exact ⟨i₀, hne0, fun i => hdiv i (Finset.mem_univ i)⟩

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
    refine ⟨Matrix.of fun _ j => Fin.elim0 j,
      ⟨Fin.elim0, fun a => Fin.elim0 a⟩, fun j => Fin.elim0 j, ?_⟩
    simp only [Matrix.det_fin_zero]
  | succ r ih =>
    have hpos : 0 < Module.finrank F W := Nat.lt_of_lt_of_le (Nat.succ_pos r) hr
    have hne_bot : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    obtain ⟨i₀, hwi₀, hdiv⟩ := exists_div_mem_of_ne_zero A w hw0
    let v : Fin M → A := fun i => ⟨w i / w i₀, hdiv i⟩
    have hvi₀ : v i₀ = 1 := Subtype.ext (div_self hwi₀)
    have hvW : (fun i => (v i : F)) ∈ W := by
      have hsmul : (fun i => (v i : F)) = (w i₀)⁻¹ • w := by
        ext i; simp only [v, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      rw [hsmul]
      exact W.smul_mem _ hwW
    let φ : W →ₗ[F] F := (LinearMap.proj i₀).comp W.subtype
    have hker_dim : r ≤ Module.finrank F (LinearMap.ker φ) := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      have hran : Module.finrank F (LinearMap.range φ) ≤ 1 := by
        simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range φ)
      omega
    let W' : Submodule F (Fin M → F) := (LinearMap.ker φ).map W.subtype
    have hW'_dim : r ≤ Module.finrank F W' := by
      rwa [Submodule.finrank_map_subtype_eq]
    obtain ⟨B', rowIdx', hB'W', hdet'⟩ := ih W' hW'_dim
    have hB'W : ∀ j : Fin r, (fun i => (B' i j : F)) ∈ W := fun j => by
      obtain ⟨⟨u, huW⟩, _, hu⟩ := hB'W' j
      exact hu ▸ huW
    have hB'i₀ : ∀ j : Fin r, B' i₀ j = 0 := fun j => by
      obtain ⟨u, huKer, hu⟩ := hB'W' j
      have h0 : u.val i₀ = 0 := LinearMap.mem_ker.mp huKer
      exact Subtype.ext (by rw [← congrFun hu i₀]; exact h0)
    have hnotmem : ∀ k : Fin r, rowIdx' k ≠ i₀ := by
      intro k hk
      have hrow0 : ∀ j : Fin r, (B'.submatrix rowIdx' id) k j = 0 := fun j => by
        simp only [Matrix.submatrix_apply, hk, id_eq, hB'i₀]
      have hdet0 : (B'.submatrix rowIdx' id).det = 0 := Matrix.det_eq_zero_of_row_eq_zero k hrow0
      rw [hdet0] at hdet'
      exact zero_ne_one hdet'
    let rowIdxFun : Fin (r + 1) → Fin M := Fin.cons i₀ rowIdx'
    have hrowInj : Function.Injective rowIdxFun := by
      intro a b
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b <;> intro hab
      · rfl
      · exfalso
        simp only [rowIdxFun, Fin.cons_zero, Fin.cons_succ] at hab
        exact hnotmem b' hab.symm
      · exfalso
        simp only [rowIdxFun, Fin.cons_zero, Fin.cons_succ] at hab
        exact hnotmem a' hab
      · simp only [rowIdxFun, Fin.cons_succ] at hab
        exact congrArg Fin.succ (rowIdx'.injective hab)
    let rowIdx : Fin (r + 1) ↪ Fin M := ⟨rowIdxFun, hrowInj⟩
    let B : Matrix (Fin M) (Fin (r + 1)) A := Matrix.of fun i => Fin.cons (v i) (B' i)
    refine ⟨B, rowIdx, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun j' => ?_) j
      · simpa only [B, Matrix.of_apply, Fin.cons_zero] using hvW
      · simpa only [B, Matrix.of_apply, Fin.cons_succ] using hB'W j'
    · rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single 0]
      · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.submatrix_apply, rowIdx,
          Function.Embedding.coeFn_mk, rowIdxFun, Fin.cons_zero, id_eq, B, Matrix.of_apply,
          hvi₀]
        have hsub : ((Matrix.of fun i => Fin.cons (v i) (B' i)).submatrix
            (Fin.cons i₀ ⇑rowIdx') id).submatrix Fin.succ (Fin.succAbove 0) =
            B'.submatrix rowIdx' id := by
          ext k j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.cons_succ, id_eq,
            Matrix.of_apply]
        rw [hsub, hdet']
      · intro j _ hj0
        obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
        simp only [Matrix.submatrix_apply, rowIdx, Function.Embedding.coeFn_mk, rowIdxFun,
          Fin.cons_zero, id_eq, B, Matrix.of_apply, Fin.cons_succ, hB'i₀, mul_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ 0) h

/-- **Residue-image dimension bound**: if every `A`-integral vector lying in `W ⊆ F^M` reduces
modulo the maximal ideal of `A` into `S ⊆ κ^M`, then `finrank F W ≤ finrank κ S`. -/
theorem finrank_le_finrank_residue_image {M : ℕ} (W : Submodule F (Fin M → F))
    (S : Submodule (IsLocalRing.ResidueField A) (Fin M → IsLocalRing.ResidueField A))
    (hred : ∀ v : Fin M → A, (fun i => (v i : F)) ∈ W →
      (fun i => IsLocalRing.residue A (v i)) ∈ S) :
    Module.finrank F W ≤ Module.finrank (IsLocalRing.ResidueField A) S := by
  let κ := IsLocalRing.ResidueField A
  let res := IsLocalRing.residue A
  obtain ⟨B, rowIdx, hBW, hdet⟩ :=
    exists_saturated_matrix_of_subspace A W (le_refl (Module.finrank F W))
  let r := Module.finrank F W
  let cols : Fin r → S := fun j => ⟨fun i => res (B i j), hred (fun i => B i j) (hBW j)⟩
  have hli : LinearIndependent κ cols := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : ((B.map res).submatrix rowIdx id) *ᵥ c = 0 := by
      ext k
      have hcoord := congrFun (congrArg Subtype.val hc) (rowIdx k)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, cols] at hcoord
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply, id_eq,
        Pi.zero_apply]
      simpa only [mul_comm] using hcoord
    have hdet_res : ((B.map res).submatrix rowIdx id).det ≠ 0 := by
      change (res.mapMatrix (B.submatrix rowIdx id)).det ≠ 0
      rw [← RingHom.map_det res, hdet, map_one]
      exact one_ne_zero
    have hc0 : c = 0 := by
      have h1 := congrArg (((B.map res).submatrix rowIdx id)⁻¹ *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_res),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    intro j
    exact congrFun hc0 j
  have hcard := hli.fintype_card_le_finrank
  simpa only [Fintype.card_fin, r] using hcard

/-- **Lower-semicontinuity of matrix rank over any valuation subring**: reducing an `A`-matrix
modulo the maximal ideal cannot increase its rank. -/
theorem rank_map_residue_le_rank {α β : Type*} [Finite α] [Finite β]
    (B : Matrix α β A) :
    (B.map (IsLocalRing.residue A)).rank ≤ (B.map A.subtype).rank := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let res := IsLocalRing.residue A
  obtain ⟨rIdx, cIdx, _, _, hdet_res⟩ := Matrix.exists_submatrix_det_ne_zero (B.map res)
  let k := (B.map res).rank
  let S : Matrix (Fin k) (Fin k) A := B.submatrix rIdx cIdx
  have hS_det_ne : S.det ≠ 0 := by
    intro h0
    apply hdet_res
    change (res.mapMatrix S).det = 0
    rw [← RingHom.map_det res, h0, map_zero]
  have hS_F_det : (S.map A.subtype).det ≠ 0 := by
    change (A.subtype.mapMatrix S).det ≠ 0
    rw [← RingHom.map_det A.subtype]
    exact fun h0 => hS_det_ne (A.subtype_injective (h0.trans (map_zero A.subtype).symm))
  have hunit : IsUnit (S.map A.subtype) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hS_F_det)
  have hrk : (S.map A.subtype).rank = k := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_isUnit (S.map A.subtype) hunit
  have hsub : S.map A.subtype = (B.map A.subtype).submatrix rIdx cIdx := rfl
  change k ≤ (B.map A.subtype).rank
  rw [← hrk, hsub]
  exact Matrix.rank_submatrix_le (B.map A.subtype) rIdx cIdx

/-- Any `M × r` matrix over `A` containing an `r × r` submatrix with unit determinant admits an
`A`-integral left inverse `L₀ * U = 1`. -/
theorem exists_left_inv_of_submatrix_det_isUnit {M r : ℕ} (U : Matrix (Fin M) (Fin r) A)
    (rowIdx : Fin r ↪ Fin M) (hunit : IsUnit (U.submatrix rowIdx id).det) :
    ∃ L₀ : Matrix (Fin r) (Fin M) A, L₀ * U = 1 := by
  classical
  let S : Matrix (Fin r) (Fin r) A := U.submatrix rowIdx id
  let Sinv : Matrix (Fin r) (Fin r) A := S⁻¹
  have hSinv : Sinv * S = 1 := Matrix.nonsing_inv_mul S hunit
  let L₀ : Matrix (Fin r) (Fin M) A := Matrix.of fun j i =>
    if h : ∃ k : Fin r, rowIdx k = i then Sinv j h.choose else 0
  refine ⟨L₀, ?_⟩
  ext j k
  rw [Matrix.mul_apply]
  have hsum : (∑ i : Fin M, L₀ j i * U i k) = ∑ t : Fin r, Sinv j t * S t k := by
    have hsub : (∑ i ∈ Finset.univ.map rowIdx, L₀ j i * U i k) =
        ∑ i : Fin M, L₀ j i * U i k := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      have hnot : ¬ ∃ t : Fin r, rowIdx t = i := fun ⟨t, ht⟩ =>
        hi (Finset.mem_map.mpr ⟨t, Finset.mem_univ t, ht⟩)
      simp only [L₀, Matrix.of_apply, dite_eq_right hnot, zero_mul]
    rw [← hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hex : ∃ u : Fin r, rowIdx u = rowIdx t := ⟨t, rfl⟩
    have hch : hex.choose = t := rowIdx.injective hex.choose_spec
    simp only [L₀, Matrix.of_apply, dite_eq_left hex, hch, S, Matrix.submatrix_apply, id_eq]
  rw [hsum, ← Matrix.mul_apply]
  exact congrArg Subtype.val (congrFun (congrFun hSinv j) k)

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
  classical
  let res := IsLocalRing.residue A
  let κ := IsLocalRing.ResidueField A
  have hcol_mem : ∀ j : Fin r,
      ∃ c : Fin r → F, (B₁.map A.subtype) *ᵥ c = (B₂.map A.subtype).col j := by
    intro j
    have hj : (B₂.map A.subtype).col j ∈ LinearMap.range (B₂.map A.subtype).mulVecLin := by
      refine ⟨Pi.single j 1, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rw [← hspan] at hj
    exact hj
  choose cols hcols using hcol_mem
  let C : Matrix (Fin r) (Fin r) F := Matrix.of fun i j => cols j i
  have hB₂_eq : B₂.map A.subtype = B₁.map A.subtype * C := by
    ext i j
    have hj := congrFun (hcols j) i
    simp only [Matrix.mulVec, dotProduct, Matrix.col_apply] at hj
    simp only [Matrix.mul_apply, C, Matrix.of_apply]
    exact hj.symm
  have hC_mem : ∀ i j : Fin r, C i j ∈ A := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i₀, j₀, hnotA⟩ := hnot
    have hC_ne : (fun p : Fin r × Fin r => C p.1 p.2) ≠ 0 := by
      intro h0
      have hzero : C i₀ j₀ = 0 := congrFun h0 (i₀, j₀)
      exact hnotA (hzero ▸ A.zero_mem)
    obtain ⟨p₀, hp₀_ne, hp₀_div⟩ := exists_div_mem_of_ne_zero A (fun p : Fin r × Fin r => C p.1 p.2)
      hC_ne
    have hinv_mem : (C p₀.1 p₀.2)⁻¹ ∈ A := by
      rcases A.mem_or_inv_mem (C p₀.1 p₀.2) with hmem | hinv
      · exfalso
        have hmul : C i₀ j₀ = (C i₀ j₀ / C p₀.1 p₀.2) * C p₀.1 p₀.2 := by field_simp [hp₀_ne]
        exact hnotA (hmul ▸ A.mul_mem _ _ (hp₀_div (i₀, j₀)) hmem)
      · exact hinv
    have hinv_max : (⟨(C p₀.1 p₀.2)⁻¹, hinv_mem⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨u, hu_eq⟩ := hu
      have hprod : ((u⁻¹ : Aˣ) : A).val = C p₀.1 p₀.2 := by
        have h1 : (((u : A) : F)) * (((u⁻¹ : Aˣ) : A) : F) = 1 := by
          have hu1 : (u : A) * ((u⁻¹ : Aˣ) : A) = 1 := u.mul_inv
          exact_mod_cast congrArg Subtype.val hu1
        rw [hu_eq] at h1
        change (C p₀.1 p₀.2)⁻¹ * (((u⁻¹ : Aˣ) : A) : F) = 1 at h1
        exact ((inv_mul_eq_one₀ hp₀_ne).mp h1).symm
      have hmem : C p₀.1 p₀.2 ∈ A := hprod ▸ ((u⁻¹ : Aˣ) : A).property
      have hmul : C i₀ j₀ = (C i₀ j₀ / C p₀.1 p₀.2) * C p₀.1 p₀.2 := by field_simp [hp₀_ne]
      exact hnotA (hmul ▸ A.mul_mem _ _ (hp₀_div (i₀, j₀)) hmem)
    let D : Matrix (Fin r) (Fin r) A := Matrix.of fun i j => ⟨C i j / C p₀.1 p₀.2, hp₀_div (i, j)⟩
    let c₀ : A := ⟨(C p₀.1 p₀.2)⁻¹, hinv_mem⟩
    have hprod_A : B₁ * D = c₀ • B₂ := by
      ext i j
      have hB₂ij : (B₂ i j : F) = ∑ k : Fin r, (B₁ i k : F) * C k j := by
        simpa only [Matrix.map_apply, Matrix.mul_apply, ValuationSubring.coe_subtype] using
          congrFun (congrFun hB₂_eq i) j
      have hlhs : ((B₁ * D) i j : F) = ∑ k : Fin r, (B₁ i k : F) * (C k j / C p₀.1 p₀.2) := by
        change ((B₁ * D).map A.subtype) i j = _
        rw [Matrix.map_mul, Matrix.mul_apply]
        rfl
      have hrhs : ((c₀ • B₂) i j : F) = (C p₀.1 p₀.2)⁻¹ * (B₂ i j : F) := rfl
      sum_ring [hlhs, hrhs, hB₂ij, div_eq_mul_inv]
    have hres_zero : (B₁.map res) * (D.map res) = 0 := by
      rw [← Matrix.map_mul, hprod_A]
      have hc0 : res c₀ = 0 := (IsLocalRing.residue_eq_zero_iff c₀).mpr hinv_max
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hc0, zero_mul,
        Matrix.zero_apply]
    have hD_col : (B₁.map res) *ᵥ (D.map res).col p₀.2 = 0 := by
      ext i
      have h := congrFun (congrFun hres_zero i) p₀.2
      simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply,
        Matrix.zero_apply, Pi.zero_apply] using h
    have hB₁_inj : Function.Injective (B₁.map res).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]
      have hrn := LinearMap.finrank_range_add_finrank_ker (B₁.map res).mulVecLin
      rw [Matrix.finrank_range_mulVecLin, hr₁, Module.finrank_fin_fun] at hrn
      omega
    have hcol0 : (D.map res).col p₀.2 = 0 := hB₁_inj (by
      rw [map_zero]
      exact hD_col)
    have h1 : res (D p₀.1 p₀.2) = 0 := congrFun hcol0 p₀.1
    have hD1 : D p₀.1 p₀.2 = 1 := Subtype.ext (div_self hp₀_ne)
    rw [hD1, map_one] at h1
    exact one_ne_zero h1
  let CA : Matrix (Fin r) (Fin r) A := Matrix.of fun i j => ⟨C i j, hC_mem i j⟩
  have hB₂A : B₂ = B₁ * CA := by
    ext i j
    change (B₂.map A.subtype) i j = ((B₁ * CA).map A.subtype) i j
    rw [Matrix.map_mul, hB₂_eq]
    rfl
  have hle : LinearMap.range (B₂.map res).mulVecLin ≤ LinearMap.range (B₁.map res).mulVecLin := by
    rw [hB₂A, Matrix.map_mul, Matrix.mulVecLin_mul]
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
  rw [IsLocalRing.ResidueField.map_residue]
  rw [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  rfl

end PowerSeriesValuation

end Cslib.Tensor
