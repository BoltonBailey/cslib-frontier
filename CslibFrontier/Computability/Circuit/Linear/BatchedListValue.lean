/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.FourierSpectralPlane
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Closed
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Three-party list tensors, Zariski diagonal degeneration, and sparse dictionaries

This module develops the spectral list-value calculus for matrices over a field equipped with a
homogeneous, jointly convex spectral plane `S : SpectralSpace K Plane`, directly on canonical
`Cslib.PartyTensor` and `Cslib.PartyTensor.SpectralSpace`:

1. **List tensors & block additivity:** `listTensor U` encodes `∑_j u_j ⊗ e_j ⊗ e_j` on three
   parties; its spectral value `listValue` is subadditive, monotone under left multiplication and
   diagonal scaling, bounded by column count, and strictly additive on block-diagonal matrices
   (`listValue_blockDiagonal`).
2. **Zariski diagonal-block degeneration:** scaling block-upper-triangular `U` by `t ^ (j - i)` and
   applying `PricedSpace.price_le_of_vanish` bounds the diagonal blocks by `U`
   (`listValue_diagonalBlocks_le`).
3. **Rank transport & sparse dictionary bound:** factoring a matrix through its rank bounds its
   planar list price via any intermediate hub (`listPrice_rank_le`), and Jensen's inequality on row
   supports bounds `listValue φ (Q * U)` purely by `matrixEntryCount U` (`listValue_dictionary_le`).

## Main definitions

* `Cslib.Circuits.listTensor`, `Cslib.Circuits.listValue`: the 3-party list tensor of a matrix and
  its value at a spectral point.
* `Cslib.Circuits.matrixEntryCount`: number of nonzero entries of a matrix.

## Main results

* `Cslib.Circuits.listValue_blockDiagonal`: strict additivity of `listValue` on block-diagonal
  matrices at an additive spectral point.
* `Cslib.Circuits.listValue_diagonalBlocks_le`: Zariski degeneration from a block-upper-triangular
  matrix to its diagonal blocks.
* `Cslib.Circuits.listPrice_rank_le`, `Cslib.Circuits.listValue_single_le`: hub-transport rank and
  rank-1 column-support bounds.
* `Cslib.Circuits.listValue_dictionary_le`: sparse dictionary upper bound via Jensen's inequality.

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Section 3
-/

public section

namespace Cslib.Circuits

open Cslib.PartyTensor Finset Module
open scoped BigOperators Matrix

/-- A spectral point is strictly positive on any tensor with a nonzero entry. -/
theorem spectralPoint_pos_of_entry_ne_zero {K : Type*} [Field K] {I : Type} [Fintype I]
    [DecidableEq I] [Nonempty I] (F : SpectralPoint K I) {t : PartyTensor K I}
    {y : ∀ p, t.Index p} (hy : t.entry y ≠ 0) : 0 < F t :=
  zero_lt_one.trans_le (F.toUpperFunctional.one_le hy)

/-- Dividing a spectral-space price by `log 2` expresses it in base-2 logarithm form. -/
theorem price_div_log_two {K X : Type*} [Field K] [PseudoMetricSpace X] [DecidableEq X]
    (S : SpectralSpace K X) {I : Type} [Fintype I] [DecidableEq I]
    (z : I → X) (t : PartyTensor K I) :
    S.toPricedSpace.price z t / Real.log 2 =
      S.delta (univ.image z) * Real.logb 2 (S.point z t) := by
  change (S.delta (univ.image z) * Real.log (S.point z t)) / Real.log 2 = _
  rw [Real.logb, mul_div_assoc]

/-- Half-perimeter formula for the 3-point image of `![x, a, b]` in `Plane`. -/
theorem delta_image_fin3 {K : Type*} [Field K] [Infinite K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    (x a b : Plane) :
    S.delta (univ.image ![x, a, b]) = (dist x a + dist x b + dist a b) / 2 := by
  have himg : (univ : Finset (Fin 3)).image ![x, a, b] = {x, a, b} := by
    ext p
    simp [Fin.exists_fin_succ, eq_comm]
  rw [himg, delta_triangle_eq_half_perimeter S hhom hconv x a b, dist_comm b x]
  ring

/-- An additive spectral point evaluates any tensor entry-equivalent to `A.directSum B` to
`φ A + φ B`. -/
theorem spectralPoint_eq_add_of_directSum_equiv {K : Type*} [CommSemiring K] {I : Type}
    [Fintype I] [DecidableEq I] {φ : SpectralPoint K I} (hadd : φ.IsAdditive)
    {T A B : PartyTensor K I} (e : ∀ i, T.Index i ≃ (A.directSum B).Index i)
    (h : ∀ z, T.entry z = (A.directSum B).entry (fun i => e i (z i))) :
    φ T = φ A + φ B := by
  have h1 : T ≤ A.directSum B := le_of_entry_eq (fun i => e i) h
  have h2 : A.directSum B ≤ T := le_of_entry_eq (fun i => (e i).symm) fun z => by
    have hz := h (fun i => (e i).symm (z i))
    have hfun : (fun i => e i ((e i).symm (z i))) = z := funext fun i => (e i).apply_symm_apply _
    rw [hfun] at hz
    exact hz.symm
  exact (le_antisymm (φ.toUpperFunctional.monotone h1) (φ.toUpperFunctional.monotone h2)).trans
    (hadd A B)

/-! ### Three-party list tensors and spectral list values -/

section ListTensor

/-- Dependent 3-tuple builder on `Fin 3`. -/
@[expose] def fin3Tuple {F : Fin 3 → Sort*} (a : F 0) (b : F 1) (c : F 2) : ∀ i : Fin 3, F i
  | 0 => a
  | 1 => b
  | 2 => c

/-- The leg index types `(R, C, C)` of a 3-party list tensor. -/
abbrev listLeg (R C : Type) : Fin 3 → Type
  | 0 => R
  | 1 => C
  | 2 => C

instance listLegFintype (R C : Type) [Fintype R] [Fintype C] :
    ∀ i : Fin 3, Fintype (listLeg R C i)
  | 0 => inferInstanceAs (Fintype R)
  | 1 => inferInstanceAs (Fintype C)
  | 2 => inferInstanceAs (Fintype C)

instance listLegDecidableEq (R C : Type) [DecidableEq R] [DecidableEq C] :
    ∀ i : Fin 3, DecidableEq (listLeg R C i)
  | 0 => inferInstanceAs (DecidableEq R)
  | 1 => inferInstanceAs (DecidableEq C)
  | 2 => inferInstanceAs (DecidableEq C)

/-- The 3-party list tensor of `U : Matrix R C K`: entry `(r, c₁, c₂)` equals `U r c₁` when
`c₁ = c₂` and `0` otherwise. -/
@[expose] def listTensor {K : Type*} [Zero K] {R C : Type} [Fintype R] [Fintype C]
    [DecidableEq R] [DecidableEq C] (U : Matrix R C K) : PartyTensor K (Fin 3) where
  Index := listLeg R C
  entry z := if (z 1 : C) = z 2 then U (z 0) (z 1) else 0

/-- Evaluation of a matrix's 3-party list tensor at a spectral point. -/
@[expose] noncomputable def listValue {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (φ : SpectralPoint K (Fin 3)) (U : Matrix R C K) : ℝ :=
  φ (listTensor U)

/-- A list tensor has a nonzero entry if and only if the underlying matrix is nonzero. -/
theorem exists_listTensor_entry_ne_zero_iff {K : Type*} [Zero K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {U : Matrix R C K} :
    (∃ z, (listTensor U).entry z ≠ 0) ↔ U ≠ 0 := by
  constructor
  · rintro ⟨z, hz⟩ rfl
    simp [listTensor] at hz
  · intro hU
    by_contra! hall
    apply hU
    ext r c
    have hz := hall (fin3Tuple (F := listLeg R C) r c c)
    simpa [listTensor, fin3Tuple] using hz

/-- The spectral list value is nonnegative. -/
theorem listValue_nonneg {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (φ : SpectralPoint K (Fin 3)) (U : Matrix R C K) :
    0 ≤ listValue φ U :=
  φ.toUpperFunctional.nonneg _

/-- The zero matrix has list value `0`. -/
@[simp]
theorem listValue_zero {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (φ : SpectralPoint K (Fin 3)) :
    listValue φ (0 : Matrix R C K) = 0 :=
  φ.toUpperFunctional.eq_zero fun z => by simp only [listTensor, Matrix.zero_apply, ite_self]

/-- The list tensor of a sum restricts from the block direct sum of the summands. -/
private theorem listTensor_add_le {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] (U V : Matrix R C K) :
    listTensor (U + V) ≤ (listTensor U).directSum (listTensor V) := by
  refine le_directSum_iff_exists_add.mpr ⟨(listTensor U).entry, (listTensor V).entry, ?_, ?_, ?_⟩
  · intro z
    let z0 : R := z 0
    let z1 : C := z 1
    let z2 : C := z 2
    change (if z1 = z2 then (U + V) z0 z1 else 0) =
      (if z1 = z2 then U z0 z1 else 0) + (if z1 = z2 then V z0 z1 else 0)
    by_cases h : z1 = z2 <;> simp [h]
  · exact le_rfl
  · exact le_rfl

/-- An additive spectral point is subadditive on list values. -/
theorem listValue_add_le {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {φ : SpectralPoint K (Fin 3)} (hadd : φ.IsAdditive) (U V : Matrix R C K) :
    listValue φ (U + V) ≤ listValue φ U + listValue φ V := by
  calc listValue φ (U + V)
      ≤ φ ((listTensor U).directSum (listTensor V)) :=
        φ.toUpperFunctional.monotone (listTensor_add_le U V)
    _ = listValue φ U + listValue φ V := hadd _ _

/-- Finite-sum subadditivity of list values at an additive spectral point. -/
theorem listValue_sum_le {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {φ : SpectralPoint K (Fin 3)} (hadd : φ.IsAdditive)
    {ι : Type*} (s : Finset ι) (f : ι → Matrix R C K) :
    listValue φ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, listValue φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (listValue_add_le hadd _ _).trans (add_le_add_right ih _)

/-- Only the labels of nonzero columns need to be supplied to the three legs of a list tensor. -/
private theorem listTensor_restricts_supported {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (U : Matrix R C K) (s : Finset C) (hs : ∀ r c, c ∉ s → U r c = 0) :
    listTensor U ≤ unit K (Fin 3) s.card := by
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  refine le_unit_iff.mpr ⟨fun k => fin3Tuple (F := fun p => (listTensor U).Index p → K)
    (fun (r : R) => U r (e k).val) (fun (c : C) => if c = (e k).val then 1 else 0)
    (fun (c : C) => if c = (e k).val then 1 else 0), fun z => ?_⟩
  let z0 : R := z 0
  let z1 : C := z 1
  let z2 : C := z 2
  simp only [Fin.prod_univ_three]
  change (if z1 = z2 then U z0 z1 else 0) =
    ∑ k : Fin s.card, U z0 (e k).val * (if z1 = (e k).val then 1 else 0) *
      (if z2 = (e k).val then 1 else 0)
  have hsum : (∑ k : Fin s.card, U z0 (e k).val * (if z1 = (e k).val then 1 else 0) *
      (if z2 = (e k).val then 1 else 0)) = if z1 = z2 then U z0 z1 else 0 := by
    rw [Equiv.sum_comp e (fun c : s =>
      U z0 c.val * (if z1 = c.val then 1 else 0) * (if z2 = c.val then 1 else 0))]
    rw [Finset.sum_coe_sort s (fun c : C =>
      U z0 c * (if z1 = c then 1 else 0) * (if z2 = c then 1 else 0))]
    rw [Finset.sum_subset (Finset.subset_univ s) (fun c _ hc => by simp [hs z0 c hc])]
    rw [Finset.sum_eq_single z1]
    · by_cases h : z1 = z2
      · rw [ite_eq_left h, ite_eq_left rfl, ite_eq_left h.symm, mul_one, mul_one]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
    · intro c _ hc
      rw [ite_eq_right (Ne.symm hc), mul_zero, zero_mul]
    · simp
  exact hsum.symm

/-- Sending the column index to all three legs bounds `listValue` by the number of columns. -/
theorem listValue_le_columns {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {φ : SpectralPoint K (Fin 3)} (hunit : ∀ m, 1 ≤ m → φ (unit K (Fin 3) m) = m)
    (U : Matrix R C K) :
    listValue φ U ≤ Fintype.card C := by
  rcases isEmpty_or_nonempty C with hC | hC
  · have hU : U = 0 := by ext _ c; exact isEmptyElim c
    rw [hU, listValue_zero]
    exact Nat.cast_nonneg _
  · have hle := φ.toUpperFunctional.monotone (listTensor_restricts_supported U Finset.univ
      (fun _ _ hc => absurd (Finset.mem_univ _) hc))
    rw [Finset.card_univ, hunit (Fintype.card C) Fintype.card_pos] at hle
    exact hle

/-- Left multiplication acts locally on leg `0` of `listTensor`. -/
private theorem listTensor_mul_le {K : Type*} [CommSemiring K] {R C D : Type}
    [Fintype R] [Fintype C] [Fintype D] [DecidableEq R] [DecidableEq C] [DecidableEq D]
    (Q : Matrix D R K) (U : Matrix R C K) :
    listTensor (Q * U) ≤ listTensor U := by
  let L : LocalMap K (listTensor U).Index (listTensor (Q * U)).Index :=
    ⟨fun i => match i with
      | 0 => Q
      | 1 => fun (a b : C) => if a = b then 1 else 0
      | 2 => fun (a b : C) => if a = b then 1 else 0⟩
  refine ⟨L, funext fun z => ?_⟩
  let eqv : (R × C × C) ≃ (∀ i : Fin 3, (listTensor U).Index i) :=
    { toFun := fun p => fin3Tuple (F := listLeg R C) p.fst p.snd.fst p.snd.snd
      invFun := fun a => (a 0, a 1, a 2)
      left_inv := fun _ => rfl
      right_inv := fun a => by funext i; fin_cases i <;> rfl }
  rw [LocalMap.eval, ← Equiv.sum_comp eqv (fun a => (∏ p, L.matrix p (z p) (a p)) *
    (listTensor U).entry a), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  let z0 : D := z 0
  let z1 : C := z 1
  let z2 : C := z 2
  have hterm (r : R) (c₁ c₂ : C) :
      (∏ p : Fin 3, L.matrix p (z p) (eqv (r, c₁, c₂) p)) *
        (listTensor U).entry (eqv (r, c₁, c₂)) =
      (Q z0 r * (if z1 = c₁ then (1 : K) else 0) * (if z2 = c₂ then 1 else 0)) *
        (if c₁ = c₂ then U r c₁ else 0) := by
    rw [Fin.prod_univ_three]; rfl
  simp_rw [hterm]
  have hinner (r : R) :
      (∑ c₁ : C, ∑ c₂ : C,
        (Q z0 r * (if z1 = c₁ then (1 : K) else 0) * (if z2 = c₂ then 1 else 0)) *
          (if c₁ = c₂ then U r c₁ else 0)) =
      if z1 = z2 then Q z0 r * U r z1 else 0 := by
    rw [Finset.sum_eq_single z1]
    · rw [Finset.sum_eq_single z2]
      · simp only [↓reduceIte, mul_one]
        by_cases h : z1 = z2 <;> simp [h]
      · intro c₂ _ hc₂; simp [Ne.symm hc₂]
      · simp
    · intro c₁ _ hc₁; simp [Ne.symm hc₁]
    · simp
  simp_rw [hinner]
  change (∑ r : R, if z1 = z2 then Q z0 r * U r z1 else 0) =
    if z1 = z2 then (Q * U) z0 z1 else 0
  by_cases h : z1 = z2
  · simp [h, Matrix.mul_apply]
  · simp [h]

/-- A left factor cannot increase `listValue`. -/
theorem listValue_mul_le {K : Type*} [CommSemiring K] {R C D : Type}
    [Fintype R] [Fintype C] [Fintype D] [DecidableEq R] [DecidableEq C] [DecidableEq D]
    (φ : SpectralPoint K (Fin 3)) (Q : Matrix D R K) (U : Matrix R C K) :
    listValue φ (Q * U) ≤ listValue φ U :=
  φ.toUpperFunctional.monotone (listTensor_mul_le Q U)

/-- Diagonal row and column scalings cannot increase `listValue`. -/
theorem listValue_scale_le {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (φ : SpectralPoint K (Fin 3)) (U : Matrix R C K) (a : R → K) (b : C → K) :
    listValue φ (Matrix.of fun r c => a r * U r c * b c) ≤ listValue φ U := by
  refine φ.toUpperFunctional.monotone (le_of_map
    (fun i => match i with
      | 0 => a
      | 1 => b
      | 2 => fun _ => 1)
    (fun _ x => x) fun z => ?_)
  let z0 : R := z 0
  let z1 : C := z 1
  let z2 : C := z 2
  change (if z1 = z2 then a z0 * U z0 z1 * b z1 else 0) =
    (∏ p : Fin 3, _) * (if z1 = z2 then U z0 z1 else 0)
  rw [Fin.prod_univ_three]
  change (if z1 = z2 then a z0 * U z0 z1 * b z1 else 0) =
    (a z0 * b z1 * 1) * (if z1 = z2 then U z0 z1 else 0)
  by_cases h : z1 = z2
  · rw [ite_eq_left h, ite_eq_left h]; ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Reindexing rows and columns by bijections preserves `listValue`. -/
theorem listValue_reindex {K : Type*} [CommSemiring K] {R C D E : Type}
    [Fintype R] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq R] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    (φ : SpectralPoint K (Fin 3)) (U : Matrix R C K) (r : D ≃ R) (c : E ≃ C) :
    listValue φ (U.submatrix r c) = listValue φ U := by
  have h1 : listTensor (U.submatrix r c) ≤ listTensor U := by
    refine le_of_entry_eq (fun i => match i with | 0 => r | 1 => c | 2 => c) fun z => ?_
    let z0 : D := z 0
    let z1 : E := z 1
    let z2 : E := z 2
    change (if z1 = z2 then U (r z0) (c z1) else 0) =
      if c z1 = c z2 then U (r z0) (c z1) else 0
    simp [c.apply_eq_iff_eq]
  have h2 : listTensor U ≤ listTensor (U.submatrix r c) := by
    refine le_of_entry_eq (fun i => match i with
      | 0 => r.symm | 1 => c.symm | 2 => c.symm) fun z => ?_
    let z0 : R := z 0
    let z1 : C := z 1
    let z2 : C := z 2
    change (if z1 = z2 then U z0 z1 else 0) =
      if c.symm z1 = c.symm z2 then U (r (r.symm z0)) (c (c.symm z1)) else 0
    simp [c.symm.apply_eq_iff_eq]
  exact le_antisymm (φ.toUpperFunctional.monotone h1) (φ.toUpperFunctional.monotone h2)

/-- An additive spectral point is additive on 2-block diagonal matrices. -/
theorem listValue_fromBlocks {K : Type*} [CommSemiring K] {R C D E : Type}
    [Fintype R] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq R] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    {φ : SpectralPoint K (Fin 3)} (hadd : φ.IsAdditive) (U : Matrix R C K) (V : Matrix D E K) :
    listValue φ (Matrix.fromBlocks U 0 0 V) = listValue φ U + listValue φ V := by
  let e : ∀ i : Fin 3, (listTensor (Matrix.fromBlocks U 0 0 V)).Index i ≃
      ((listTensor U).directSum (listTensor V)).Index i :=
    fun | 0 => Equiv.refl _ | 1 => Equiv.refl _ | 2 => Equiv.refl _
  refine spectralPoint_eq_add_of_directSum_equiv hadd e fun z => ?_
  let z0 : R ⊕ D := z 0
  let z1 : C ⊕ E := z 1
  let z2 : C ⊕ E := z 2
  have hEq : (fun i => e i (z i)) =
      fin3Tuple (F := ((listTensor U).directSum (listTensor V)).Index) z0 z1 z2 := by
    funext i; fin_cases i <;> rfl
  rw [hEq]
  change (if z1 = z2 then Matrix.fromBlocks U 0 0 V z0 z1 else 0) = _
  rcases z0 with r | d <;> rcases z1 with c₁ | e₁ <;> rcases z2 with c₂ | e₂
  · convert (directSum_entry_inl (listTensor U) (listTensor V)
      (fin3Tuple (F := listLeg R C) r c₁ c₂)).symm using 1
    · by_cases h : c₁ = c₂ <;> simp [listTensor, fin3Tuple, Sum.inl.injEq, h]
    · congr 1; funext i; fin_cases i <;> rfl
  · rw [ite_eq_right Sum.inl_ne_inr]
    exact (directSum_entry_mixed _ _ _ (a := (0 : Fin 3)) (b := 2) rfl rfl).symm
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ite_self]
    exact (directSum_entry_mixed _ _ _ (a := (0 : Fin 3)) (b := 1) rfl rfl).symm
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, ite_self]
    exact (directSum_entry_mixed _ _ _ (a := (0 : Fin 3)) (b := 1) rfl rfl).symm
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ite_self]
    exact (directSum_entry_mixed _ _ _ (a := (1 : Fin 3)) (b := 0) rfl rfl).symm
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ite_self]
    exact (directSum_entry_mixed _ _ _ (a := (1 : Fin 3)) (b := 0) rfl rfl).symm
  · rw [ite_eq_right Sum.inr_ne_inl]
    exact (directSum_entry_mixed _ _ _ (a := (2 : Fin 3)) (b := 0) rfl rfl).symm
  · convert (directSum_entry_inr (listTensor U) (listTensor V)
      (fin3Tuple (F := listLeg D E) d e₁ e₂)).symm using 1
    · by_cases h : e₁ = e₂ <;> simp [listTensor, fin3Tuple, Sum.inr.injEq, h]
    · congr 1; funext i; fin_cases i <;> rfl

private def splitFirstBlock (R : Type) (J : ℕ) : R ⊕ (R × Fin J) ≃ R × Fin (J + 1) where
  toFun := Sum.elim (fun r => (r, 0)) (fun p => (p.fst, p.snd.succ))
  invFun p := Fin.cases (.inl p.fst) (fun j => .inr (p.fst, j)) p.snd
  left_inv p := by rcases p with r | ⟨r, j⟩ <;> simp
  right_inv p := by rcases p with ⟨r, j⟩; cases j using Fin.cases <;> simp

/-- An additive spectral point sums list values across a finite block-diagonal matrix. -/
theorem listValue_blockDiagonal {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    {φ : SpectralPoint K (Fin 3)} (hadd : φ.IsAdditive) {J : ℕ} (U : Fin J → Matrix R C K) :
    listValue φ (Matrix.blockDiagonal U) = ∑ j, listValue φ (U j) := by
  induction J with
  | zero =>
    have he : Matrix.blockDiagonal U = 0 := by ext ⟨_, j⟩; exact j.elim0
    rw [he, listValue_zero]
    simp
  | succ J ih =>
    have he : (Matrix.blockDiagonal U).submatrix (splitFirstBlock R J) (splitFirstBlock C J) =
        Matrix.fromBlocks (U 0) 0 0 (Matrix.blockDiagonal fun j => U j.succ) := by
      ext r c
      rcases r with r | ⟨r, i⟩ <;> rcases c with c | ⟨c, j⟩ <;>
        simp [splitFirstBlock, Matrix.blockDiagonal_apply, Ne.symm (Fin.succ_ne_zero _)]
    rw [← listValue_reindex φ (Matrix.blockDiagonal U) (splitFirstBlock R J) (splitFirstBlock C J),
      he, listValue_fromBlocks hadd, ih, Fin.sum_univ_succ]

end ListTensor

/-! ### Zariski degeneration to diagonal blocks -/

section DiagonalDegeneration

private def upperScaleMatrix {K : Type*} [CommRing K] {R C : Type} {M : ℕ}
    (U : Matrix (R × Fin M) (C × Fin M) K) (t : K) : Matrix (R × Fin M) (C × Fin M) K :=
  Matrix.of fun ai bj => if ai.snd ≤ bj.snd then t ^ (bj.snd.val - ai.snd.val) * U ai bj else 0

private theorem listTensor_upperScale_le {K : Type*} [Field K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {M : ℕ}
    (U : Matrix (R × Fin M) (C × Fin M) K)
    (hupper : ∀ a b i j, j < i → U (a, i) (b, j) = 0) {t : K} (ht : t ≠ 0) :
    listTensor (upperScaleMatrix U t) ≤ listTensor U := by
  refine le_of_map
    (fun i => match i with
      | 0 => fun (ai : R × Fin M) => (t ^ ai.snd.val)⁻¹
      | 1 => fun (bj : C × Fin M) => t ^ bj.snd.val
      | 2 => fun _ => 1)
    (fun _ x => x) fun z => ?_
  let z0 : R × Fin M := z 0; let z1 : C × Fin M := z 1; let z2 : C × Fin M := z 2
  rw [Fin.prod_univ_three]
  change (if z1 = z2 then (if z0.snd ≤ z1.snd then t ^ (z1.snd.val - z0.snd.val) * U z0 z1 else 0)
    else 0) = ((t ^ z0.snd.val)⁻¹ * t ^ z1.snd.val * 1) * (if z1 = z2 then U z0 z1 else 0)
  rw [mul_one]
  by_cases h12 : z1 = z2
  · rw [ite_eq_left h12, ite_eq_left h12]
    by_cases hle : z0.snd ≤ z1.snd
    · rw [ite_eq_left hle, (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ ht)).mpr
        (by rw [← pow_add, Nat.add_sub_of_le hle])]
    · have h0 : U z0 z1 = 0 := hupper z0.fst z1.fst z0.snd z1.snd (lt_of_not_ge hle)
      rw [ite_eq_right hle, h0, mul_zero]
  · rw [ite_eq_right h12, ite_eq_right h12, mul_zero]

/-- **Zariski diagonal-block degeneration:** for any infinite field `K`, spectral space `S`,
positive-rate 3-site placement `z`, and block-upper-triangular matrix `U`, the list value of its
block-diagonal part is at most the list value of `U`. -/
theorem listValue_diagonalBlocks_le {K X : Type*} [Field K] [Infinite K]
    [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
    {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] {M : ℕ}
    (z : Fin 3 → X) (hd : 0 < S.delta (univ.image z))
    (U : Matrix (R × Fin M) (C × Fin M) K)
    (hupper : ∀ a b i j, j < i → U (a, i) (b, j) = 0) :
    listValue (S.point z) (Matrix.blockDiagonal fun i => U.submatrix (·, i) (·, i)) ≤
      listValue (S.point z) U := by
  let D : Matrix (R × Fin M) (C × Fin M) K :=
    Matrix.blockDiagonal fun i => U.submatrix (·, i) (·, i)
  change listValue (S.point z) D ≤ listValue (S.point z) U
  by_cases hD0 : D = 0
  · rw [hD0, listValue_zero]
    exact listValue_nonneg _ _
  have hDne : ∃ y, (listTensor D).entry y ≠ 0 := exists_listTensor_entry_ne_zero_iff.mpr hD0
  have hUne : ∃ y, (listTensor U).entry y ≠ 0 := exists_listTensor_entry_ne_zero_iff.mpr fun hU0 =>
    hD0 (by ext ⟨a, i⟩ ⟨b, j⟩; simp [D, hU0, Matrix.blockDiagonal_apply])
  have hzero : upperScaleMatrix U 0 = D := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [upperScaleMatrix, Matrix.of_apply, D, Matrix.blockDiagonal_apply,
      Matrix.submatrix_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij]
      split_ifs with hle
      · rw [zero_pow (Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Fin.val_ne_of_ne hij))).ne', zero_mul]
      · rfl
  let P (x : ∀ p, (listTensor U).Index p) : Polynomial K :=
    let x0 : R × Fin M := x 0
    let x1 : C × Fin M := x 1
    let x2 : C × Fin M := x 2
    if x1 = x2 then
      if x0.snd ≤ x1.snd then
        Polynomial.X ^ (x1.snd.val - x0.snd.val) * Polynomial.C (U x0 x1)
      else 0
    else 0
  have hPeval (t : K) : (fun x => (P x).eval t) = (listTensor (upperScaleMatrix U t)).entry := by
    funext x
    let x0 : R × Fin M := x 0; let x1 : C × Fin M := x 1; let x2 : C × Fin M := x 2
    change (if x1 = x2 then if x0.snd ≤ x1.snd then
        Polynomial.X ^ (x1.snd.val - x0.snd.val) * Polynomial.C (U x0 x1) else 0 else 0).eval t =
      if x1 = x2 then if x0.snd ≤ x1.snd then
        t ^ (x1.snd.val - x0.snd.val) * U x0 x1 else 0 else 0
    split_ifs <;> simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_zero]
  let T : Set ((∀ p, (listTensor U).Index p) → K) :=
    { v | ∃ t : K, t ≠ 0 ∧ v = (listTensor (upperScaleMatrix U t)).entry }
  have hTbound : ∀ v ∈ T, (∃ y, v y ≠ 0) →
      S.toPricedSpace.price z ((listTensor U).withEntry v) ≤
        S.toPricedSpace.price z (listTensor U) := by
    rintro v ⟨t, ht, rfl⟩ ⟨y, hy⟩
    exact S.toPricedSpace.price_le_of_le z (listTensor_upperScale_le U hupper ht) hy
  have hvanish : ∀ F : MvPolynomial (∀ p, (listTensor U).Index p) K,
      (∀ v ∈ T, MvPolynomial.eval v F = 0) → MvPolynomial.eval (listTensor D).entry F = 0 := by
    intro F hF
    let q : Polynomial K := MvPolynomial.eval₂Hom Polynomial.C P F
    have hqeval (t : K) :
        q.eval t = MvPolynomial.eval (listTensor (upperScaleMatrix U t)).entry F := by
      let vt : (∀ p, (listTensor U).Index p) → K := (listTensor (upperScaleMatrix U t)).entry
      have hhom : (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C P) =
          MvPolynomial.eval vt :=
        MvPolynomial.ringHom_ext (fun _ => by simp) fun x => by
          simpa only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Polynomial.coe_evalRingHom,
            MvPolynomial.eval_X] using congrFun (hPeval t) x
      exact RingHom.congr_fun hhom F
    have hq0 : q = 0 := Polynomial.eq_zero_of_infinite_isRoot q <|
      (Set.finite_singleton (0 : K)).infinite_compl.mono fun t ht => by
        change q.eval t = 0
        rw [hqeval t]
        exact hF _ ⟨t, ht, rfl⟩
    have h0 := hqeval 0
    rw [hq0, Polynomial.eval_zero, hzero] at h0
    exact h0.symm
  have hprice : S.toPricedSpace.price z (listTensor D) ≤ S.toPricedSpace.price z (listTensor U) :=
    S.toPricedSpace.price_le_of_vanish z (listTensor U) T hTbound hvanish hDne
  have hDpos : 0 < listValue (S.point z) D :=
    hDne.elim fun _ => spectralPoint_pos_of_entry_ne_zero (S.point z)
  have hUpos : 0 < listValue (S.point z) U :=
    hUne.elim fun _ => spectralPoint_pos_of_entry_ne_zero (S.point z)
  change S.delta (univ.image z) * Real.log (listValue (S.point z) D) ≤
    S.delta (univ.image z) * Real.log (listValue (S.point z) U) at hprice
  exact (Real.log_le_log_iff hDpos hUpos).mp (le_of_mul_le_mul_left hprice hd)

end DiagonalDegeneration

/-! ### Rank factorization, transport, and sparse dictionary bound -/

section SparseDictionary

/-- Transporting leg `0` of a factored list `A * U` with column support `s` through `hub` bounds
its planar spectral price by the `hub` semiperimeter plus the transport distance `x → hub`. -/
private theorem listPrice_factor_le {K : Type*} [Field K] [Infinite K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {R C D : Type} [Fintype R] [Fintype C] [Fintype D] [DecidableEq R] [DecidableEq C]
    (A : Matrix R D K) (U : Matrix D C K) (hAU : A * U ≠ 0)
    (s : Finset C) (hs : ∀ r c, c ∉ s → U r c = 0) (x a b hub : Plane) :
    S.toPricedSpace.price ![x, a, b] (listTensor (A * U)) ≤
      (dist hub a + dist hub b + dist a b) / 2 * Real.log s.card +
        dist x hub * Real.log (Fintype.card D) := by
  classical
  have hU : U ≠ 0 := fun h0 => hAU (by rw [h0, Matrix.mul_zero])
  obtain ⟨yAU, hyAU⟩ := exists_listTensor_entry_ne_zero_iff.mpr hAU
  obtain ⟨yU, hyU⟩ := exists_listTensor_entry_ne_zero_iff.mpr hU
  have hspos : 1 ≤ s.card := by
    obtain ⟨r, c, hrc⟩ : ∃ r c, U r c ≠ 0 := by
      by_contra! h0; exact hU (Matrix.ext fun r c => h0 r c)
    exact Finset.card_pos.mpr ⟨c, by by_contra hc; exact hrc (hs r c hc)⟩
  have hmul := S.toPricedSpace.price_le_of_le ![x, a, b] (listTensor_mul_le A U) hyAU
  have htr := (abs_sub_le_iff.mp
    (S.toPricedSpace.transport ![x, a, b] ![hub, a, b] (listTensor U) hyU)).left
  rw [Fin.sum_univ_three] at htr
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, dist_self, zero_mul,
    add_zero] at htr
  have hsup := S.toPricedSpace.price_le_of_le ![hub, a, b]
    (listTensor_restricts_supported U s hs) hyU
  rw [price_unit_triangle S hhom hconv hub a b hspos, dist_comm b hub] at hsup
  change S.toPricedSpace.price ![x, a, b] (listTensor U) -
      S.toPricedSpace.price ![hub, a, b] (listTensor U) ≤
    dist x hub * Real.log (Fintype.card D) at htr
  linarith

/-- Rank-and-columns price bound for any nonzero matrix `W`. -/
theorem listPrice_rank_le {K : Type*} [Field K] [Infinite K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (W : Matrix R C K) (hW : W ≠ 0) (x a b hub : Plane) :
    S.toPricedSpace.price ![x, a, b] (listTensor W) ≤
      (dist hub a + dist hub b + dist a b) / 2 * Real.log (Fintype.card C) +
        dist x hub * Real.log W.rank := by
  obtain ⟨A, U, hW_eq⟩ := Matrix.exists_eq_mul_rank W
  have hAU : A * U ≠ 0 := hW_eq ▸ hW
  have h := listPrice_factor_le S hhom hconv A U hAU Finset.univ
    (fun _ _ hc => absurd (Finset.mem_univ _) hc) x a b hub
  simpa only [← hW_eq, Finset.card_univ, Fintype.card_fin] using h

/-- A rank-1 matrix supported on `s` columns has triangle list value at most
`|s| ^ (dist a b / δ)`. -/
theorem listValue_single_le {K : Type*} [Field K] [Infinite K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {R C : Type} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (x a b : Plane) (hδ : 0 < (dist x a + dist x b + dist a b) / 2)
    (A : Matrix R (Fin 1) K) (U : Matrix (Fin 1) C K)
    (s : Finset C) (hs : ∀ r c, c ∉ s → U r c = 0) :
    listValue (S.point ![x, a, b]) (A * U) ≤
      (s.card : ℝ) ^ (dist a b / ((dist x a + dist x b + dist a b) / 2)) := by
  by_cases h0 : A * U = 0
  · rw [h0, listValue_zero]
    positivity
  have hspos : (0 : ℝ) < s.card := by
    have hU : U ≠ 0 := fun hu => h0 (by rw [hu, Matrix.mul_zero])
    obtain ⟨r, c, hrc⟩ : ∃ r c, U r c ≠ 0 := by
      by_contra! hall; exact hU (Matrix.ext fun r c => hall r c)
    exact_mod_cast Finset.card_pos.mpr ⟨c, by by_contra hc; exact hrc (hs r c hc)⟩
  have hprice := listPrice_factor_le S hhom hconv A U h0 s hs x a b a
  simp only [dist_self, zero_add, add_self_div_two, Fintype.card_fin, Nat.cast_one,
    Real.log_one, mul_zero, add_zero] at hprice
  have hdel : S.delta (univ.image ![x, a, b]) = (dist x a + dist x b + dist a b) / 2 :=
    delta_image_fin3 S hhom hconv x a b
  change S.delta (univ.image ![x, a, b]) * Real.log (listValue (S.point ![x, a, b]) (A * U)) ≤ _
    at hprice
  rw [hdel] at hprice
  obtain ⟨y, hy⟩ := exists_listTensor_entry_ne_zero_iff.mpr h0
  have hvalpos : 0 < listValue (S.point ![x, a, b]) (A * U) :=
    spectralPoint_pos_of_entry_ne_zero (S.point ![x, a, b]) hy
  have hlog : Real.log (listValue (S.point ![x, a, b]) (A * U)) ≤
      Real.log ((s.card : ℝ) ^ (dist a b / ((dist x a + dist x b + dist a b) / 2))) := by
    rw [Real.log_rpow hspos, div_mul_eq_mul_div]
    exact (le_div_iff₀' hδ).mpr hprice
  exact (Real.log_le_log_iff hvalpos (Real.rpow_pos_of_pos hspos _)).mp hlog

/-- Number of nonzero entries of a matrix. -/
@[expose] def matrixEntryCount {K : Type*} [Zero K] [DecidableEq K]
    {R C : Type} [Fintype R] [Fintype C] (U : Matrix R C K) : ℕ :=
  (Finset.univ.filter fun p : R × C => U p.fst p.snd ≠ 0).card

/-- `matrixEntryCount` equals the sum of row support cardinalities. -/
theorem matrixEntryCount_eq_sum {K : Type*} [Zero K] [DecidableEq K]
    {R C : Type} [Fintype R] [Fintype C] (U : Matrix R C K) :
    matrixEntryCount U = ∑ r : R, (Finset.univ.filter fun c : C => U r c ≠ 0).card := by
  simp only [matrixEntryCount, Finset.card_filter, Fintype.sum_prod_type]

/-- Reindexing a matrix by bijections preserves `matrixEntryCount`. -/
theorem matrixEntryCount_submatrix {K : Type*} [Zero K] [DecidableEq K]
    {R C D E : Type} [Fintype R] [Fintype C] [Fintype D] [Fintype E]
    (U : Matrix R C K) (e : D ≃ R) (f : E ≃ C) :
    matrixEntryCount (U.submatrix e f) = matrixEntryCount U := by
  rw [matrixEntryCount_eq_sum, matrixEntryCount_eq_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.card_filter, Finset.card_filter]
  exact f.sum_comp fun c => if U (e d) c ≠ 0 then 1 else 0

/-- Augmenting `Aᵀ` by an identity block adds `|I|` nonzero entries. -/
theorem matrixEntryCount_fromCols_one {K : Type*} [Semiring K] [Nontrivial K] [DecidableEq K]
    {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I K) :
    matrixEntryCount (Matrix.fromCols (1 : Matrix I I K) Aᵀ) =
      Fintype.card I + matrixEntryCount A := by
  rw [matrixEntryCount_eq_sum, matrixEntryCount_eq_sum]
  simp only [Finset.card_filter, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.transpose_apply]
  rw [Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  congr 1
  have hrow (i : I) : (∑ j : I, if (1 : Matrix I I K) i j ≠ 0 then 1 else 0) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  trans ∑ _i : I, 1
  · exact Finset.sum_congr rfl fun i _ => hrow i
  · simp

private theorem sum_rpow_le_card_mul_mean {R : Type} [Fintype R] [Nonempty R]
    (f : R → ℝ) (hf : ∀ r, 0 ≤ f r) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ r : R, f r ^ p ≤ (Fintype.card R : ℝ) * ((∑ r : R, f r) / Fintype.card R) ^ p := by
  have hR : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have h := (Real.concaveOn_rpow hp hp').le_map_sum (t := Finset.univ)
    (w := fun _ : R => (Fintype.card R : ℝ)⁻¹) (p := f)
    (fun _ _ => by positivity) (by simp [hR.ne']) (fun r _ => hf r)
  simp only [smul_eq_mul, ← Finset.mul_sum] at h
  rw [← div_eq_inv_mul] at h
  rw [mul_comm (Fintype.card R : ℝ)]
  exact (div_le_iff₀ hR).mp (by simpa only [div_eq_inv_mul] using h)

/-- **Sparse dictionary bound:** for any row quotient `Q` and sparse dictionary `U`, the triangle
list value of `Q * U` is bounded purely by the average row support of `U`. -/
theorem listValue_dictionary_le {K : Type*} [Field K] [Infinite K] [DecidableEq K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {R C D : Type} [Fintype R] [Fintype C] [Fintype D] [Nonempty R]
    [DecidableEq C] [DecidableEq D]
    (x a b : Plane) (hδ : 0 < (dist x a + dist x b + dist a b) / 2)
    (Q : Matrix D R K) (U : Matrix R C K) :
    listValue (S.point ![x, a, b]) (Q * U) ≤
      (Fintype.card R : ℝ) *
        ((matrixEntryCount U : ℝ) / Fintype.card R) ^
          (dist a b / ((dist x a + dist x b + dist a b) / 2)) := by
  classical
  have hlen : dist a b ≤ (dist x a + dist x b + dist a b) / 2 := by
    linarith [dist_triangle_left a b x]
  have hdel : 0 < S.delta (univ.image ![x, a, b]) := by
    rw [delta_image_fin3 S hhom hconv x a b]
    exact hδ
  have hadd := S.point_isAdditive ![x, a, b] hdel
  let A (r : R) : Matrix D (Fin 1) K := Matrix.of fun i _ => Q i r
  let V (r : R) : Matrix (Fin 1) C K := Matrix.of fun _ j => U r j
  let supp (r : R) : Finset C := Finset.univ.filter fun c => U r c ≠ 0
  have hsum : Q * U = ∑ r : R, A r * V r := by
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun r _ => by
      rw [Matrix.mul_apply, Fintype.sum_unique]; rfl
  have hsupp (r : R) (i : Fin 1) (c : C) (hc : c ∉ supp r) : V r i c = 0 := by
    simpa [supp, V] using hc
  rw [hsum]
  refine (listValue_sum_le hadd Finset.univ fun r => A r * V r).trans ?_
  refine (Finset.sum_le_sum fun r _ =>
    listValue_single_le S hhom hconv x a b hδ (A r) (V r) (supp r) (hsupp r)).trans ?_
  rw [matrixEntryCount_eq_sum, Nat.cast_sum]
  exact sum_rpow_le_card_mul_mean (fun r => ((supp r).card : ℝ)) (fun _ => by positivity)
    (by positivity) ((div_le_one hδ).mpr hlen)

end SparseDictionary

end Cslib.Circuits
