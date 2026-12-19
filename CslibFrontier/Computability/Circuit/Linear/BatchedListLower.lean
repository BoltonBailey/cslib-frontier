/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.BatchedListValue
public import CslibFrontier.Computability.Circuit.Linear.FourierBlock
import CslibFrontier.Computability.Circuit.Linear.CharacterSaturation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.AdditiveSpectrum

/-!
# Batched Fourier pairing detection, block echelon elimination, and obstruction

This module proves the core block-triangular rank-plus-sparse obstruction
(`Cslib.Circuits.blockTriangular_rankSparse_obstruction`) directly on canonical `Cslib.PartyTensor`,
`Cslib.PartyTensor.SpectralSpace`, and `Cslib.Circuits.FourierBlock`, building on the list-tensor
degeneration and sparse-dictionary theory in `BatchedListValue.lean` and the character-table
rectangle saturation law in `CharacterSaturation.lean`.

## Main results

* `Cslib.Circuits.blockTriangular_rankSparse_obstruction`: exact rank-plus-sparse obstruction for
  block-upper-triangular matrices with augmented Fourier diagonal blocks.

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Section 3
-/

public section

namespace Cslib.Circuits

open Cslib.PartyTensor Finset Module
open scoped BigOperators Matrix

/-! ### Pairing two lists and Gram-matrix phase detection -/

section PairingAndGram

private def pairLeftSites : Fin 3 → Fin 5 := ![4, 0, 2]
private def pairRightSites : Fin 3 → Fin 5 := ![4, 1, 3]
private def pairCornerSites : Fin 4 → Fin 5 := ![0, 1, 2, 3]

private theorem paired_list_restricts {K : Type*} [Field K] {R C D : Type}
    [Fintype R] [Fintype C] [Fintype D] [DecidableEq R] [DecidableEq C] [DecidableEq D]
    (U : Matrix R C K) (V : Matrix R D K) :
    push pairCornerSites (phaseTensor (Uᵀ * V)) ≤
      push pairLeftSites (listTensor U) * push pairRightSites (listTensor V) := by
  let eqK {α : Type} [DecidableEq α] (a b : α) : K := if a = b then 1 else 0
  let L : LocalMap K (push pairLeftSites (listTensor U) * push pairRightSites (listTensor V)).Index
      (push pairCornerSites (phaseTensor (Uᵀ * V))).Index :=
    ⟨fun j => match j with
      | 0 => fun x t => eqK (α := C) (x ⟨0, rfl⟩) (t.fst ⟨1, rfl⟩)
      | 1 => fun x t => eqK (α := D) (x ⟨1, rfl⟩) (t.snd ⟨1, rfl⟩)
      | 2 => fun x t => eqK (α := C) (x ⟨2, rfl⟩) (t.fst ⟨2, rfl⟩)
      | 3 => fun x t => eqK (α := D) (x ⟨3, rfl⟩) (t.snd ⟨2, rfl⟩)
      | 4 => fun _ t => eqK (α := R) (t.fst ⟨0, rfl⟩) (t.snd ⟨0, rfl⟩)⟩
  refine ⟨L, funext fun x => ?_⟩
  let eqv : ((R × C × C) × (R × D × D)) ≃
      (∀ j : Fin 5,
        (push pairLeftSites (listTensor U) * push pairRightSites (listTensor V)).Index j) :=
    { toFun := fun p j =>
        (fun k => fin3Tuple (F := listLeg R C) p.fst.fst p.fst.snd.fst p.fst.snd.snd k.val,
         fun k => fin3Tuple (F := listLeg R D) p.snd.fst p.snd.snd.fst p.snd.snd.snd k.val)
      invFun := fun q =>
        (((q 4).fst ⟨0, rfl⟩, (q 0).fst ⟨1, rfl⟩, (q 2).fst ⟨2, rfl⟩),
         ((q 4).snd ⟨0, rfl⟩, (q 1).snd ⟨1, rfl⟩, (q 3).snd ⟨2, rfl⟩))
      left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun q => by
        funext j
        refine Prod.ext (funext fun ⟨k, hk⟩ => ?_) (funext fun ⟨k, hk⟩ => ?_)
        · fin_cases k <;> (subst hk; rfl)
        · fin_cases k <;> (subst hk; rfl) }
  rw [LocalMap.eval, ← eqv.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  let x0 : C := x 0 ⟨0, rfl⟩
  let x1 : D := x 1 ⟨1, rfl⟩
  let x2 : C := x 2 ⟨2, rfl⟩
  let x3 : D := x 3 ⟨3, rfl⟩
  have hterm (r : R) (c₁ c₂ : C) (s : R) (d₁ d₂ : D) :
      (∏ j : Fin 5, L.matrix j (x j) (eqv ((r, c₁, c₂), (s, d₁, d₂)) j)) *
        (push pairLeftSites (listTensor U) * push pairRightSites (listTensor V)).entry
          (eqv ((r, c₁, c₂), (s, d₁, d₂))) =
      ((if x0 = c₁ then (1 : K) else 0) * (if x1 = d₁ then 1 else 0) *
        (if x2 = c₂ then 1 else 0) * (if x3 = d₂ then 1 else 0) * (if r = s then 1 else 0)) *
        ((if c₁ = c₂ then U r c₁ else 0) * (if d₁ = d₂ then V s d₁ else 0)) := by
    rw [Fin.prod_univ_five, mul_entry]
    rfl
  simp_rw [hterm]
  have hcollapse (r : R) :
      (∑ c₁ : C, ∑ c₂ : C, ∑ s : R, ∑ d₁ : D, ∑ d₂ : D,
        ((if x0 = c₁ then (1 : K) else 0) * (if x1 = d₁ then 1 else 0) *
          (if x2 = c₂ then 1 else 0) * (if x3 = d₂ then 1 else 0) * (if r = s then 1 else 0)) *
          ((if c₁ = c₂ then U r c₁ else 0) * (if d₁ = d₂ then V s d₁ else 0))) =
      (if x0 = x2 then U r x0 else 0) * (if x1 = x3 then V r x1 else 0) := by
    rw [Finset.sum_eq_single x0]
    · rw [Finset.sum_eq_single x2]
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single x1]
          · rw [Finset.sum_eq_single x3]
            · simp
            · intro d₂ _ hd₂; simp [Ne.symm hd₂]
            · simp
          · intro d₁ _ hd₁; simp [Ne.symm hd₁]
          · simp
        · intro s _ hs; simp [Ne.symm hs]
        · simp
      · intro c₂ _ hc₂; simp [Ne.symm hc₂]
      · simp
    · intro c₁ _ hc₁; simp [Ne.symm hc₁]
    · simp
  simp_rw [hcollapse]
  change (∑ r : R, (if x0 = x2 then U r x0 else 0) * (if x1 = x3 then V r x1 else 0)) =
    if x0 = x2 ∧ x1 = x3 then (Uᵀ * V) x0 x1 else 0
  by_cases h02 : x0 = x2 <;> by_cases h13 : x1 = x3 <;>
    simp [h02, h13, Matrix.mul_apply]

/-- Pairing two nonzero lists at a shared center `x` bounds the four-corner phase price of their
Gram matrix `Uᵀ * V`. -/
private theorem paired_list_price_le {K : Type*} [Field K] (S : SpectralSpace K Plane)
    {R C D : Type} [Fintype R] [Fintype C] [Fintype D]
    [DecidableEq R] [DecidableEq C] [DecidableEq D]
    (U : Matrix R C K) (V : Matrix R D K) (hUV : Uᵀ * V ≠ 0)
    (a b c d x : Plane) :
    S.toPricedSpace.price ![a, c, b, d] (phaseTensor (Uᵀ * V)) ≤
      S.toPricedSpace.price ![x, a, b] (listTensor U) +
        S.toPricedSpace.price ![x, c, d] (listTensor V) := by
  have hU : U ≠ 0 := fun h => hUV (by simp [h])
  have hV : V ≠ 0 := fun h => hUV (by simp [h])
  let sites : Fin 5 → Plane := ![a, c, b, d, x]
  obtain ⟨yU, hyU⟩ := exists_listTensor_entry_ne_zero_iff.mpr hU
  obtain ⟨yV, hyV⟩ := exists_listTensor_entry_ne_zero_iff.mpr hV
  obtain ⟨yUV, hyUV⟩ := exists_phaseTensor_entry_ne_zero_iff.mpr hUV
  have hp := S.toPricedSpace.price_le_of_le sites (paired_list_restricts U V)
    (push_entry_ne_zero pairCornerSites hyUV)
  rw [S.toPricedSpace.price_mul sites (push_entry_ne_zero pairLeftSites hyU)
      (push_entry_ne_zero pairRightSites hyV),
    S.toPricedSpace.price_push, S.toPricedSpace.price_push, S.toPricedSpace.price_push] at hp
  have hc : sites ∘ pairCornerSites = ![a, c, b, d] := by funext i; fin_cases i <;> rfl
  have hl : sites ∘ pairLeftSites = ![x, a, b] := by funext i; fin_cases i <;> rfl
  have hr : sites ∘ pairRightSites = ![x, c, d] := by funext i; fin_cases i <;> rfl
  rw [hc, hl, hr] at hp
  exact hp

private theorem phaseTensor_add_le {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] (M N : Matrix R C K) :
    phaseTensor (M + N) ≤ (phaseTensor M).directSum (phaseTensor N) := by
  refine le_directSum_iff_exists_add.mpr
    ⟨(phaseTensor M).entry, (phaseTensor N).entry, ?_, le_rfl, le_rfl⟩
  intro z
  let z0 : R := z 0
  let z1 : C := z 1
  let z2 : R := z 2
  let z3 : C := z 3
  change (if z0 = z2 ∧ z1 = z3 then M z0 z1 + N z0 z1 else 0) =
    (if z0 = z2 ∧ z1 = z3 then M z0 z1 else 0) + (if z0 = z2 ∧ z1 = z3 then N z0 z1 else 0)
  by_cases h : z0 = z2 ∧ z1 = z3 <;> simp [h]

private theorem phaseTensor_le_unit_of_row_supported {K : Type*} [CommSemiring K] {R C : Type}
    [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]
    (M : Matrix R C K) (f : R → C) (hf : ∀ i j, j ≠ f i → M i j = 0) :
    phaseTensor M ≤ unit K (Fin 4) (Fintype.card R) := by
  let e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  refine le_unit_iff.mpr ⟨fun k => fin4Tuple (F := fun p => (phaseTensor M).Index p → K)
    (fun (a : R) => if a = e k then M (e k) (f (e k)) else 0)
    (fun (c : C) => if c = f (e k) then 1 else 0)
    (fun (b : R) => if b = e k then 1 else 0)
    (fun (d : C) => if d = f (e k) then 1 else 0), fun z => ?_⟩
  let z0 : R := z 0
  let z1 : C := z 1
  let z2 : R := z 2
  let z3 : C := z 3
  simp only [Fin.prod_univ_four]
  change (if z0 = z2 ∧ z1 = z3 then M z0 z1 else 0) =
    ∑ k : Fin (Fintype.card R), (if z0 = e k then M (e k) (f (e k)) else 0) *
      (if z1 = f (e k) then 1 else 0) * (if z2 = e k then 1 else 0) *
      (if z3 = f (e k) then 1 else 0)
  rw [Equiv.sum_comp e (fun r : R =>
    (if z0 = r then M r (f r) else 0) * (if z1 = f r then 1 else 0) *
      (if z2 = r then 1 else 0) * (if z3 = f r then 1 else 0))]
  rw [Finset.sum_eq_single z0]
  · by_cases h1 : z1 = f z0
    · rw [h1]
      by_cases h02 : z0 = z2 <;> by_cases h13 : f z0 = z3 <;>
        simp [h02, h13, eq_comm]
    · simp only [↓reduceIte, ite_eq_right h1, mul_zero, zero_mul]
      by_cases hcond : z0 = z2 ∧ z1 = z3
      · rw [ite_eq_left hcond, hf z0 z1 h1]
      · exact ite_eq_right hcond
  · intro r _ hr; simp [Ne.symm hr]
  · simp

private theorem phasePointValue_double {K : Type*} [CommSemiring K] {R : Type}
    [Fintype R] [DecidableEq R] {ψ : SpectralPoint K (Fin 4)} (hadd : ψ.IsAdditive)
    (H : Matrix R R K) :
    ψ (phaseTensor (Matrix.fromBlocks H 0 0 H)) = 2 * ψ (phaseTensor H) := by
  let e : ∀ i : Fin 4, (phaseTensor (Matrix.fromBlocks H 0 0 H)).Index i ≃
      ((phaseTensor H).directSum (phaseTensor H)).Index i :=
    fun | 0 => Equiv.refl _ | 1 => Equiv.refl _ | 2 => Equiv.refl _ | 3 => Equiv.refl _
  refine (spectralPoint_eq_add_of_directSum_equiv hadd e fun z => ?_).trans (two_mul _).symm
  let z0 : R ⊕ R := z 0
  let z1 : R ⊕ R := z 1
  let z2 : R ⊕ R := z 2
  let z3 : R ⊕ R := z 3
  have hEq : (fun i => e i (z i)) =
      fin4Tuple (F := ((phaseTensor H).directSum (phaseTensor H)).Index) z0 z1 z2 z3 := by
    funext i; fin_cases i <;> rfl
  rw [hEq]
  change (if z0 = z2 ∧ z1 = z3 then Matrix.fromBlocks H 0 0 H z0 z1 else 0) = _
  rcases z0 with a | a <;> rcases z1 with b | b <;> rcases z2 with c | c <;> rcases z3 with d | d
  · convert (directSum_entry_inl (phaseTensor H) (phaseTensor H)
      (fin4Tuple (F := phaseLeg R R) a b c d)).symm using 1
    · by_cases h : a = c ∧ b = d <;> simp [phaseTensor, fin4Tuple, Sum.inl.injEq, h]
    · congr 1; funext i; fin_cases i <;> rfl
  all_goals first
    | (convert (directSum_entry_inr (phaseTensor H) (phaseTensor H)
        (fin4Tuple (F := phaseLeg R R) a b c d)).symm using 1
       · by_cases h : a = c ∧ b = d <;> simp [phaseTensor, fin4Tuple, Sum.inr.injEq, h]
       · congr 1; funext i; fin_cases i <;> rfl)
    | (simp only [Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, false_and, ↓reduceIte,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, ite_self]
       first
         | exact (directSum_entry_mixed _ _ _ (a := (0 : Fin 4)) (b := 1) rfl rfl).symm
         | exact (directSum_entry_mixed _ _ _ (a := (0 : Fin 4)) (b := 2) rfl rfl).symm
         | exact (directSum_entry_mixed _ _ _ (a := (0 : Fin 4)) (b := 3) rfl rfl).symm
         | exact (directSum_entry_mixed _ _ _ (a := (1 : Fin 4)) (b := 0) rfl rfl).symm
         | exact (directSum_entry_mixed _ _ _ (a := (2 : Fin 4)) (b := 0) rfl rfl).symm
         | exact (directSum_entry_mixed _ _ _ (a := (3 : Fin 4)) (b := 0) rfl rfl).symm)

/-- Pairing the augmented lists `(1 | H)` and `(H | 1)` for a symmetric orthogonally-paired matrix
`H` recovers two copies of `phaseTensor H` up to a row-supported remainder of cost at most
`2 |R|`. -/
private theorem paired_augmented_phase_bound {K : Type*} [Field K] {R : Type}
    [Fintype R] [DecidableEq R] [Nonempty R]
    {ψ : SpectralPoint K (Fin 4)} (hadd : ψ.IsAdditive)
    (hunit : ∀ m, 1 ≤ m → ψ (unit K (Fin 4) m) = m)
    (H : Matrix R R K) (hs : Hᵀ = H) (f : R → R)
    (hf : ∀ i j, j ≠ f i → (Hᵀ * H) i j = 0) :
    2 * ψ (phaseTensor H) ≤
      ψ (phaseTensor ((Matrix.fromCols (1 : Matrix R R K) H)ᵀ *
        Matrix.fromCols H (1 : Matrix R R K))) + 2 * Fintype.card R := by
  let G := (Matrix.fromCols (1 : Matrix R R K) H)ᵀ * Matrix.fromCols H (1 : Matrix R R K)
  let E := Matrix.fromBlocks H 0 0 H - G
  let p : R ⊕ R → R ⊕ R := Sum.elim Sum.inr fun i => Sum.inl (f i)
  have hg : G = Matrix.fromBlocks H 1 (Hᵀ * H) H := by
    simp [G, Matrix.transpose_fromCols, hs]
  have he : ∀ i j, j ≠ p i → E i j = 0 := by
    intro i j hij
    cases i <;> cases j <;> simp only [p, Sum.elim_inl, Sum.elim_inr] at hij
    · simp only [E, hg, Matrix.sub_apply, Matrix.fromBlocks_apply₁₁, sub_self]
    · simp only [E, hg, Matrix.sub_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_sub,
        neg_eq_zero, Matrix.one_apply]
      exact ite_eq_right (Ne.symm fun h => hij (congrArg Sum.inr h))
    · simp only [E, hg, Matrix.sub_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, zero_sub,
        neg_eq_zero]
      exact hf _ _ fun h => hij (congrArg Sum.inl h)
    · simp only [E, hg, Matrix.sub_apply, Matrix.fromBlocks_apply₂₂, sub_self]
  have hE : ψ (phaseTensor E) ≤ Fintype.card (R ⊕ R) := by
    have hle := ψ.toUpperFunctional.monotone (phaseTensor_le_unit_of_row_supported E p he)
    rwa [hunit _ Fintype.card_pos] at hle
  have hsum : G + E = Matrix.fromBlocks H 0 0 H := add_sub_cancel _ _
  have hsub := (ψ.toUpperFunctional.monotone (phaseTensor_add_le G E)).trans_eq (hadd _ _)
  rw [hsum, phasePointValue_double hadd H] at hsub
  rw [Fintype.card_sum, Nat.cast_add, ← two_mul] at hE
  linarith

end PairingAndGram

/-! ### Thin-rectangle scales, low-rank remainder, and quantitative detection -/

section ScalesAndDetection

private noncomputable def batchHeight (m : ℝ) : ℝ := (16 / 5) / Real.sqrt m
private noncomputable def batchTriangle (L : ℝ) : ℝ := (L + Real.sqrt (L ^ 2 + 1)) / 2
private noncomputable def batchHubTriangle (L : ℝ) : ℝ := L / 2 + Real.sqrt (1 / 16 + L ^ 2 / 4)

private structure BatchScaleBounds (m L δ τ : ℝ) : Prop where
  height_pos : 0 < L
  height_le : L ≤ 1 / 100
  half_le : 1 / 2 ≤ δ
  triangle_le : δ ≤ 1
  ratio : δ / (L + 1) ≤ 51 / 100
  gap : 5 * (L + 1) ≤ (2 * δ - (L + 1)) * m
  hub_le : τ ≤ 1
  excess : (τ + 1 / 4 - δ) * m ≤ 11

private theorem batch_scale_bounds {m : ℝ} (hm : 1000 ≤ Real.sqrt m) :
    BatchScaleBounds m (batchHeight m) (batchTriangle (batchHeight m))
      (batchHubTriangle (batchHeight m)) := by
  have hs : 0 < Real.sqrt m := by linarith
  have hmpos : 0 < m := Real.sqrt_pos.mp hs
  let L := batchHeight m
  let d := Real.sqrt (L ^ 2 + 1)
  let h := Real.sqrt (1 / 16 + L ^ 2 / 4)
  have hL : 0 < L := by unfold L batchHeight; positivity
  have hL' : L ≤ 1 / 100 := (div_le_iff₀ hs).mpr (by linarith)
  have hLm : L ^ 2 * m = 256 / 25 := by
    unfold L batchHeight
    rw [div_pow, Real.sq_sqrt hmpos.le, div_mul_cancel₀ _ hmpos.ne']
    norm_num
  have hd2 : d ^ 2 = L ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hdpos : 0 ≤ d := Real.sqrt_nonneg _
  have hd : 1 ≤ d := by nlinarith
  have hd' : d ≤ 101 / 100 := by nlinarith
  have hg : 5 * (L + 1) ≤ (d - 1) * m := by
    have he : (d - 1) * m * (d + 1) = 256 / 25 := by
      calc (d - 1) * m * (d + 1) = (d ^ 2 - 1) * m := by ring
        _ = 256 / 25 := by rw [hd2]; linarith
    refine le_of_mul_le_mul_right ?_ (show 0 < d + 1 by linarith)
    rw [he]; nlinarith
  have hh : h ≤ 1 / 4 + L ^ 2 / 2 := by
    have hh2 : h ^ 2 = 1 / 16 + L ^ 2 / 4 := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (L ^ 2)]
  change BatchScaleBounds m L ((L + d) / 2) (L / 2 + h)
  refine ⟨hL, hL', by linarith, by linarith,
    (div_le_iff₀ (by positivity)).mpr (by linarith), by nlinarith, by nlinarith, ?_⟩
  have he : L / 2 + h + 1 / 4 - (L + d) / 2 ≤ L ^ 2 / 2 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right he hmpos.le]

private theorem batch_dictionary_exponent {m : ℝ} (hm : 1000 ≤ Real.sqrt m) :
    ((2 : ℝ) ^ (Real.sqrt m / 8)) ^
      (batchHeight m / batchTriangle (batchHeight m)) ≤ 179 / 100 := by
  have hs : 0 < Real.sqrt m := by linarith
  have hd := (batch_scale_bounds hm).half_le
  have hdpos : 0 < batchTriangle (batchHeight m) := by linarith
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_trans (b := (2 : ℝ) ^ (4 / 5 : ℝ)) ?_ ?_
  · refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    rw [← mul_div_assoc]
    refine (div_le_iff₀ hdpos).mpr ?_
    have he : Real.sqrt m / 8 * batchHeight m = 2 / 5 := by
      unfold batchHeight; field_simp; ring
    linarith
  · refine le_of_pow_le_pow_left₀ (by decide : (5 : ℕ) ≠ 0) (by norm_num : (0 : ℝ) ≤ 179 / 100) ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

private noncomputable def batchCenter : Plane := WithLp.toLp 2 ![0, 0]
private noncomputable def batchHub : Plane := WithLp.toLp 2 ![-1 / 4, 0]

private theorem batch_vertical {L : ℝ} (hL : 0 ≤ L) :
    dist (rectangleSites L 1 0) (rectangleSites L 1 2) = L ∧
      dist (rectangleSites L 1 1) (rectangleSites L 1 3) = L := by
  constructor <;>
    simp [rectangleSites, plane_dist_xy, show L / 2 - -L / 2 = L by ring, Real.sqrt_sq hL]

private theorem batch_center_dist (L : ℝ) (i : Fin 4) :
    dist batchCenter (rectangleSites L 1 i) = Real.sqrt (L ^ 2 + 1) / 2 := by
  have he : Real.sqrt ((L ^ 2 + 1) / 4) = Real.sqrt (L ^ 2 + 1) / 2 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← he]
  fin_cases i
  · exact (plane_dist_xy 0 0 (-1 / 2) (L / 2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_dist_xy 0 0 (1 / 2) (L / 2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_dist_xy 0 0 (-1 / 2) (-L / 2)).trans (congrArg Real.sqrt (by ring))
  · exact (plane_dist_xy 0 0 (1 / 2) (-L / 2)).trans (congrArg Real.sqrt (by ring))

private theorem batch_hub_dist : dist batchCenter batchHub = 1 / 4 := by
  rw [batchCenter, batchHub, plane_dist_xy,
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
  norm_num

private theorem batch_hub_semiperimeter {L : ℝ} (hL : 0 ≤ L) :
    (dist batchHub (rectangleSites L 1 0) + dist batchHub (rectangleSites L 1 2) +
      dist (rectangleSites L 1 0) (rectangleSites L 1 2)) / 2 = batchHubTriangle L := by
  rw [(batch_vertical hL).left]
  have he (y : ℝ) (hy : y ^ 2 = L ^ 2 / 4) :
      dist batchHub (WithLp.toLp 2 ![-1 / 2, y]) = Real.sqrt (1 / 16 + L ^ 2 / 4) := by
    rw [batchHub, plane_dist_xy]
    exact congrArg Real.sqrt (by nlinarith)
  change (dist batchHub (WithLp.toLp 2 ![-1 / 2, L / 2]) +
    dist batchHub (WithLp.toLp 2 ![-1 / 2, -L / 2]) + L) / 2 = _
  rw [he _ (by ring), he _ (by ring), batchHubTriangle]
  ring

private theorem exists_matrix_inner_inverse {K : Type*} [Field K] {R D : Type}
    [Fintype R] [Fintype D] (Q : Matrix D R K) :
    ∃ E : Matrix R D K, Q * E * Q = Q := by
  classical
  let f := Q.mulVecLin
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨p, hp⟩ := Submodule.exists_isCompl (LinearMap.range f)
  let e := g.comp ((LinearMap.range f).projectionOnto p hp)
  refine ⟨LinearMap.toMatrix' e, Matrix.mulVecLin_injective ?_⟩
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_mul, LinearMap.mulVecLin_toMatrix']
  refine LinearMap.ext fun x => ?_
  change f (g ((LinearMap.range f).projectionOnto p hp (f x))) = f x
  rw [Submodule.projectionOnto_apply_of_mem_left hp (LinearMap.mem_range_self f x)]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))

private theorem exists_low_rank_list_remainder {K : Type*} [Field K] {R C D : Type}
    [Fintype R] [Fintype C] [Fintype D] [DecidableEq R] [DecidableEq C] [DecidableEq D]
    {φ : SpectralPoint K (Fin 3)} (hadd : φ.IsAdditive) (Q : Matrix D R K) (U : Matrix R C K) :
    ∃ W : Matrix R C K, Q * W = 0 ∧ Q.rank + W.rank ≤ Fintype.card R ∧
      listValue φ U ≤ listValue φ (Q * U) + listValue φ W := by
  obtain ⟨E, hE⟩ := exists_matrix_inner_inverse Q
  let W := U - E * (Q * U)
  have hW : Q * W = 0 := by
    simp only [W, Matrix.mul_sub, ← Matrix.mul_assoc, hE, sub_self]
  refine ⟨W, hW, Matrix.rank_add_rank_le_card_of_mul_eq_zero hW, ?_⟩
  calc listValue φ U
      = listValue φ (E * (Q * U) + W) := by rw [show E * (Q * U) + W = U by dsimp [W]; abel]
    _ ≤ listValue φ (E * (Q * U)) + listValue φ W := listValue_add_le hadd _ _
    _ ≤ listValue φ (Q * U) + listValue φ W := add_le_add (listValue_mul_le φ E (Q * U)) le_rfl

private theorem gram_ratio_bound :
    (181 / 50 : ℝ) ^ (51 / 100 : ℝ) ≤ 193 / 100 := by
  refine le_of_pow_le_pow_left₀ (by decide : (100 : ℕ) ≠ 0) (by norm_num : (0 : ℝ) ≤ 193 / 100) ?_
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 181 / 50)]
  norm_num

private theorem large_list_of_paired_logs {n δ Δ u v g : ℝ}
    (hn : 0 < n) (hd : 0 < δ) (hD : 0 < Δ) (hratio : δ / Δ ≤ 51 / 100)
    (hgap : 5 * Δ ≤ (2 * δ - Δ) * Real.logb 2 n)
    (hu : 0 < u) (hv : 0 < v) (hvmax : v ≤ 2 * n)
    (hpair : Δ * Real.logb 2 g ≤ δ * Real.logb 2 u + δ * Real.logb 2 v)
    (hgram : 2 * (2 : ℝ) ^ (2 * δ * Real.logb 2 n / Δ) ≤ g + 2 * n) :
    181 / 100 * n ≤ u := by
  let F := (2 : ℝ) ^ (2 * δ * Real.logb 2 n / Δ)
  have hf : 32 * n ≤ F := by
    have he : 5 + Real.logb 2 n ≤ 2 * δ * Real.logb 2 n / Δ :=
      (le_div_iff₀ hD).mpr (by nlinarith)
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hn] at h
    norm_num at h
    exact h
  by_contra! hsmall
  have hgpos : 0 < g := by unfold F at hf; linarith
  have huv : u * v ≤ (181 / 50) * n * n := by
    nlinarith [mul_le_mul_of_nonneg_left hvmax hu.le, mul_lt_mul_of_pos_right hsmall hn]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hu hv) huv
  rw [Real.logb_mul hu.ne' hv.ne', Real.logb_mul (by positivity) hn.ne',
    Real.logb_mul (by norm_num) hn.ne'] at hlog
  have hexp : Real.logb 2 g ≤ δ / Δ * Real.logb 2 (181 / 50) + 2 * δ * Real.logb 2 n / Δ := by
    rw [div_mul_eq_mul_div, ← add_div]
    exact (le_div_iff₀ hD).mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog hd.le])
  have hpow := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hgpos).mp hexp
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hpow
  have hrat : (2 : ℝ) ^ (δ / Δ * Real.logb 2 (181 / 50)) ≤ 193 / 100 := by
    rw [← Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 181 / 50),
      Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 181 / 50) hratio).trans
      gram_ratio_bound
  have hupper : g ≤ 193 / 100 * F := hpow.trans (mul_le_mul_of_nonneg_right hrat (by positivity))
  unfold F at *
  linarith

/-- **Full-list detection:** a symmetric orthogonally-paired matrix `H` saturating the thin
rectangle `(L, 1)` forces its augmented list `(1 | H)` to have list value at least
`(181 / 100) * |R|` at the half-rectangle triangle through the origin. -/
private theorem full_list_detection {K : Type*} [Field K] [Infinite K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    {L : ℝ} (hL : 0 < L)
    (hratio : ((L + Real.sqrt (L ^ 2 + 1)) / 2) / (L + 1) ≤ 51 / 100)
    (hgap : 5 * (L + 1) ≤
      (2 * ((L + Real.sqrt (L ^ 2 + 1)) / 2) - (L + 1)) * Real.logb 2 (Fintype.card R))
    (H : Matrix R R K) (hs : Hᵀ = H) (f : R → R)
    (hf : ∀ i j, j ≠ f i → (Hᵀ * H) i j = 0)
    (hsat : S.toPricedSpace.price (rectangleSites L 1) (phaseTensor H) =
      2 * ((L + Real.sqrt (L ^ 2 + 1)) / 2) * Real.log (Fintype.card R)) :
    (181 / 100 : ℝ) * Fintype.card R ≤
      listValue (S.point ![0, rectangleSites L 1 0, rectangleSites L 1 2])
        (Matrix.fromCols (1 : Matrix R R K) H) := by
  have h0 : (0 : Plane) = batchCenter := by ext i; fin_cases i <;> rfl
  rw [h0]
  let zL : Fin 3 → Plane := ![batchCenter, rectangleSites L 1 0, rectangleSites L 1 2]
  let zR : Fin 3 → Plane := ![batchCenter, rectangleSites L 1 1, rectangleSites L 1 3]
  let zRect : Fin 4 → Plane := rectangleSites L 1
  have hzRect : ![rectangleSites L 1 0, rectangleSites L 1 1, rectangleSites L 1 2,
      rectangleSites L 1 3] = zRect := by funext i; fin_cases i <;> rfl
  let δ := batchTriangle L
  let Δ := L + 1
  change δ / Δ ≤ 51 / 100 at hratio
  change 5 * Δ ≤ (2 * δ - Δ) * Real.logb 2 (Fintype.card R) at hgap
  change S.toPricedSpace.price zRect (phaseTensor H) = 2 * δ * Real.log (Fintype.card R) at hsat
  have hΔ : 0 < Δ := by linarith
  have hδ : 0 < δ := by unfold δ batchTriangle; positivity
  have hdelL : S.delta (univ.image zL) = δ := by
    rw [delta_image_fin3 S hhom hconv, batch_center_dist, batch_center_dist,
      (batch_vertical hL.le).left]; unfold δ batchTriangle; ring
  have hdelR : S.delta (univ.image zR) = δ := by
    rw [delta_image_fin3 S hhom hconv, batch_center_dist, batch_center_dist,
      (batch_vertical hL.le).right]; unfold δ batchTriangle; ring
  have hdelRect : S.delta (univ.image zRect) = Δ :=
    delta_rectangleSites S hhom hconv hL.le zero_le_one
  let U := Matrix.fromCols (1 : Matrix R R K) H
  let V := Matrix.fromCols H (1 : Matrix R R K)
  let r₀ := Classical.arbitrary R
  have hUV : Uᵀ * V ≠ 0 := fun h0 => by
    simpa [U, V, Matrix.transpose_fromCols] using congrFun (congrFun h0 (.inl r₀)) (.inr r₀)
  have hpair := paired_list_price_le S U V hUV
    (rectangleSites L 1 0) (rectangleSites L 1 2)
    (rectangleSites L 1 1) (rectangleSites L 1 3) batchCenter
  rw [hzRect] at hpair
  have hpair' : Δ * Real.logb 2 (S.point zRect (phaseTensor (Uᵀ * V))) ≤
      δ * Real.logb 2 (listValue (S.point zL) U) + δ * Real.logb 2 (listValue (S.point zR) V) := by
    have hdiv := div_le_div_of_nonneg_right hpair (Real.log_pos one_lt_two).le
    rwa [add_div, price_div_log_two, price_div_log_two, price_div_log_two,
      hdelRect, hdelL, hdelR] at hdiv
  have hsatVal : S.point zRect (phaseTensor H) =
      (2 : ℝ) ^ (2 * δ * Real.logb 2 (Fintype.card R) / Δ) := by
    have hdiv := congrArg (· / Real.log 2) hsat
    rw [price_div_log_two, hdelRect, mul_div_assoc, ← Real.logb] at hdiv
    have hHne : ∃ y, (phaseTensor H).entry y ≠ 0 := by
      by_contra! h0
      rw [(S.point zRect).toUpperFunctional.eq_zero h0, Real.logb_zero, mul_zero] at hdiv
      have hcard : (1 : ℝ) < Fintype.card R := by
        by_contra! hle
        have h1 : Fintype.card R = 1 := le_antisymm (by exact_mod_cast hle) Fintype.card_pos
        rw [h1, Nat.cast_one, Real.logb_one, mul_zero] at hgap
        linarith
      nlinarith [Real.logb_pos (by norm_num : (1 : ℝ) < 2) hcard]
    have hHpos : 0 < S.point zRect (phaseTensor H) :=
      hHne.elim fun _ => spectralPoint_pos_of_entry_ne_zero (S.point zRect)
    rw [← show Real.logb 2 (S.point zRect (phaseTensor H)) =
        2 * δ * Real.logb 2 (Fintype.card R) / Δ from by rw [eq_div_iff hΔ.ne', mul_comm, hdiv],
      Real.rpow_logb (by norm_num) (by norm_num) hHpos]
  have hgram := paired_augmented_phase_bound (S.point_isAdditive zRect (hdelRect.symm ▸ hΔ))
    (S.point_unit zRect (hdelRect.symm ▸ hΔ)) H hs f hf
  rw [hsatVal] at hgram
  have hvmax : listValue (S.point zR) V ≤ 2 * (Fintype.card R : ℝ) := by
    simpa [Fintype.card_sum, two_mul] using listValue_le_columns
      (S.point_unit zR (hdelR.symm ▸ hδ)) V
  exact large_list_of_paired_logs (by positivity) hδ hΔ hratio hgap
    ((exists_listTensor_entry_ne_zero_iff.mpr (show U ≠ 0 from fun h => hUV (by simp [h]))).elim
      fun _ => spectralPoint_pos_of_entry_ne_zero _)
    ((exists_listTensor_entry_ne_zero_iff.mpr (show V ≠ 0 from fun h => hUV (by simp [h]))).elim
      fun _ => spectralPoint_pos_of_entry_ne_zero _)
    hvmax hpair' hgram

/-- **Projected-list detection:** multiplying `(1 | H)` on the left by any matrix `Q` of rank
deficit at most `2^(-100) * |R|` preserves a list value of at least `(9 / 5) * |R|`. -/
private theorem projected_list_detection {K : Type*} [Field K] [Infinite K]
    (S : SpectralSpace K Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
    {L : ℝ} (hL : 0 < L)
    (hδle : (L + Real.sqrt (L ^ 2 + 1)) / 2 ≤ 1)
    (hτle : L / 2 + Real.sqrt (1 / 16 + L ^ 2 / 4) ≤ 1)
    (hexcess : (L / 2 + Real.sqrt (1 / 16 + L ^ 2 / 4) + 1 / 4 -
      (L + Real.sqrt (L ^ 2 + 1)) / 2) * Real.logb 2 (Fintype.card R) ≤ 11)
    (H Q : Matrix R R K)
    (hfull : (181 / 100 : ℝ) * Fintype.card R ≤
      listValue (S.point ![0, rectangleSites L 1 0, rectangleSites L 1 2])
        (Matrix.fromCols (1 : Matrix R R K) H))
    (hQ : ((Fintype.card R - Q.rank : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(100 : ℤ)) * Fintype.card R) :
    (9 / 5 : ℝ) * Fintype.card R ≤
      listValue (S.point ![0, rectangleSites L 1 0, rectangleSites L 1 2])
        (Q * Matrix.fromCols (1 : Matrix R R K) H) := by
  have h0 : (0 : Plane) = batchCenter := by ext i; fin_cases i <;> rfl
  rw [h0] at hfull ⊢
  let a := rectangleSites L 1 0
  let b := rectangleSites L 1 2
  let zL : Fin 3 → Plane := ![batchCenter, a, b]
  let δ := batchTriangle L
  let τ := batchHubTriangle L
  change δ ≤ 1 at hδle
  change τ ≤ 1 at hτle
  change (τ + 1 / 4 - δ) * Real.logb 2 (Fintype.card R) ≤ 11 at hexcess
  have hδ : 0 < δ := by unfold δ batchTriangle; positivity
  have hdelL : S.delta (univ.image zL) = δ := by
    rw [delta_image_fin3 S hhom hconv, batch_center_dist, batch_center_dist,
      (batch_vertical hL.le).left]
    unfold δ batchTriangle; ring
  let U := Matrix.fromCols (1 : Matrix R R K) H
  obtain ⟨W, _, hr, hv⟩ := exists_low_rank_list_remainder
    (S.point_isAdditive zL (hdelL.symm ▸ hδ)) Q U
  have hn : (0 : ℝ) < Fintype.card R := by positivity
  have hw : listValue (S.point zL) W ≤ (Fintype.card R : ℝ) / 128 := by
    by_cases hW0 : W = 0
    · rw [hW0, listValue_zero]; positivity
    have hrpos : 0 < W.rank := Nat.pos_of_ne_zero (mt Matrix.rank_eq_zero_iff.mp hW0)
    have hrle : (W.rank : ℝ) ≤ (Fintype.card R : ℝ) / 2 ^ 100 := by
      refine (show (W.rank : ℝ) ≤ ((Fintype.card R - Q.rank : ℕ) : ℝ) by
        exact_mod_cast (by omega : W.rank ≤ Fintype.card R - Q.rank)).trans ?_
      simpa [zpow_neg, div_eq_inv_mul] using hQ
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (show (0 : ℝ) < W.rank by positivity) hrle
    rw [Real.logb_div hn.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hpr := listPrice_rank_le S hhom hconv W hW0 batchCenter a b batchHub
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
    have hdiv := div_le_div_of_nonneg_right hpr hlog2.le
    rw [price_div_log_two, hdelL, add_div, mul_div_assoc, mul_div_assoc, ← Real.logb, ← Real.logb,
      batch_hub_semiperimeter hL.le, batch_hub_dist, Fintype.card_sum, Nat.cast_add, ← two_mul,
      Real.logb_mul (by norm_num) hn.ne', Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at hdiv
    have h128 : Real.logb 2 ((Fintype.card R : ℝ) / 128) = Real.logb 2 (Fintype.card R) - 7 := by
      rw [Real.logb_div hn.ne' (by norm_num), show (128 : ℝ) = 2 ^ 7 by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      norm_num
    have hbound : δ * Real.logb 2 (listValue (S.point zL) W) ≤
        δ * Real.logb 2 ((Fintype.card R : ℝ) / 128) := by
      rw [h128]
      change δ * Real.logb 2 (listValue (S.point zL) W) ≤ τ * (1 + Real.logb 2 (Fintype.card R)) +
        1 / 4 * Real.logb 2 W.rank at hdiv
      norm_num at hlog
      nlinarith
    obtain ⟨yW, hyW⟩ := exists_listTensor_entry_ne_zero_iff.mpr hW0
    have hWpos : 0 < listValue (S.point zL) W :=
      spectralPoint_pos_of_entry_ne_zero (S.point zL) hyW
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hWpos (by positivity)).mp
      (le_of_mul_le_mul_left hbound hδ)
  linarith

/-- **Markov averaging contradiction:** if average rank loss is at most `(ε / 200) * n` and every
block with loss `≤ ε * n` has list value `≥ (9 / 5) * n`, then the sum of list values exceeds
`(179 / 100) * |ι| * n`. -/
private theorem projected_list_obstruction {ι : Type*} [Fintype ι] [Nonempty ι] {n ε : ℝ}
    (hn : 0 < n) (he : 0 < ε) (loss val : ι → ℝ)
    (hloss : ∀ i, 0 ≤ loss i) (hval : ∀ i, 0 ≤ val i)
    (budget : ∑ i, loss i ≤ ε * ((Fintype.card ι : ℝ) * n) / 200)
    (detect : ∀ i, loss i ≤ ε * n → (9 / 5 : ℝ) * n ≤ val i)
    (dictionary : ∑ i, val i ≤ (179 / 100 : ℝ) * (Fintype.card ι * n)) : False := by
  classical
  let bad := Finset.univ.filter fun i => ε * n < loss i
  let good := Finset.univ \ bad
  have hbad : (bad.card : ℝ) * (ε * n) ≤ ∑ i, loss i := by
    calc (bad.card : ℝ) * (ε * n)
        = ∑ _i ∈ bad, ε * n := by simp
      _ ≤ ∑ i ∈ bad, loss i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).right.le
      _ ≤ ∑ i, loss i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => hloss i
  have hfrac : (bad.card : ℝ) ≤ Fintype.card ι / 200 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos he hn)
    calc (bad.card : ℝ) * (ε * n) ≤ ε * ((Fintype.card ι : ℝ) * n) / 200 := hbad.trans budget
      _ = (Fintype.card ι : ℝ) / 200 * (ε * n) := by ring
  have hcards : (good.card : ℝ) + bad.card = Fintype.card ι := by
    exact_mod_cast (by simpa [good] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad) :
      good.card + bad.card = Fintype.card ι)
  have hmany : (199 / 200 : ℝ) * Fintype.card ι ≤ good.card := by linarith
  have hlow : (1791 / 1000 : ℝ) * (Fintype.card ι * n) ≤ ∑ i, val i := by
    calc (1791 / 1000 : ℝ) * (Fintype.card ι * n)
        = ((199 / 200 : ℝ) * Fintype.card ι) * (9 / 5 * n) := by ring
      _ ≤ (good.card : ℝ) * (9 / 5 * n) := by gcongr
      _ = ∑ _i ∈ good, (9 / 5 * n) := by simp
      _ ≤ ∑ i ∈ good, val i := Finset.sum_le_sum fun i hi =>
          detect i (by simpa [bad] using (Finset.mem_sdiff.mp hi).right)
      _ ≤ ∑ i, val i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun i _ _ => hval i
  have hp : 0 < (Fintype.card ι : ℝ) * n := mul_pos (by exact_mod_cast Fintype.card_pos) hn
  linarith

end ScalesAndDetection

/-! ### Block echelon factorization and Fourier block coordinate alignment -/

section EchelonAndCoordinates

private def blockKernel {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] (f : ℕ → W →ₗ[K] V) : ℕ → Submodule K W
  | 0 => ⊤
  | t + 1 => blockKernel f t ⊓ LinearMap.ker (f t)

private def blockPivots {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] (f : ℕ → W →ₗ[K] V) (t : ℕ) : Submodule K V :=
  (blockKernel f t).map (f t)

private theorem mem_blockKernel_iff {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] (f : ℕ → W →ₗ[K] V) (t : ℕ) (x : W) :
    x ∈ blockKernel f t ↔ ∀ j < t, f j x = 0 := by
  induction t with
  | zero => simp [blockKernel]
  | succ t ih =>
    simp only [blockKernel, Submodule.mem_inf, LinearMap.mem_ker, ih]
    exact ⟨fun ⟨h, hlast⟩ j hj => (lt_or_eq_of_le (Nat.le_of_lt_succ hj)).elim
      (h j) (fun e => e ▸ hlast), fun h => ⟨fun j hj => h j (by omega), h t (by omega)⟩⟩

private theorem sum_blockPivots_finrank_of_separating {K W V : Type*} [Field K]
    [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V] [FiniteDimensional K W]
    (f : ℕ → W →ₗ[K] V) (t : ℕ) (hsep : ∀ x : W, (∀ j < t, f j x = 0) → x = 0) :
    ∑ j ∈ Finset.range t, finrank K (blockPivots f j) = finrank K W := by
  have hstep (s : ℕ) :
      finrank K (blockPivots f s) + finrank K (blockKernel f (s + 1)) =
        finrank K (blockKernel f s) := by
    let L := blockKernel f s
    let g := (f s).domRestrict L
    have he : (LinearMap.ker g).map L.subtype = blockKernel f (s + 1) := by
      ext x
      exact ⟨fun ⟨y, hy, hx⟩ => hx ▸ ⟨y.property, hy⟩, fun ⟨hx, hz⟩ => ⟨⟨x, hx⟩, hz, rfl⟩⟩
    have hk := (L.equivSubtypeMap (LinearMap.ker g)).finrank_eq
    rw [he] at hk
    have hr : LinearMap.range g = blockPivots f s := LinearMap.range_domRestrict ..
    rw [← hr, ← hk]
    exact g.finrank_range_add_finrank_ker
  have hsum : ∀ s, (∑ j ∈ Finset.range s, finrank K (blockPivots f j)) +
      finrank K (blockKernel f s) = finrank K W := by
    intro s
    induction s with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, blockKernel]
      exact (Submodule.topEquiv (R := K) (M := W)).finrank_eq
    | succ s ih => rw [Finset.sum_range_succ, Nat.add_assoc, hstep s, ih]
  have hz : blockKernel f t = ⊥ := le_bot_iff.mp fun x hx =>
    (Submodule.mem_bot K).mpr (hsep x ((mem_blockKernel_iff f t x).mp hx))
  have ht := hsum t
  rw [hz, finrank_bot, Nat.add_zero] at ht
  exact ht

private theorem exists_pivot_lift {K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] (f : ℕ → W →ₗ[K] V) (t : ℕ) :
    ∃ g : V →ₗ[K] W, (∀ x j, j < t → f j (g x) = 0) ∧
      LinearMap.range ((f t).comp g) = blockPivots f t := by
  let L := blockKernel f t
  let h := (f t).domRestrict L
  obtain ⟨s, hs⟩ := h.rangeRestrict.exists_rightInverse_of_surjective h.range_rangeRestrict
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl (LinearMap.range h)
  let p := (LinearMap.range h).projectionOnto N hN
  let g := L.subtype.comp (s.comp p)
  refine ⟨g, fun x => (mem_blockKernel_iff f t _).mp (s (p x)).property, ?_⟩
  have he : LinearMap.range h = blockPivots f t := LinearMap.range_domRestrict ..
  rw [← he]
  refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨s (p x), rfl⟩) fun y hy => ⟨y, ?_⟩
  change h (s ((LinearMap.range h).projectionOnto N hN y)) = y
  rw [Submodule.projectionOnto_apply_of_mem_left hN hy]
  exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨y, hy⟩)

/-- **Block-echelon left factorization:** every block matrix `Q` on `R × Fin M` admits a left factor
`L` such that `L * Q` is block-upper-triangular across `Fin M` and the ranks of its diagonal blocks
sum to `Q.rank`. -/
private theorem exists_echelon_left_factor {K : Type*} [Field K] {R : Type} [Fintype R]
    {M : ℕ} (Q : Matrix (R × Fin M) (R × Fin M) K) :
    ∃ L : Matrix (R × Fin M) (R × Fin M) K,
      (∀ (a b : R) (i j : Fin M), j < i → (L * Q) (a, i) (b, j) = 0) ∧
      (∑ i : Fin M, ((L * Q).submatrix (fun a => (a, i)) (fun b => (b, i))).rank) = Q.rank := by
  classical
  let W := LinearMap.range Qᵀ.mulVecLin
  let f (t : ℕ) : W →ₗ[K] (R → K) :=
    if ht : t < M then
      { toFun := fun w a => w.val (a, ⟨t, ht⟩)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    else 0
  have hf (i : Fin M) (w : W) (a : R) : f i.val w a = w.val (a, i) := by
    simp [f, i.isLt]
  choose g hgzero hgrange using fun i : Fin M => exists_pivot_lift f i.val
  let row (a : R) (i : Fin M) := g i (Pi.single a 1)
  choose coeff hcoeff using fun (a : R) (i : Fin M) => (row a i).property
  let L : Matrix (R × Fin M) (R × Fin M) K := fun ai => coeff ai.fst ai.snd
  have hentry (a : R) (i : Fin M) (b : R) (j : Fin M) :
      (L * Q) (a, i) (b, j) = f j.val (row a i) b := by
    rw [hf, ← hcoeff a i, Matrix.mulVecLin_apply, Matrix.mulVec_transpose]
    rfl
  refine ⟨L, fun a b i j hji => ?_, ?_⟩
  · rw [hentry]
    exact congrFun (hgzero i (Pi.single a 1) j.val hji) b
  · have hr (i : Fin M) :
        ((L * Q).submatrix (fun a => (a, i)) (fun b => (b, i))).rank =
          finrank K (blockPivots f i.val) := by
      let H := (L * Q).submatrix (fun a => (a, i)) (fun b => (b, i))
      have he : Hᵀ.mulVecLin = (f i.val).comp (g i) := by
        apply (Pi.basisFun K R).ext
        intro a; funext b
        rw [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
        exact hentry a i b i
      change H.rank = _
      rw [← Matrix.rank_transpose, ← Hᵀ.finrank_range_mulVecLin, he, hgrange]
    have sep (w : W) (hw : ∀ j < M, f j w = 0) : w = 0 := by
      apply Subtype.ext; funext ⟨a, i⟩
      exact (hf i w a).symm.trans (congrFun (hw i.val i.isLt) a)
    simp_rw [hr]
    rw [Fin.sum_univ_eq_sum_range (fun t => finrank K (blockPivots f t)),
      sum_blockPivots_finrank_of_separating f M sep, ← Matrix.rank_transpose Q,
      ← Qᵀ.finrank_range_mulVecLin]

/-- Every finite matrix `B` admits a left-kernel projection `Q` with `Q * B = 0` and
`Q.rank + B.rank = Fintype.card R`. -/
private theorem exists_left_kernel_projection {K : Type*} [Field K] {R C : Type}
    [Fintype R] [Finite C] (B : Matrix R C K) :
    ∃ Q : Matrix R R K, Q * B = 0 ∧ Q.rank + B.rank = Fintype.card R := by
  classical
  let : Fintype C := Fintype.ofFinite C
  let kerSub := LinearMap.ker Bᵀ.mulVecLin
  obtain ⟨N, hN⟩ := Submodule.exists_isCompl kerSub
  let p := kerSub.projectionOnto N hN
  let Q : Matrix R R K := (LinearMap.toMatrix' (kerSub.subtype.comp p))ᵀ
  have hQT : Qᵀ.mulVecLin = kerSub.subtype.comp p := by
    rw [Matrix.transpose_transpose]
    exact LinearMap.mulVecLin_toMatrix' _
  have hQB : Q * B = 0 := by
    ext r c
    have hmem : (Qᵀ.mulVecLin (Pi.single r 1)) ∈ kerSub := by
      rw [hQT]; exact (p (Pi.single r 1)).property
    have hzero := congrFun (LinearMap.mem_ker.mp hmem) c
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.mul_apply,
      Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, Matrix.row_apply] using hzero
  have hrankQ : Q.rank = finrank K kerSub := by
    rw [← Matrix.rank_transpose, ← Qᵀ.finrank_range_mulVecLin, hQT]
    have hrng : LinearMap.range (kerSub.subtype.comp p) = kerSub := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩; exact (p x).property
      · intro x hx
        refine ⟨x, ?_⟩
        change (kerSub.projectionOnto N hN x : R → K) = x
        rw [Submodule.projectionOnto_apply_of_mem_left hN hx]
    rw [hrng]
  have hrn := Bᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hrn
  refine ⟨Q, hQB, ?_⟩
  rw [hrankQ, ← Matrix.rank_transpose B, ← Bᵀ.finrank_range_mulVecLin, add_comm]
  exact hrn

private theorem admissible_map {G K F : Type*} [AddCommGroup G] [Fintype G]
    [Field K] [Field F] (h : Admissible G K) (f : K →+* F) : Admissible G F := by
  refine ⟨?_, ?_⟩
  · have hcast : (Fintype.card G : F) = f (Fintype.card G : K) := by simp
    rw [hcast]
    exact fun h0 => h.left (f.injective (h0.trans (map_zero f).symm))
  · obtain ⟨ζ, hζ⟩ := h.right
    exact ⟨f ζ, hζ.map_of_injective f.injective⟩

private theorem characterExtension_bijective {G K F : Type*} [AddCommGroup G] [Fintype G]
    [Field K] [Field F] (h : Admissible G K) (f : K →+* F) :
    Function.Bijective (fun χ : Character G K => (Units.map f.toMonoidHom).comp χ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro χ₁ χ₂ hEq
    ext g
    exact f.injective (congrArg (fun u : Fˣ => (u : F)) (DFunLike.congr_fun hEq g))
  · rw [card_character G K h, card_character G F (admissible_map h f)]

private noncomputable def characterExtensionEquiv {G K F : Type*} [AddCommGroup G] [Fintype G]
    [Field K] [Field F] (h : Admissible G K) (f : K →+* F) :
    Character G K ≃ Character G F :=
  Equiv.ofBijective _ (characterExtension_bijective h f)

private structure BlockGroupCopy (n : ℕ) where
  val : Fin n
  deriving DecidableEq

private instance (n : ℕ) : Fintype (BlockGroupCopy n) :=
  Fintype.ofEquiv (Fin n) ⟨BlockGroupCopy.mk, BlockGroupCopy.val, fun _ => rfl, fun _ => rfl⟩

/-- **Symmetric character-table coordinate alignment:** after scalar extension along `f : K →+* F`,
every `FourierBlock K n` has a finite abelian group copy `G'` on `Fin n` and a symmetric character
table `H` such that `(B.matrix.map f)ᵀ` is a nonzero scalar multiple of `H` up to row/column
reindexing, with orthogonally paired columns in `Hᵀ * H`. -/
private theorem block_symmetric_coordinates {K F : Type*} [Field K] [Field F] {n : ℕ}
    (B : FourierBlock K n) (f : K →+* F) :
    ∃ (G' : Type) (_ : AddCommGroup G') (_ : Fintype G') (_ : DecidableEq G'),
      Admissible G' F ∧
      ∃ (e : G' ≃ Character G' F) (r c : G' ≃ Fin n) (s : F),
        s ≠ 0 ∧
        let H := (fourierMatrix G' F).submatrix e id
        Hᵀ = H ∧ (B.matrix.map f)ᵀ.submatrix r c = s • H ∧
        ∃ σ : G' → G', ∀ i j, j ≠ σ i → (Hᵀ * H) i j = 0 := by
  classical
  let eFin : BlockGroupCopy n ≃ B.G :=
    ⟨fun x => B.points x.val, fun g => ⟨B.points.symm g⟩,
      fun ⟨x⟩ => by simp, fun g => by simp⟩
  let : AddCommGroup (BlockGroupCopy n) := eFin.addCommGroup
  let g : BlockGroupCopy n ≃+ B.G :=
    { toEquiv := eFin
      map_add' := fun x y => by
        change eFin (eFin.symm (eFin x + eFin y)) = eFin x + eFin y
        exact eFin.apply_symm_apply _ }
  have hcardG : Fintype.card (BlockGroupCopy n) = Fintype.card B.G := Fintype.card_congr g.toEquiv
  have hadmF : Admissible (BlockGroupCopy n) F := by
    have hK := admissible_map B.admissible f
    refine ⟨by rw [hcardG]; exact hK.left, ?_⟩
    obtain ⟨ζ, hζ⟩ := hK.right
    have hexp : AddMonoid.exponent (BlockGroupCopy n) = AddMonoid.exponent B.G := by
      refine Nat.dvd_antisymm ?_ ?_
      · refine AddMonoid.exponent_dvd.mpr fun x => ?_
        have h0 := AddMonoid.exponent_nsmul_eq_zero (g := g x)
        rw [← map_nsmul] at h0
        exact addOrderOf_dvd_of_nsmul_eq_zero (g.injective (h0.trans (map_zero g).symm))
      · refine AddMonoid.exponent_dvd.mpr fun y => ?_
        have h0 := AddMonoid.exponent_nsmul_eq_zero (g := g.symm y)
        rw [← map_nsmul] at h0
        exact addOrderOf_dvd_of_nsmul_eq_zero (g.symm.injective (h0.trans (map_zero g.symm).symm))
    exact ⟨ζ, hexp ▸ hζ⟩
  obtain ⟨e, hsymm⟩ := exists_symmetric_characterEquiv hadmF
  let ext : Character B.G K ≃ Character (BlockGroupCopy n) F :=
    (characterExtensionEquiv B.admissible f).trans (characterEquivOfAddEquiv g)
  have hext (χ : Character B.G K) (x : BlockGroupCopy n) :
      fourierMatrix (BlockGroupCopy n) F (ext χ) x = f (fourierMatrix B.G K χ (g x)) := by
    simp [ext, fourierMatrix, characterExtensionEquiv, characterEquivOfAddEquiv]
  let H : Matrix (BlockGroupCopy n) (BlockGroupCopy n) F :=
    (fourierMatrix (BlockGroupCopy n) F).submatrix e id
  have hHsymm : Hᵀ = H := by
    ext i j; exact hsymm j i
  have horth : ∃ σ : BlockGroupCopy n → BlockGroupCopy n,
      ∀ i j, j ≠ σ i → (Hᵀ * H) i j = 0 := by
    refine ⟨fun i => e.symm (e i)⁻¹, fun i j hij => ?_⟩
    rw [Matrix.mul_apply]
    have hne : e i ≠ (e j)⁻¹ := fun h => hij (by
      have hinv : (e j)⁻¹⁻¹ = e j := by ext x; simp
      change j = e.symm (e i)⁻¹
      rw [h, hinv, e.symm_apply_apply])
    have hsum := character_orthogonality (e i) (e j)⁻¹
    rw [ite_eq_right hne] at hsum
    refine Eq.trans ?_ hsum
    refine Finset.sum_congr rfl fun k _ => ?_
    change fourierMatrix (BlockGroupCopy n) F (e k) i *
        fourierMatrix (BlockGroupCopy n) F (e k) j =
      ((e i) (Multiplicative.ofAdd k) : F) * (((e j)⁻¹) (Multiplicative.ofAdd (-k)) : F)
    rw [hsymm k i, hsymm k j]
    simp [fourierMatrix]
  refine ⟨BlockGroupCopy n, inferInstance, inferInstance, inferInstance, hadmF, e, ?_⟩
  cases hinv : B.inverse with
  | false =>
    let r : BlockGroupCopy n ≃ Fin n := g.toEquiv.trans B.points.symm
    let c : BlockGroupCopy n ≃ Fin n := e.trans (ext.symm.trans B.frequencies.symm)
    refine ⟨r, c, 1, one_ne_zero, hHsymm, ?_, horth⟩
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.map_apply,
      FourierBlock.matrix, hinv, Bool.false_eq_true, ↓reduceIte, Matrix.reindex_apply,
      Equiv.symm_symm, Matrix.smul_apply, smul_eq_mul, one_mul, r, c, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    have hval := hext (ext.symm (e b)) a
    rw [ext.apply_symm_apply] at hval
    exact hval.symm.trans (hsymm b a)
  | true =>
    let r : BlockGroupCopy n ≃ Fin n := e.trans (ext.symm.trans B.frequencies.symm)
    let c : BlockGroupCopy n ≃ Fin n := (Equiv.neg (BlockGroupCopy n)).trans
      (g.toEquiv.trans B.points.symm)
    refine ⟨r, c, f (Fintype.card B.G : K)⁻¹, ?_, hHsymm, ?_, horth⟩
    · exact fun h0 => inv_ne_zero B.admissible.left (f.injective (h0.trans (map_zero f).symm))
    · ext a b
      simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.map_apply,
        FourierBlock.matrix, hinv, ↓reduceIte, Matrix.reindex_apply, Equiv.symm_symm,
        inverseFourierMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        r, c, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.neg_apply, map_mul]
      congr 1
      have hneg : -(g (-b)) = g b := by rw [map_neg, neg_neg]
      change f (fourierMatrix B.G K (ext.symm (e a)) (-(g (-b)))) =
        fourierMatrix (BlockGroupCopy n) F (e a) b
      rw [hneg]
      have hval := hext (ext.symm (e a)) b
      rw [ext.apply_symm_apply] at hval
      exact hval.symm

/-- Reindexing and nonzero column scaling of an augmented matrix `(1 | M)` cannot increase its
list value under a conjugated left factor `Q`. -/
private theorem listValue_augmented_reindex {K : Type*} [Field K] {R D : Type}
    [Fintype R] [Fintype D] [DecidableEq R] [DecidableEq D]
    (φ : SpectralPoint K (Fin 3)) (M Q : Matrix R R K) (H : Matrix D D K)
    (r c : D ≃ R) (s : K) (hs : s ≠ 0) (he : M.submatrix r c = s • H) :
    listValue φ (Q.submatrix r r * Matrix.fromCols (1 : Matrix D D K) H) ≤
      listValue φ (Q * Matrix.fromCols (1 : Matrix R R K) M) := by
  let e := r.sumCongr c
  let A := (Q * Matrix.fromCols (1 : Matrix R R K) M).submatrix r e
  have ha : A = Q.submatrix r r * Matrix.fromCols (1 : Matrix D D K) (s • H) := by
    unfold A
    rw [Matrix.submatrix_mul _ _ r r e r.bijective, ← he]
    congr 1
    ext i j
    cases j <;> simp [e, Matrix.one_apply]
  let scale : D ⊕ D → K := Sum.elim (fun _ => 1) (fun _ => s⁻¹)
  have hscale : Matrix.of (fun i j => 1 * A i j * scale j) =
      Q.submatrix r r * Matrix.fromCols (1 : Matrix D D K) H := by
    rw [ha, Matrix.mul_fromCols, Matrix.mul_fromCols, Matrix.mul_smul]
    ext i j
    cases j <;> simp [scale, mul_right_comm, hs]
  rw [← hscale]
  exact (listValue_scale_le φ A (fun _ => 1) scale).trans_eq (listValue_reindex φ _ r e)

end EchelonAndCoordinates

/-! ### Main block-triangular rank-plus-sparse obstruction -/

section MainObstruction

private theorem block_projected_detect {K F : Type*} [Field K] [Field F] [Infinite F]
    (S : SpectralSpace F Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    (f : K →+* F) {n : ℕ} (hn : 2 ≤ n) (hl : 1000 ≤ Real.sqrt (Real.logb 2 n))
    (B : FourierBlock K n) (D : Matrix (Fin n) (Fin n) F)
    (hD : ((n - D.rank : ℕ) : ℝ) ≤ (2 : ℝ) ^ (-(100 : ℤ)) * (n : ℝ)) :
    let L := batchHeight (Real.logb 2 n)
    (9 / 5 : ℝ) * n ≤
      listValue (S.point ![batchCenter, rectangleSites L 1 0, rectangleSites L 1 2])
        (D * Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) (B.matrix.map f)ᵀ) := by
  intro L
  have hsb := batch_scale_bounds hl
  obtain ⟨G', _, _, _, hadm, e, r, c, s, hs, hsymm, hsub, σ, hσ⟩ :=
    block_symmetric_coordinates B f
  let H := (fourierMatrix G' F).submatrix e id
  have hcard : Fintype.card G' = n := by simpa using Fintype.card_congr r
  have : Nonempty G' := Fintype.card_pos_iff.mp (by omega)
  have hsat : S.toPricedSpace.price (rectangleSites L 1) (phaseTensor H) =
      2 * batchTriangle L * Real.log (Fintype.card G') := by
    have h := fourier_rectanglePrice S hhom hconv hadm e hsb.height_pos.le 1
    simpa only [H, batchTriangle, show 2 * ((L + Real.sqrt (L ^ 2 + 1)) / 2) =
      L + Real.sqrt (L ^ 2 + 1) by ring, one_pow] using h
  have h0 : (0 : Plane) = batchCenter := by ext i; fin_cases i <;> rfl
  have hfull := full_list_detection S hhom hconv hsb.height_pos hsb.ratio
    (by simpa only [hcard, batchTriangle] using hsb.gap) H hsymm σ hσ hsat
  have hrankEq : (D.submatrix r r).rank = D.rank := Matrix.rank_submatrix D r r
  have hproj := projected_list_detection S hhom hconv hsb.height_pos hsb.triangle_le hsb.hub_le
    (by simpa only [hcard, batchTriangle, batchHubTriangle] using hsb.excess) H (D.submatrix r r)
    hfull (by simpa only [hcard, hrankEq] using hD)
  rw [hcard, h0] at hproj
  exact hproj.trans (listValue_augmented_reindex _ (B.matrix.map f)ᵀ D H r c s hs hsub)

/-- **Core batched Fourier obstruction:** over any infinite field `F` with a homogeneous, jointly
convex spectral plane `S`, a block-upper-triangular matrix `U` across `M ≥ 1` blocks whose diagonal
blocks are augmented transposed order-`n` Fourier blocks (`1000 ≤ √(log₂ n)`) cannot decompose as
`B_err + Z_err` with `B_err.rank ≤ 2^(-100) * (M * n) / 200` and
`matrixEntryCount Z_err ≤ M * n * 2 ^ (√(log₂ n) / 8)`. -/
theorem blockTriangular_rankSparse_obstruction {K F : Type*} [Field K] [Field F] [Infinite F]
    [DecidableEq F] (S : SpectralSpace F Plane)
    (hhom : S.HasHomogeneousPrice planeSiteCone) (hconv : S.HasConvexPrice planeSiteCone)
    (f : K →+* F) {J n M : ℕ} (B : Fin J → FourierBlock K n) (idx : Fin M → Fin J)
    (hM : 1 ≤ M) (hn : 2 ≤ n) (hl : 1000 ≤ Real.sqrt (Real.logb 2 n))
    (U B_err Z_err : Matrix (Fin n × Fin M) ((Fin n ⊕ Fin n) × Fin M) F)
    (hupper : ∀ a b i j, j < i → U (a, i) (b, j) = 0)
    (hdiag : ∀ m : Fin M,
      U.submatrix (·, m) (·, m) =
        Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) ((B (idx m)).matrix.map f)ᵀ)
    (hdecomp : U = B_err + Z_err)
    (hrank : (B_err.rank : ℝ) ≤ (2 : ℝ) ^ (-(100 : ℤ)) * ((M : ℝ) * n) / 200)
    (hsparse : (matrixEntryCount Z_err : ℝ) ≤
      (M : ℝ) * n * (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8)) : False := by
  have : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  let L := batchHeight (Real.logb 2 n)
  let zL : Fin 3 → Plane := ![batchCenter, rectangleSites L 1 0, rectangleSites L 1 2]
  have hsb := batch_scale_bounds hl
  have hδ : 0 < batchTriangle L := by linarith [hsb.half_le]
  have htri : (dist batchCenter (rectangleSites L 1 0) +
      dist batchCenter (rectangleSites L 1 2) +
      dist (rectangleSites L 1 0) (rectangleSites L 1 2)) / 2 = batchTriangle L := by
    rw [batch_center_dist, batch_center_dist, (batch_vertical hsb.height_pos.le).left]
    unfold batchTriangle; ring
  have hdelL : S.delta (univ.image zL) = batchTriangle L := by
    rw [delta_image_fin3 S hhom hconv, htri]
  have hadd := S.point_isAdditive zL (hdelL.symm ▸ hδ)
  obtain ⟨Q, hQB, hQrank⟩ := exists_left_kernel_projection B_err
  obtain ⟨E, hEupper, hErank⟩ := exists_echelon_left_factor Q
  let P := E * Q
  have hPU : P * U = P * Z_err := by
    rw [hdecomp, Matrix.mul_add, Matrix.mul_assoc, hQB, Matrix.mul_zero, zero_add]
  have hPupper : ∀ a b i j, j < i → (P * U) (a, i) (b, j) = 0 := fun a b i j hji => by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
    rcases lt_or_ge k i with hki | hik
    · rw [show P (a, i) (r, k) = 0 from hEupper a r i k hki, zero_mul]
    · rw [hupper r b k j (lt_of_lt_of_le hji hik), mul_zero]
  let D (m : Fin M) : Matrix (Fin n) (Fin n) F := P.submatrix (·, m) (·, m)
  have hPUdiag (m : Fin M) :
      (P * U).submatrix (·, m) (·, m) =
        D m * Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) ((B (idx m)).matrix.map f)ᵀ := by
    rw [← hdiag m]
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, D]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_eq_single m (fun k _ hkm => ?_) (by simp)
    rcases lt_or_gt_of_ne hkm with hlt | hgt
    · rw [show P (a, m) (r, k) = 0 from hEupper a r m k hlt, zero_mul]
    · rw [hupper r b k m hgt, mul_zero]
  have hsumVal :
      (∑ m : Fin M, listValue (S.point zL) (D m *
        Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) ((B (idx m)).matrix.map f)ᵀ)) ≤
      listValue (S.point zL) (P * Z_err) := by
    rw [← hPU, ← Finset.sum_congr rfl fun m _ => congrArg (listValue (S.point zL)) (hPUdiag m),
      ← listValue_blockDiagonal hadd]
    exact listValue_diagonalBlocks_le S zL (hdelL.symm ▸ hδ) (P * U) hPupper
  have hdict : listValue (S.point zL) (P * Z_err) ≤ (179 / 100 : ℝ) * ((M : ℝ) * n) := by
    have hd := listValue_dictionary_le S hhom hconv batchCenter
      (rectangleSites L 1 0) (rectangleSites L 1 2) (htri.symm ▸ hδ) P Z_err
    rw [htri, (batch_vertical hsb.height_pos.le).left, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, Nat.cast_mul, mul_comm (n : ℝ) (M : ℝ)] at hd
    have hMn : (0 : ℝ) < (M : ℝ) * n := by positivity
    have hexp := Real.rpow_le_rpow (by positivity)
      (show (matrixEntryCount Z_err : ℝ) / ((M : ℝ) * n) ≤
        (2 : ℝ) ^ (Real.sqrt (Real.logb 2 n) / 8) from
        (div_le_iff₀ hMn).mpr (by simpa only [mul_comm] using hsparse))
      (div_nonneg hsb.height_pos.le hδ.le)
    have h1 := hd.trans
      (mul_le_mul_of_nonneg_left (hexp.trans (batch_dictionary_exponent hl)) hMn.le)
    linarith
  have hlossSum : (∑ m : Fin M, ((n - (D m).rank : ℕ) : ℝ)) = (B_err.rank : ℝ) := by
    have hnat : (∑ m : Fin M, (n - (D m).rank)) + ∑ m : Fin M, (D m).rank = M * n := by
      rw [← Finset.sum_add_distrib]
      have hterm (m : Fin M) : (n - (D m).rank) + (D m).rank = n :=
        Nat.sub_add_cancel (by simpa using Matrix.rank_le_height (D m))
      simp [hterm]
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at hQrank
    rw [hErank] at hnat
    exact_mod_cast (by omega : (∑ m : Fin M, (n - (D m).rank)) = B_err.rank)
  refine projected_list_obstruction (ι := Fin M) (n := (n : ℝ)) (ε := (2 : ℝ) ^ (-(100 : ℤ)))
    (by positivity) (by positivity)
    (fun m => ((n - (D m).rank : ℕ) : ℝ))
    (fun m => listValue (S.point zL) (D m *
      Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) ((B (idx m)).matrix.map f)ᵀ))
    (fun _ => Nat.cast_nonneg _)
    (fun _ => listValue_nonneg _ _)
    (by simpa only [Fintype.card_fin, hlossSum] using hrank)
    (fun m hm => block_projected_detect S hhom hconv f hn hl (B (idx m)) (D m) hm)
    (by simpa only [Fintype.card_fin] using hsumVal.trans hdict)

end MainObstruction

end Cslib.Circuits
