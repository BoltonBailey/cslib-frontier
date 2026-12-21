/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Foundations.Combinatorics.CentralBinomial
import CslibFrontier.Foundations.Combinatorics.InclusionMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod

/-!
# Inclusion-Matrix Proof of the Uniform Frankl–Wilson Theorem (`|L| ≤ d`)

This module formalizes subset inclusion matrices `W_{t, k}`, their rank bounds over arbitrary
fields and `ZMod p` [Gottlieb1966] [Wilson1990] [Frankl1990], and the inclusion-matrix uniform
Frankl–Wilson intersection theorem [FranklWilson1981]:

* `Cslib.ForMathlib.Finset.inclusionMatrix`: the inclusion matrix `W_{t, k}(U)` indexed by
  `t`-subsets and `k`-subsets of `U`, satisfying
  `W_{t, s} * W_{s, k} = C(k - t, s - t) • W_{t, k}` for `t ≤ s`
  (`Cslib.ForMathlib.Finset.inclusionMatrix_mul_inclusionMatrix`).
* `Cslib.ForMathlib.Finset.rank_inclusionMatrix_eq_choose`,
  `Cslib.ForMathlib.Finset.rank_inclusionMatrix_zmod_eq_choose`:
  Gottlieb's full-row-rank theorem over any field where `1, …, k` are nonzero (and over `ZMod p`
  when `k < p`), derived directly from
  `Cslib.ForMathlib.Finset.eq_zero_of_sum_powersetCard_eq_zero`.
* `Cslib.ForMathlib.Finset.rank_cumulInclusionMatrix_le`: for any field `K`, any `d`-uniform family
  `A : ι → Finset κ`, and `s ≤ d`, the cumulative inclusion matrix `Z*(A, s)` (with columns indexed
  by `{T : Finset κ // #T ≤ s}`) has `K`-rank at most `C(|κ|, s)` [Frankl1990], deduced from the
  `ℚ`-rank bound via `Matrix.rank_map_le_rank_map_of_injective`.
* `Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_mem`: **Uniform Frankl–Wilson theorem**
  over any field `K` [FranklWilson1981] [Frankl1990]: any `d`-uniform family `A : ι → Finset κ` with
  `(d : K) ∉ L`, all distinct pairwise intersection sizes casting into `L : Finset K`, and
  `#L ≤ d` satisfies `|ι| ≤ C(|κ|, |L|)` (with no characteristic hypothesis on `K`).
* `Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_mem_zmod` and
  `Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_ne_zmod`: the modular specializations to
  `ZMod p` for a prime `p` under `#L ≤ d` and `p - 1 ≤ d` (for example, `p = 3`, `d = 4`,
  `L = {0, 2}`).

The side condition `#L ≤ d` cannot be dropped: with `n = 4`, `d = 2`, `p = 5` and
`L = {0, 1, 3, 4}`, the six `2`-subsets of a `4`-set satisfy the other hypotheses, yet
`C(4, 4) = 1`.

## Main results

* `Cslib.ForMathlib.Finset.inclusionMatrix_mul_inclusionMatrix`
* `Cslib.ForMathlib.Finset.rank_inclusionMatrix_eq_choose`
* `Cslib.ForMathlib.Finset.rank_inclusionMatrix_zmod_eq_choose`
* `Cslib.ForMathlib.Finset.rank_cumulInclusionMatrix_le`
* `Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_mem`
* `Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_mem_zmod`
* `Cslib.ForMathlib.Fintype.card_le_choose_of_card_inter_ne_zmod`

## References

* [P. Frankl and R. M. Wilson,
  *Intersection Theorems with Geometric Consequences*][FranklWilson1981]
* [P. Frankl, *Intersection Theorems and Mod $p$ Rank of Inclusion Matrices*][Frankl1990]
* [D. H. Gottlieb, *A certain class of incidence matrices*][Gottlieb1966]
* [R. M. Wilson,
  *A Diagonal Form for the Incidence Matrices of $t$-Subsets vs. $k$-Subsets*][Wilson1990]
-/

public section

open Finset Submodule Module Matrix

/-! ### Subset inclusion matrices and Gottlieb's modular full-rank theorem -/

namespace Cslib.ForMathlib.Finset

section InclusionMatrices

variable {α : Type*} [DecidableEq α]

/-- The **subset inclusion matrix** `W_{t, k}` on a finite set `U` over a semiring `R`: rows are
indexed by `U.powersetCard t`, columns by `U.powersetCard k`, with entry `1` if `A ⊆ B` and `0`
otherwise [Gottlieb1966] [Wilson1990]. -/
@[expose] def inclusionMatrix (R : Type*) [Zero R] [One R] (U : Finset α) (t k : ℕ) :
    Matrix (U.powersetCard t) (U.powersetCard k) R :=
  fun A B => if A.val ⊆ B.val then 1 else 0

/-- The `t`-subset family incidence matrix of `A : ι → Finset κ` over `R`. -/
@[expose] def familyInclusionMatrix (R : Type*) [Zero R] [One R] {ι κ : Type*} [Fintype κ]
    [DecidableEq κ] (A : ι → Finset κ) (t : ℕ) :
    Matrix ι ((univ : Finset κ).powersetCard t) R :=
  fun i T => if T.val ⊆ A i then 1 else 0

/-- The cumulative inclusion matrix `Z*(A, s)` of `A : ι → Finset κ`, whose columns range over all
subsets `T : Finset κ` of size `#T ≤ s` [Frankl1990]. -/
@[expose] def cumulInclusionMatrix (R : Type*) [Zero R] [One R] {ι κ : Type*} [DecidableEq κ]
    (A : ι → Finset κ) (s : ℕ) :
    Matrix ι {T : Finset κ // #T ≤ s} R :=
  fun i T => if T.val ⊆ A i then 1 else 0

private theorem card_filter_powersetCard_subset_eq {U A T : Finset α} {s t d : ℕ}
    (hAU : A ⊆ U) (hAd : #A = d) (hTt : #T = t) (hts : t ≤ s) :
    #{S ∈ U.powersetCard s | T ⊆ S ∧ S ⊆ A} = if T ⊆ A then (d - t).choose (s - t) else 0 := by
  classical
  split_ifs with hTA
  · rw [← hAd, ← hTt, ← card_sdiff_of_subset hTA, ← card_powersetCard]
    refine card_bij
      (fun S _ => S \ T)
      (fun S hS => by
        obtain ⟨hSU, hT_S, hSA⟩ := mem_filter.mp hS
        rw [mem_powersetCard] at hSU ⊢
        refine ⟨sdiff_subset_sdiff hSA Subset.rfl, ?_⟩
        rw [card_sdiff_of_subset hT_S, hSU.2, hTt])
      (fun S₁ hS₁ S₂ hS₂ heq => by
        have h1 : T ⊆ S₁ := (mem_filter.mp hS₁).2.1
        have h2 : T ⊆ S₂ := (mem_filter.mp hS₂).2.1
        rw [← union_sdiff_of_subset h1, ← union_sdiff_of_subset h2, heq])
      (fun R hR => by
        obtain ⟨hRsub, hRcard⟩ := mem_powersetCard.mp hR
        have hRdisj : Disjoint T R := disjoint_sdiff_self_right.mono_right hRsub
        refine ⟨T ∪ R, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hTA.trans hAU)
          (hRsub.trans (sdiff_subset.trans hAU)), ?_⟩, subset_union_left,
          union_subset hTA (hRsub.trans sdiff_subset)⟩, ?_⟩
        · rw [card_union_of_disjoint hRdisj, hRcard]; omega
        · exact union_sdiff_cancel_left hRdisj)
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S _ h
    exact hTA (h.1.trans h.2)

private theorem sum_powersetCard_subset_subset (R : Type*) [CommSemiring R] {U A T : Finset α}
    {s t d : ℕ} (hAU : A ⊆ U) (hAd : #A = d) (hTt : #T = t) (hts : t ≤ s) :
    ∑ S : U.powersetCard s,
        (if T ⊆ S.val then (1 : R) else 0) * (if S.val ⊆ A then 1 else 0) =
      (((d - t).choose (s - t) : ℕ) : R) * (if T ⊆ A then 1 else 0) := by
  classical
  rw [Finset.univ_eq_attach, Finset.sum_attach (U.powersetCard s)
    (fun S => (if T ⊆ S then (1 : R) else 0) * (if S ⊆ A then 1 else 0))]
  calc ∑ S ∈ U.powersetCard s, (if T ⊆ S then (1 : R) else 0) * (if S ⊆ A then 1 else 0)
      = ∑ S ∈ U.powersetCard s, if T ⊆ S ∧ S ⊆ A then (1 : R) else 0 :=
        sum_congr rfl fun S _ => by by_cases h₁ : T ⊆ S <;> by_cases h₂ : S ⊆ A <;> simp [h₁, h₂]
    _ = ((#{S ∈ U.powersetCard s | T ⊆ S ∧ S ⊆ A} : ℕ) : R) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ = (((d - t).choose (s - t) : ℕ) : R) * (if T ⊆ A then 1 else 0) := by
        rw [card_filter_powersetCard_subset_eq hAU hAd hTt hts]; split_ifs <;> simp

/-- **Inclusion-matrix composition identity:** for `t ≤ s`,
`W_{t, s} * W_{s, k} = C(k - t, s - t) • W_{t, k}` [Gottlieb1966] [Wilson1990] (both sides
vanish when `k < s`). -/
theorem inclusionMatrix_mul_inclusionMatrix (R : Type*) [CommSemiring R] (U : Finset α)
    {t s k : ℕ} (hts : t ≤ s) :
    inclusionMatrix R U t s * inclusionMatrix R U s k =
      (((k - t).choose (s - t) : ℕ) : R) • inclusionMatrix R U t k := by
  ext T K
  obtain ⟨hKU, hKc⟩ := mem_powersetCard.mp K.property
  obtain ⟨_, hTc⟩ := mem_powersetCard.mp T.property
  simpa only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, inclusionMatrix] using
    sum_powersetCard_subset_subset R hKU hKc hTc hts

/-- **Family inclusion factorization:** for a `d`-uniform family `A : ι → Finset κ` and `t ≤ s`,
`familyInclusionMatrix R A s * (inclusionMatrix R univ t s)ᵀ = C(d - t, s - t) •
familyInclusionMatrix R A t`. -/
theorem familyInclusionMatrix_mul_inclusionMatrix (R : Type*) [CommSemiring R] {ι κ : Type*}
    [Fintype κ] [DecidableEq κ] (A : ι → Finset κ) {d t s : ℕ} (hcard : ∀ i, #(A i) = d)
    (hts : t ≤ s) :
    familyInclusionMatrix R A s * (inclusionMatrix R univ t s)ᵀ =
      (((d - t).choose (s - t) : ℕ) : R) • familyInclusionMatrix R A t := by
  ext i T
  obtain ⟨_, hTc⟩ := mem_powersetCard.mp T.property
  simp only [Matrix.mul_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul,
    familyInclusionMatrix, inclusionMatrix]
  rw [sum_congr rfl fun _ _ => mul_comm _ _]
  exact sum_powersetCard_subset_subset R (subset_univ _) (hcard i) hTc hts

/-- **Gottlieb's theorem (matrix form):** for `t ≤ k`, `t + k ≤ #U`, and `1, …, k` nonzero in `F`,
left multiplication by `inclusionMatrix F U t k` (`v ↦ v ᵥ* W_{t, k}`) is injective
[Gottlieb1966]. -/
theorem vecMul_inclusionMatrix_injective {F : Type*} [Field F] (U : Finset α) {t k : ℕ}
    (htk : t ≤ k) (hsum : t + k ≤ #U) (hU : ∀ j : ℕ, 0 < j → j ≤ k → (j : F) ≠ 0) :
    Function.Injective (fun v : U.powersetCard t → F => v ᵥ* inclusionMatrix F U t k) := by
  classical
  intro v₁ v₂ hv
  dsimp only at hv
  have hzero : (v₁ - v₂) ᵥ* inclusionMatrix F U t k = 0 := by
    rw [sub_vecMul, hv, sub_self]
  let a : Finset α → F := fun A => if hA : A ∈ U.powersetCard t then (v₁ - v₂) ⟨A, hA⟩ else 0
  have ha : ∀ B ∈ U.powersetCard k, ∑ A ∈ B.powersetCard t, a A = 0 := by
    intro B hB
    have hrow := congrFun hzero ⟨B, hB⟩
    simp only [vecMul, dotProduct, inclusionMatrix, Pi.zero_apply] at hrow
    rw [Finset.univ_eq_attach] at hrow
    have h1 :
        ∑ A ∈ (U.powersetCard t).attach,
            a A.val * (if A.val ⊆ B then (1 : F) else 0) = 0 := by
      refine (sum_congr rfl fun A _ => ?_).trans hrow
      congr 1
      dsimp only [a]
      split_ifs with h
      · rfl
      · exact absurd A.property h
    rw [Finset.sum_attach (U.powersetCard t)
      (fun A => a A * (if A ⊆ B then (1 : F) else 0))] at h1
    have hsub : B.powersetCard t ⊆ U.powersetCard t :=
      powersetCard_mono (mem_powersetCard.mp hB).1
    rw [← h1]
    calc ∑ A ∈ B.powersetCard t, a A
        = ∑ A ∈ B.powersetCard t, a A * (if A ⊆ B then (1 : F) else 0) :=
          sum_congr rfl fun A hA => by simp [(mem_powersetCard.mp hA).1]
      _ = ∑ A ∈ U.powersetCard t, a A * (if A ⊆ B then (1 : F) else 0) :=
          sum_subset hsub fun A hAU hAnB => by
            have hnot : ¬ A ⊆ B := fun hAB =>
              hAnB (mem_powersetCard.mpr ⟨hAB, (mem_powersetCard.mp hAU).2⟩)
            simp [hnot]
  have ha0 := eq_zero_of_sum_powersetCard_eq_zero htk hsum hU ha
  ext A
  have hA := ha0 A.val A.property
  simp only [a, A.property, ↓reduceDIte, Pi.sub_apply, sub_eq_zero] at hA
  exact hA

/-- **Gottlieb's rank theorem:** for `t ≤ k`, `t + k ≤ #U`, and `1, …, k` nonzero in `F`,
`(inclusionMatrix F U t k).rank = (#U).choose t` [Gottlieb1966]. -/
theorem rank_inclusionMatrix_eq_choose {F : Type*} [Field F] (U : Finset α) {t k : ℕ}
    (htk : t ≤ k) (hsum : t + k ≤ #U) (hU : ∀ j : ℕ, 0 < j → j ≤ k → (j : F) ≠ 0) :
    (inclusionMatrix F U t k).rank = (#U).choose t := by
  classical
  refine le_antisymm ?_ ?_
  · exact (Matrix.rank_le_card_height _).trans (by rw [Fintype.card_coe, card_powersetCard])
  · have hinj : Function.Injective (inclusionMatrix F U t k)ᵀ.mulVecLin := by
      intro v₁ v₂ h
      apply vecMul_inclusionMatrix_injective U htk hsum hU
      ext B
      have hB := congrFun h B
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_transpose] using hB
    have hrange := LinearMap.finrank_range_of_inj hinj
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose,
      Module.finrank_fintype_fun_eq_card, Fintype.card_coe, card_powersetCard] at hrange
    exact hrange.symm.le

/-- **Gottlieb's theorem over `ZMod p`:** for prime `p` and `t ≤ k < p` with `t + k ≤ #U`,
`(inclusionMatrix (ZMod p) U t k).rank = (#U).choose t` [Gottlieb1966] [Frankl1990]. -/
theorem rank_inclusionMatrix_zmod_eq_choose {p : ℕ} [hp : Fact p.Prime] (U : Finset α) {t k : ℕ}
    (htk : t ≤ k) (hsum : t + k ≤ #U) (hkp : k < p) :
    (inclusionMatrix (ZMod p) U t k).rank = (#U).choose t :=
  rank_inclusionMatrix_eq_choose U htk hsum fun j hj0 hjk hj => by
    rw [ZMod.natCast_eq_zero_iff] at hj
    exact absurd (Nat.le_of_dvd hj0 hj) (by omega)

/-- Factorization rank bound for inclusion matrices: if `t ≤ s` and
`((k - t).choose (s - t) : K) ≠ 0`, then `(inclusionMatrix K U t k).rank ≤ (#U).choose s`. -/
theorem rank_inclusionMatrix_le_choose {K : Type*} [Field K] (U : Finset α) {t s k : ℕ}
    (hts : t ≤ s) (hc : (((k - t).choose (s - t) : ℕ) : K) ≠ 0) :
    (inclusionMatrix K U t k).rank ≤ (#U).choose s := by
  classical
  let c : K := (((k - t).choose (s - t) : ℕ) : K)
  have hmul :
      inclusionMatrix K U t k = c⁻¹ • (inclusionMatrix K U t s * inclusionMatrix K U s k) := by
    rw [inclusionMatrix_mul_inclusionMatrix K U hts, smul_smul, inv_mul_cancel₀ hc, one_smul]
  calc (inclusionMatrix K U t k).rank
      = (c⁻¹ • (inclusionMatrix K U t s * inclusionMatrix K U s k)).rank := by rw [hmul]
    _ ≤ (inclusionMatrix K U t s * inclusionMatrix K U s k).rank := Matrix.rank_smul_le _ _
    _ ≤ (inclusionMatrix K U t s).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (U.powersetCard s) := Matrix.rank_le_card_width _
    _ = (#U).choose s := by rw [Fintype.card_coe, card_powersetCard]

end InclusionMatrices

end Cslib.ForMathlib.Finset

/-! ### Cumulative inclusion rank -/

namespace Cslib.ForMathlib.Finset

private theorem map_cumulInclusionMatrix {R S ι κ : Type*} [Zero R] [One R] [Zero S] [One S]
    [DecidableEq κ] (f : R → S) (h0 : f 0 = 0) (h1 : f 1 = 1) (A : ι → Finset κ) (s : ℕ) :
    (cumulInclusionMatrix R A s).map f = cumulInclusionMatrix S A s := by
  ext i T
  simp only [Matrix.map_apply, cumulInclusionMatrix]
  split_ifs <;> simp [h0, h1]

/-- **Cumulative inclusion rank bound:** for any field `K`, any `d`-uniform family
`A : ι → Finset κ`, and any `s ≤ d`, the cumulative inclusion matrix `cumulInclusionMatrix K A s`
has rank at most `(Fintype.card κ).choose s` [Frankl1990]. -/
theorem rank_cumulInclusionMatrix_le {K ι κ : Type*} [Field K] [Finite ι]
    [Fintype κ] [DecidableEq κ] (A : ι → Finset κ) {d s : ℕ} (hcard : ∀ i, #(A i) = d)
    (hsd : s ≤ d) :
    (cumulInclusionMatrix K A s).rank ≤ (Fintype.card κ).choose s := by
  classical
  have hq : (cumulInclusionMatrix ℚ A s).rank ≤ (Fintype.card κ).choose s := by
    have hspan_le :
        Submodule.span ℚ (Set.range (cumulInclusionMatrix ℚ A s).col) ≤
          Submodule.span ℚ (Set.range (familyInclusionMatrix ℚ A s).col) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨T, rfl⟩
      let c : ℕ := (d - #T.val).choose (s - #T.val)
      have hc_pos : 0 < c := Nat.choose_pos (Nat.sub_le_sub_right hsd #T.val)
      have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
      have hcol :
          (c : ℚ) • (cumulInclusionMatrix ℚ A s).col T =
            ∑ S : (univ : Finset κ).powersetCard s,
              (if T.val ⊆ S.val then (1 : ℚ) else 0) • (familyInclusionMatrix ℚ A s).col S := by
        ext i
        simp only [Pi.smul_apply, Matrix.col_apply, cumulInclusionMatrix, smul_eq_mul,
          Finset.sum_apply, familyInclusionMatrix, c]
        exact (sum_powersetCard_subset_subset ℚ (subset_univ _) (hcard i) rfl T.property).symm
      rw [← inv_smul_smul₀ hc_ne ((cumulInclusionMatrix ℚ A s).col T), hcol]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun S _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩))
    calc (cumulInclusionMatrix ℚ A s).rank
        = Module.finrank ℚ
            (Submodule.span ℚ (Set.range (cumulInclusionMatrix ℚ A s).col)) :=
          (Matrix.finrank_span_range_col _).symm
      _ ≤ Module.finrank ℚ
            (Submodule.span ℚ (Set.range (familyInclusionMatrix ℚ A s).col)) :=
          Submodule.finrank_mono hspan_le
      _ = (familyInclusionMatrix ℚ A s).rank := Matrix.finrank_span_range_col _
      _ ≤ Fintype.card ((univ : Finset κ).powersetCard s) := Matrix.rank_le_card_width _
      _ = (Fintype.card κ).choose s := by rw [Fintype.card_coe, card_powersetCard, card_univ]
  have hmap := Matrix.rank_map_le_rank_map_of_injective (cumulInclusionMatrix ℤ A s)
    (Int.castRingHom K) (Int.castRingHom ℚ) Int.cast_injective
  rw [map_cumulInclusionMatrix _ (map_zero _) (map_one _),
    map_cumulInclusionMatrix _ (map_zero _) (map_one _)] at hmap
  exact hmap.trans hq

end Cslib.ForMathlib.Finset

/-! ### Uniform Frankl–Wilson intersection theorem (`|L| ≤ d`) -/

section UniformFranklWilson

open Finset Cslib.ForMathlib.Finset

private theorem sum_powersetCard_inter {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommSemiring R]
    (A B : Finset κ) (t : ℕ) :
    ∑ T ∈ (univ : Finset κ).powersetCard t,
        (if T ⊆ A then (1 : R) else 0) * (if T ⊆ B then 1 else 0) =
      (((#(A ∩ B)).choose t : ℕ) : R) := by
  have hfilt :
      ((univ : Finset κ).powersetCard t).filter (fun T => T ⊆ A ∧ T ⊆ B) =
        (A ∩ B).powersetCard t := by
    ext T
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, subset_inter_iff]
    tauto
  calc ∑ T ∈ (univ : Finset κ).powersetCard t,
        (if T ⊆ A then (1 : R) else 0) * (if T ⊆ B then 1 else 0)
      = ∑ T ∈ (univ : Finset κ).powersetCard t,
          if T ⊆ A ∧ T ⊆ B then (1 : R) else 0 :=
        sum_congr rfl fun T _ => by by_cases h₁ : T ⊆ A <;> by_cases h₂ : T ⊆ B <;> simp [h₁, h₂]
    _ = ((#((A ∩ B).powersetCard t) : ℕ) : R) := by
        rw [← sum_filter, hfilt, sum_const, nsmul_eq_mul, mul_one]
    _ = (((#(A ∩ B)).choose t : ℕ) : R) := by rw [card_powersetCard]

/-- Gram-matrix identity for the cumulative inclusion matrix `Z*(A, s)`: for any weight
function `c : ℕ → R` depending only on subset size, the `(i, j)`-entry of
`Z*(A, s) * diag(c(|T|)) * Z*(A, s)ᵀ` equals `∑_{t ≤ s} c t * C(|A i ∩ A j|, t)` [Frankl1990]. -/
private theorem cumulInclusionMatrix_mul_diagonal_mul_transpose_apply {ι κ R : Type*}
    [Fintype κ] [DecidableEq κ] [CommSemiring R] (A : ι → Finset κ) (s : ℕ) (c : ℕ → R)
    (i j : ι) :
    (cumulInclusionMatrix R A s * Matrix.diagonal (fun T : {T : Finset κ // #T ≤ s} => c #T.val) *
        (cumulInclusionMatrix R A s)ᵀ) i j =
      ∑ t ∈ range (s + 1), c t * (((#(A i ∩ A j)).choose t : ℕ) : R) := by
  classical
  have hbiU :
      (univ : Finset κ).powerset.filter (fun T => #T ≤ s) =
        (range (s + 1)).biUnion (fun t => (univ : Finset κ).powersetCard t) := by
    ext T
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_biUnion, mem_range,
      mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨#T, h, rfl⟩, fun ⟨_, ht, hTc⟩ => hTc ▸ ht⟩
  have hrhs :
      (cumulInclusionMatrix R A s * Matrix.diagonal (fun T : {T : Finset κ // #T ≤ s} => c #T.val) *
          (cumulInclusionMatrix R A s)ᵀ) i j =
        ∑ T : {T : Finset κ // #T ≤ s},
          c #T.val * ((if T.val ⊆ A i then (1 : R) else 0) * (if T.val ⊆ A j then 1 else 0)) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, cumulInclusionMatrix]
    exact Finset.sum_congr rfl fun T _ => by ring
  rw [hrhs]
  have hsub :
      (∑ T : {T : Finset κ // #T ≤ s},
          c #T.val * ((if T.val ⊆ A i then (1 : R) else 0) * (if T.val ⊆ A j then 1 else 0))) =
        ∑ T ∈ (univ : Finset κ).powerset.filter (fun T => #T ≤ s),
          c #T * ((if T ⊆ A i then (1 : R) else 0) * (if T ⊆ A j then 1 else 0)) := by
    rw [← Finset.sum_attach ((univ : Finset κ).powerset.filter fun T => #T ≤ s),
      ← Finset.univ_eq_attach]
    exact Fintype.sum_equiv
      { toFun := fun T => ⟨T.val, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), T.property⟩⟩
        invFun := fun T => ⟨T.val, (mem_filter.mp T.property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  rw [hsub, hbiU, Finset.sum_biUnion fun t₁ _ t₂ _ hne => Finset.disjoint_left.mpr fun T h₁ h₂ =>
      hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_powersetCard_inter, Finset.mul_sum]
  exact sum_congr rfl fun T hT => by rw [(mem_powersetCard.mp hT).2]

/-- Gram-matrix step of the uniform Frankl–Wilson bound when `1, …, #L` are nonzero in `K`. -/
private theorem card_le_choose_of_card_inter_mem_of_natCast_ne_zero {K ι κ : Type*} [Field K]
    [Fintype ι] [Fintype κ] [DecidableEq κ] (A : ι → Finset κ) {d : ℕ} (L : Finset K)
    (hcard : ∀ i, #(A i) = d) (hinter : ∀ i j, i ≠ j → (#(A i ∩ A j) : K) ∈ L)
    (hd : (d : K) ∉ L) (hL : #L ≤ d) (hchar : ∀ j : ℕ, 0 < j → j ≤ #L → (j : K) ≠ 0) :
    Fintype.card ι ≤ (Fintype.card κ).choose #L := by
  classical
  let s := #L
  let P : Polynomial K := ∏ l ∈ L, (Polynomial.X - Polynomial.C l)
  have hP_deg : P.natDegree ≤ s :=
    (Polynomial.natDegree_prod_le L _).trans (by simp [s])
  obtain ⟨c, hc⟩ := Polynomial.exists_coeffs_eq_sum_binomPoly s P hP_deg hchar
  let Z := cumulInclusionMatrix K A s
  let D : Matrix ι ι K := Matrix.diagonal fun _ => P.eval (d : K)
  have hfac : D = Z * Matrix.diagonal (fun T : {T : Finset κ // #T ≤ s} => c #T.val) * Zᵀ := by
    ext i j
    rw [cumulInclusionMatrix_mul_diagonal_mul_transpose_apply]
    have hpoly_eval :
        ∑ t ∈ range (s + 1), c t * (((#(A i ∩ A j)).choose t : ℕ) : K) =
          P.eval (#(A i ∩ A j) : K) := by
      have hc_eval := congrArg (fun Q : Polynomial K => Q.eval (#(A i ∩ A j) : K)) hc
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at hc_eval
      rw [hc_eval]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Polynomial.eval_binomPoly_natCast]
      exact fun m hm0 hmt => hchar m hm0 (hmt.trans (Nat.lt_succ_iff.mp (mem_range.mp ht)))
    rw [hpoly_eval]
    by_cases hij : i = j
    · subst hij
      simp [D, hcard i]
    · simp only [D, Matrix.diagonal_apply, hij, ↓reduceIte, P, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact (Finset.prod_eq_zero (hinter i j hij) (sub_self _)).symm
  have hP_ne : P.eval (d : K) ≠ 0 := by
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun l hl => sub_ne_zero.mpr fun h => hd (h ▸ hl)
  have hD_rank : D.rank = Fintype.card ι := by
    rw [Matrix.rank_diagonal]
    simp [hP_ne]
  calc Fintype.card ι = D.rank := hD_rank.symm
    _ = (Z * Matrix.diagonal (fun T : {T : Finset κ // #T ≤ s} => c #T.val) * Zᵀ).rank := by
        rw [hfac]
    _ ≤ (Z * Matrix.diagonal (fun T : {T : Finset κ // #T ≤ s} => c #T.val)).rank :=
        Matrix.rank_mul_le_left _ _
    _ ≤ Z.rank := Matrix.rank_mul_le_left _ _
    _ ≤ (Fintype.card κ).choose s := rank_cumulInclusionMatrix_le A hcard hL

namespace Cslib.ForMathlib.Fintype

/-- **Uniform Frankl–Wilson intersection theorem** [FranklWilson1981] [Frankl1990]: for any field
`K` and finite set `L : Finset K`, any `d`-uniform family `A : ι → Finset κ` with `(d : K) ∉ L`
whose distinct members have pairwise intersection cardinalities lying in `L` (under `Nat.cast`) has
at most `(|κ|).choose #L` members, provided `#L ≤ d`. -/
theorem card_le_choose_of_card_inter_mem {K ι κ : Type*} [Field K]
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : ι → Finset κ) {d : ℕ} (L : Finset K)
    (hcard : ∀ i, #(A i) = d)
    (hinter : ∀ i j, i ≠ j → (#(A i ∩ A j) : K) ∈ L)
    (hd : (d : K) ∉ L) (hL : #L ≤ d) :
    Fintype.card ι ≤ (Fintype.card κ).choose #L := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp
  have hdn : d ≤ Fintype.card κ := hcard i₀ ▸ card_le_univ (A i₀)
  by_cases hhalf : #L ≤ Fintype.card κ / 2
  · -- Restrict `L` to the image of `ℕ → K` so that `1, …, #L'` are automatically nonzero in `K`.
    let L' : Finset K := L.filter fun x => ∃ m : ℕ, (m : K) = x
    have hL'_le : #L' ≤ #L := card_filter_le _ _
    have hchar : ∀ j : ℕ, 0 < j → j ≤ #L' → (j : K) ≠ 0 := by
      intro j hj0 hjL hj
      have hmod (m : ℕ) : (m : K) = ((m % j : ℕ) : K) := by
        have hm := congrArg (Nat.cast : ℕ → K) (Nat.div_add_mod m j)
        simpa [Nat.cast_add, Nat.cast_mul, hj] using hm.symm
      let S : Finset K := (range j).image (Nat.cast : ℕ → K)
      have hmem_S (m : ℕ) : (m : K) ∈ S :=
        mem_image.mpr ⟨m % j, mem_range.mpr (Nat.mod_lt m hj0), (hmod m).symm⟩
      have hsub : L' ⊆ S.erase (d : K) := by
        intro x hx
        obtain ⟨hxL, m, rfl⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨fun h => hd (h ▸ hxL), hmem_S m⟩
      have hle : #L' ≤ j - 1 := calc
        #L' ≤ #(S.erase (d : K)) := card_le_card hsub
        _ = #S - 1 := card_erase_of_mem (hmem_S d)
        _ ≤ #(range j) - 1 := Nat.sub_le_sub_right card_image_le 1
        _ = j - 1 := by rw [Finset.card_range]
      omega
    calc Fintype.card ι
        ≤ (Fintype.card κ).choose #L' :=
          card_le_choose_of_card_inter_mem_of_natCast_ne_zero A L' hcard
            (fun i j hij => mem_filter.mpr ⟨hinter i j hij, _, rfl⟩)
            (fun h => hd (mem_of_mem_filter _ h)) (hL'_le.trans hL) hchar
      _ ≤ (Fintype.card κ).choose #L :=
          Cslib.choose_le_choose_of_le_of_le_half hL'_le hhalf
  · have hinj :
        Function.Injective fun i : ι => (⟨A i, hcard i⟩ : {S : Finset κ // #S = d}) := by
      intro i j hij
      by_contra hne
      have heq : A i = A j := congrArg Subtype.val hij
      have hmem := hinter i j hne
      rw [heq, inter_self, hcard j] at hmem
      exact hd hmem
    calc Fintype.card ι
        ≤ Fintype.card {S : Finset κ // #S = d} := Fintype.card_le_of_injective _ hinj
      _ = (Fintype.card κ).choose d := Fintype.card_finset_len d
      _ = (Fintype.card κ).choose (Fintype.card κ - d) := (Nat.choose_symm hdn).symm
      _ ≤ (Fintype.card κ).choose (Fintype.card κ - #L) :=
          Cslib.choose_le_choose_of_le_of_le_half (by omega) (by omega)
      _ = (Fintype.card κ).choose #L := Nat.choose_symm (hL.trans hdn)

/-- **Modular Frankl–Wilson theorem**, uniform case [FranklWilson1981] [Frankl1990]: for a prime
`p` and a set `L : Finset (ZMod p)` of residues modulo `p`, any `d`-uniform family
`A : ι → Finset κ` with `(d : ZMod p) ∉ L` whose distinct members have pairwise intersection
cardinalities in `L` mod `p` has at most `(|κ|).choose #L` members, provided `#L ≤ d`. -/
theorem card_le_choose_of_card_inter_mem_zmod {p : ℕ} [Fact p.Prime]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : ι → Finset κ) {d : ℕ}
    (L : Finset (ZMod p)) (hcard : ∀ i, #(A i) = d)
    (hinter : ∀ i j, i ≠ j → (#(A i ∩ A j) : ZMod p) ∈ L) (hd : (d : ZMod p) ∉ L)
    (hL : #L ≤ d) :
    Fintype.card ι ≤ (Fintype.card κ).choose #L :=
  card_le_choose_of_card_inter_mem A L hcard hinter hd hL

/-- Avoiding-residue specialization of the modular Frankl–Wilson bound: any `d`-uniform family with
`p - 1 ≤ d` whose distinct members never intersect in `d` mod `p` elements has at most
`(|κ|).choose (p - 1)` members [FranklWilson1981]. -/
theorem card_le_choose_of_card_inter_ne_zmod {p : ℕ} [Fact p.Prime]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (A : ι → Finset κ) {d : ℕ}
    (hcard : ∀ i, #(A i) = d) (hinter : ∀ i j, i ≠ j → (#(A i ∩ A j) : ZMod p) ≠ (d : ZMod p))
    (hd : p - 1 ≤ d) :
    Fintype.card ι ≤ (Fintype.card κ).choose (p - 1) := by
  let L : Finset (ZMod p) := Finset.univ.erase (d : ZMod p)
  have hLc : #L = p - 1 := by
    simp only [L, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  simpa only [hLc] using
    card_le_choose_of_card_inter_mem_zmod A L hcard
      (fun i j hij => mem_erase.mpr ⟨hinter i j hij, mem_univ _⟩) (notMem_erase _ _)
      (hLc.le.trans hd)

end Cslib.ForMathlib.Fintype

end UniformFranklWilson
