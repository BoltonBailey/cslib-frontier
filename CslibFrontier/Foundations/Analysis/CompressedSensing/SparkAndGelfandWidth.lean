/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Lattice
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Kruskal Spark, Sparse Packing, Instance-Optimal Recovery, and Gelfand Width Lower Bounds

1. **Exact Kruskal rank (`matrixSpark`) & adaptive `1`-sparse threshold:** uniform exact `s`-sparse
   recovery iff `2 * s + 1 ≤ matrixSpark A`, exact `m ≥ 2 * s` Vandermonde threshold, and exact
   `m ≥ 2` adaptive linear threshold for `1`-sparse recovery in `ℝ^N` (`N ≥ 2`) ([Kruskal1977],
   [DonohoElad2003], [FoucartRauhut2013]).
2. **Universal `s`-sparse Gilbert–Varshamov packing (`exists_sparse_l1_packing`):** at least
   `(1 + N / (2s)) ^ (s / 8)` vectors in `B₁^N` (`2 ≤ P.card`) separated by `1 / 4` in `ℓ₁` and
   `1 / √(2s)` in `ℓ₂` ([Gilbert1952], [Varshamov1957]).
3. **Instance-optimal `ℓ₁/ℓ₂` and Gelfand-width lower bounds:** nonlinear-decoder measurement lower
   bounds and `d^m(B₁^N, ℓ₂)` lower bounds via Haar-volume packing ([CohenDahmenDeVore2009],
   [FoucartPajorRauhutUllrich2010], [DoBaIndykPriceWoodruff2010], [GarnaevGluskin1984],
   [FoucartRauhut2013]).

## Main definitions

* `Cslib.CompressedSensing.matrixSpark`: spark (Kruskal rank plus one) of a real matrix in `ℕ∞`.
* `Cslib.CompressedSensing.AdaptiveLinearDecoder`,
  `Cslib.CompressedSensing.AdaptiveLinearDecoder.eval`: depth-`m` adaptive real linear protocols.
* `Cslib.CompressedSensing.gelfandWidthL1L2`: the `m`-th Gelfand width `d^m(B₁^N, ℓ₂)`.

Uses the canonical `IsSparse`, `l1Norm`, `l2NormSq`, `l2Norm`, and `bestSparseErrL1` definitions
from `CslibFrontier.Foundations.Analysis.CompressedSensing.NullSpaceAndCoherence`.

## Main results

* `Cslib.CompressedSensing.exists_sparse_decoder_iff_spark`,
  `Cslib.CompressedSensing.matrixSpark_le_rows_add_one`,
  `Cslib.CompressedSensing.exists_matrix_sparse_decoder_iff`: exact spark characterization and
  `m ≥ 2 * s` Vandermonde measurement threshold.
* `Cslib.CompressedSensing.exists_adaptive_one_sparse_decoder_iff`: exact adaptive `1`-sparse
  threshold (`N = 0 ∨ (N = 1 ∧ 1 ≤ m) ∨ 2 ≤ m`).
* `Cslib.CompressedSensing.exists_sparse_l1_packing`: universal `s`-sparse GV packing in `B₁^N`.
* `Cslib.CompressedSensing.instance_optimal_l1_l2_measurements_ge`: nonlinear-decoder instance-
  optimal `ℓ₁/ℓ₂` measurement lower bound.
* `Cslib.CompressedSensing.gelfandWidthL1L2_boundary`,
  `Cslib.CompressedSensing.gelfandWidth_l1_l2_ge`: boundary values and Gelfand-width lower bound.

## References

* [Kruskal1977]
* [DonohoElad2003]
* [FoucartRauhut2013]
* [Gilbert1952]
* [Varshamov1957]
* [CohenDahmenDeVore2009]
* [FoucartPajorRauhutUllrich2010]
* [DoBaIndykPriceWoodruff2010]
* [GarnaevGluskin1984]
-/

public section

namespace Cslib.CompressedSensing

open Finset
open scoped BigOperators

/-! ### 1. Matrix Spark and Norm Helpers -/

open scoped Classical in
/-- **Spark** (Kruskal rank plus one) of `A : Matrix (Fin m) (Fin N) ℝ` in `ℕ∞` ([Kruskal1977],
[DonohoElad2003]). -/
@[expose] noncomputable def matrixSpark {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ v : Fin N → ℝ, v ≠ 0 ∧ A.mulVec v = 0 ∧
    (((Finset.univ.filter fun j : Fin N => v j ≠ 0).card : ℕ) : ℕ∞) = k}

private theorem l1Norm_add_le {N : ℕ} (x y : Fin N → ℝ) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  simp only [l1Norm, Pi.add_apply, ← sum_add_distrib]
  exact sum_le_sum fun j _ => abs_add_le (x j) (y j)

private theorem l1Norm_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    l1Norm (c • x) = |c| * l1Norm x := by
  simp only [l1Norm, Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum]

private theorem l2Norm_smul {N : ℕ} (c : ℝ) (x : Fin N → ℝ) :
    l2Norm (c • x) = |c| * l2Norm x := by
  simp only [l2Norm, l2NormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem l2Norm_sub_le {N : ℕ} (x y z : Fin N → ℝ) :
    l2Norm (x - z) ≤ l2Norm (x - y) + l2Norm (y - z) := by
  simpa only [sub_add_sub_cancel] using l2Norm_add_le (x - y) (y - z)

private theorem l2Norm_le_l1Norm {N : ℕ} (x : Fin N → ℝ) :
    l2Norm x ≤ l1Norm x := by
  refine Real.sqrt_le_iff.2 ⟨l1Norm_nonneg x, ?_⟩
  calc l2NormSq x = ∑ j : Fin N, |x j| * |x j| :=
        sum_congr rfl fun j _ => by rw [← sq, sq_abs]
    _ ≤ ∑ j : Fin N, |x j| * ∑ k : Fin N, |x k| :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun k => |x k|) (fun _ _ => abs_nonneg _) (mem_univ j))
          (abs_nonneg _)
    _ = (∑ j : Fin N, |x j|) ^ 2 := by rw [← sum_mul, sq]

private theorem l1Norm_le_sqrt_mul_l2Norm {N : ℕ} (x : Fin N → ℝ) :
    l1Norm x ≤ Real.sqrt N * l2Norm x := by
  have hsq : l1Norm x ^ 2 ≤ (N : ℝ) * l2NormSq x := by
    have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun j => |x j|)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sq_abs] at h
    exact h
  have hle := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (l1Norm_nonneg x), Real.sqrt_mul (Nat.cast_nonneg N)] at hle

private theorem exists_nonzero_ker_of_lt {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (hmN : m < N) :
    ∃ v : Fin N → ℝ, v ≠ 0 ∧ A.mulVec v = 0 := by
  have hker : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hdom : Module.finrank ℝ (Fin N → ℝ) = N := Module.finrank_fin_fun ℝ
    have hrg : Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤ m := by
      have hle := Submodule.finrank_le (LinearMap.range A.mulVecLin)
      rwa [Module.finrank_fin_fun ℝ] at hle
    omega
  have hne_bot : LinearMap.ker A.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker
    omega
  obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  exact ⟨v, hv0, LinearMap.mem_ker.1 hv_ker⟩

private theorem spark_ge_of_sparse_decoder {m N s : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (h : ∃ Δ : (Fin m → ℝ) → (Fin N → ℝ),
      ∀ x : Fin N → ℝ, IsSparse s x → Δ (A.mulVec x) = x) :
    ((2 * s + 1 : ℕ) : ℕ∞) ≤ matrixSpark A := by
  classical
  rcases h with ⟨Δ, hΔ⟩
  refine le_sInf ?_
  rintro k ⟨v, hv0, hAv, rfl⟩
  norm_cast
  by_contra hlt
  push Not at hlt
  set supp : Finset (Fin N) := univ.filter fun j => v j ≠ 0
  have hcard : supp.card ≤ 2 * s := by omega
  obtain ⟨S₁, hS₁_sub, hS₁_card⟩ := exists_subset_card_eq (min_le_right s supp.card)
  set S₂ : Finset (Fin N) := supp \ S₁
  have hS₁_le : S₁.card ≤ s := by
    rw [hS₁_card]
    exact min_le_left _ _
  have hS₂_le : S₂.card ≤ s := by
    rw [card_sdiff_of_subset hS₁_sub, hS₁_card]
    omega
  let x₁ : Fin N → ℝ := fun j => if j ∈ S₁ then v j else 0
  let x₂ : Fin N → ℝ := fun j => if j ∈ S₂ then -v j else 0
  have hx₁ : IsSparse s x₁ := ⟨S₁, hS₁_le, fun j hj => by simp only [x₁, hj, ↓reduceIte]⟩
  have hx₂ : IsSparse s x₂ := ⟨S₂, hS₂_le, fun j hj => by simp only [x₂, hj, ↓reduceIte]⟩
  have hsub : x₁ - x₂ = v := by
    funext j
    by_cases hj1 : j ∈ S₁
    · have hj2 : j ∉ S₂ := fun h => (mem_sdiff.1 h).2 hj1
      simp only [Pi.sub_apply, x₁, x₂, hj1, hj2, ↓reduceIte, sub_zero]
    · by_cases hj0 : v j = 0
      · have hj2 : j ∉ S₂ := fun h => (mem_filter.1 (mem_sdiff.1 h).1).2 hj0
        simp only [Pi.sub_apply, x₁, x₂, hj1, hj2, ↓reduceIte, sub_zero, hj0]
      · have hj2 : j ∈ S₂ := mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ j, hj0⟩, hj1⟩
        simp only [Pi.sub_apply, x₁, x₂, hj1, hj2, ↓reduceIte, zero_sub, neg_neg]
  have hAeq : A.mulVec x₁ = A.mulVec x₂ := by
    have h0 : A.mulVec x₁ - A.mulVec x₂ = 0 := by rw [← Matrix.mulVec_sub, hsub, hAv]
    exact sub_eq_zero.1 h0
  have heq : x₁ = x₂ := by rw [← hΔ x₁ hx₁, hAeq, hΔ x₂ hx₂]
  exact hv0 (by rw [← hsub, heq, sub_self])

private theorem exists_sparse_decoder_of_spark_ge {m N s : ℕ} (A : Matrix (Fin m) (Fin N) ℝ)
    (hspark : ((2 * s + 1 : ℕ) : ℕ∞) ≤ matrixSpark A) :
    ∃ Δ : (Fin m → ℝ) → (Fin N → ℝ),
      ∀ x : Fin N → ℝ, IsSparse s x → Δ (A.mulVec x) = x := by
  classical
  have hinj : ∀ x₁ x₂ : Fin N → ℝ,
      IsSparse s x₁ → IsSparse s x₂ → A.mulVec x₁ = A.mulVec x₂ → x₁ = x₂ := by
    intro x₁ x₂ ⟨S₁, hS₁, hx₁⟩ ⟨S₂, hS₂, hx₂⟩ hAeq
    by_contra hne
    have hv0 : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hne
    have hAv : A.mulVec (x₁ - x₂) = 0 := by rw [Matrix.mulVec_sub, hAeq, sub_self]
    have hsub : (univ.filter fun j : Fin N => (x₁ - x₂) j ≠ 0) ⊆ S₁ ∪ S₂ := by
      intro j hj
      by_contra hnot
      rw [mem_union, not_or] at hnot
      have h0 : (x₁ - x₂) j = 0 := by
        simp only [Pi.sub_apply, hx₁ j hnot.1, hx₂ j hnot.2, sub_zero]
      exact (mem_filter.1 hj).2 h0
    have hle : (univ.filter fun j : Fin N => (x₁ - x₂) j ≠ 0).card ≤ 2 * s :=
      (card_le_card hsub).trans ((card_union_le S₁ S₂).trans (by omega))
    have hge : ((2 * s + 1 : ℕ) : ℕ∞) ≤
        (((univ.filter fun j : Fin N => (x₁ - x₂) j ≠ 0).card : ℕ) : ℕ∞) :=
      hspark.trans (sInf_le ⟨x₁ - x₂, hv0, hAv, rfl⟩)
    have hge' : 2 * s + 1 ≤ (univ.filter fun j : Fin N => (x₁ - x₂) j ≠ 0).card :=
      Nat.cast_le.1 hge
    omega
  refine ⟨fun y => if h : ∃ x, IsSparse s x ∧ A.mulVec x = y then h.choose else 0, ?_⟩
  intro x hx
  have hex : ∃ z, IsSparse s z ∧ A.mulVec z = A.mulVec x := ⟨x, hx, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact hinj hex.choose x hex.choose_spec.1 hx hex.choose_spec.2

/-- **Exact Kruskal-rank / spark recovery equivalence** (all `m, N, s : ℕ`; [DonohoElad2003],
[FoucartRauhut2013]). -/
theorem exists_sparse_decoder_iff_spark {m N s : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) :
    (∃ Δ : (Fin m → ℝ) → (Fin N → ℝ),
        ∀ x : Fin N → ℝ, IsSparse s x → Δ (A.mulVec x) = x) ↔
      ((2 * s + 1 : ℕ) : ℕ∞) ≤ matrixSpark A :=
  ⟨spark_ge_of_sparse_decoder A, exists_sparse_decoder_of_spark_ge A⟩

/-- Any `m × N` matrix with `m < N` has spark at most `m + 1` ([DonohoElad2003],
[FoucartRauhut2013]). -/
theorem matrixSpark_le_rows_add_one {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℝ) (hmN : m < N) :
    matrixSpark A ≤ ((m + 1 : ℕ) : ℕ∞) := by
  classical
  let B : Matrix (Fin m) (Fin (m + 1)) ℝ := Matrix.of fun i j => A i ⟨j.val, by omega⟩
  obtain ⟨u, hu0, hBu_eq⟩ := exists_nonzero_ker_of_lt B (Nat.lt_succ_self m)
  let v : Fin N → ℝ := fun j => if h : j.val < m + 1 then u ⟨j.val, h⟩ else 0
  have hv0 : v ≠ 0 := by
    intro hv
    apply hu0
    funext k
    have hk := congr_fun hv ⟨k.val, by omega⟩
    simpa only [v, k.isLt, ↓reduceDIte, Pi.zero_apply] using hk
  have hAv : A.mulVec v = 0 := by
    funext i
    have hBu := congr_fun hBu_eq i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hBu ⊢
    rw [← hBu]
    have hsub : ∑ j : Fin N, A i j * v j =
        ∑ j ∈ univ.filter (fun j : Fin N => j.val < m + 1), A i j * v j := by
      refine (sum_subset (subset_univ _) fun j _ hj => ?_).symm
      have hge : ¬ j.val < m + 1 := fun h => hj (mem_filter.2 ⟨mem_univ j, h⟩)
      simp only [v, hge, ↓reduceDIte, mul_zero]
    rw [hsub]
    refine sum_bij (fun j hj => ⟨j.val, (mem_filter.1 hj).2⟩) (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun k _ => ⟨⟨k.val, by omega⟩, mem_filter.2 ⟨mem_univ _, k.isLt⟩, Fin.ext rfl⟩)
      (fun j hj => ?_)
    have hlt : j.val < m + 1 := (mem_filter.1 hj).2
    simp only [B, Matrix.of_apply, v, hlt, ↓reduceDIte]
  have hsupp : (univ.filter fun j : Fin N => v j ≠ 0).card ≤ m + 1 := by
    have hsub : (univ.filter fun j : Fin N => v j ≠ 0) ⊆
        univ.filter (fun j : Fin N => j.val < m + 1) := by
      intro j hj
      by_contra hnot
      have hge : ¬ j.val < m + 1 := fun h => hnot (mem_filter.2 ⟨mem_univ j, h⟩)
      exact (mem_filter.1 hj).2 (by simp only [v, hge, ↓reduceDIte])
    exact (card_le_card hsub).trans (Fin.card_filter_val_lt_of_le (by omega)).le
  have hmem : (((univ.filter fun j : Fin N => v j ≠ 0).card : ℕ) : ℕ∞) ∈
      {k : ℕ∞ | ∃ w : Fin N → ℝ, w ≠ 0 ∧ A.mulVec w = 0 ∧
        (((univ.filter fun j : Fin N => w j ≠ 0).card : ℕ) : ℕ∞) = k} :=
    ⟨v, hv0, hAv, rfl⟩
  exact (sInf_le hmem).trans (Nat.cast_le.2 hsupp)

private theorem vandermonde_spark_ge {m N s : ℕ} (hsN : 2 * s ≤ N) (hm : 2 * s ≤ m) :
    ((2 * s + 1 : ℕ) : ℕ∞) ≤
      matrixSpark (Matrix.of fun (i : Fin m) (j : Fin N) => (j.val : ℝ) ^ i.val) := by
  classical
  let A : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun i j => (j.val : ℝ) ^ i.val
  refine le_sInf ?_
  rintro k ⟨v, hv0, hAv, rfl⟩
  norm_cast
  by_contra hlt
  push Not at hlt
  set supp : Finset (Fin N) := univ.filter fun j => v j ≠ 0
  have hcard : supp.card ≤ 2 * s := by omega
  obtain ⟨S, hsuppS, hScard⟩ :=
    exists_superset_card_eq hcard (by simpa only [card_univ, Fintype.card_fin] using hsN)
  let e : Fin (2 * s) ≃ S := (S.equivFin.trans (finCongr hScard)).symm
  let nodes : Fin (2 * s) → ℝ := fun k => ((e k).val.val : ℝ)
  let u : Fin (2 * s) → ℝ := fun k => v (e k).val
  let V : Matrix (Fin (2 * s)) (Fin (2 * s)) ℝ := (Matrix.vandermonde nodes).transpose
  have hVu : V.mulVec u = 0 := by
    funext i
    have hi := congr_fun hAv ⟨i.val, by omega⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      nodes, u, Pi.zero_apply]
    rw [← hi]
    have hsub : ∑ j : Fin N, (j.val : ℝ) ^ i.val * v j =
        ∑ j ∈ S, (j.val : ℝ) ^ i.val * v j := by
      refine (sum_subset (subset_univ S) fun j _ hj => ?_).symm
      have hvj : v j = 0 := by
        by_contra hne
        exact hj (hsuppS (mem_filter.2 ⟨mem_univ j, hne⟩))
      rw [hvj, mul_zero]
    rw [hsub, ← sum_attach S]
    exact Equiv.sum_comp e fun j : S => (j.val.val : ℝ) ^ i.val * v j.val
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    intro a b hab
    exact e.injective (Subtype.ext (Fin.ext (Nat.cast_injective hab)))
  have hu0 : u = 0 := by
    have hmul : V⁻¹.mulVec (V.mulVec u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.2 hdet),
        Matrix.one_mulVec]
    rw [← hmul, hVu, Matrix.mulVec_zero]
  apply hv0
  funext j
  by_cases hj : j ∈ S
  · have := congr_fun hu0 (e.symm ⟨j, hj⟩)
    simpa only [u, Equiv.apply_symm_apply, Pi.zero_apply] using this
  · by_contra hne
    exact hj (hsuppS (mem_filter.2 ⟨mem_univ j, hne⟩))

/-- **Exact non-adaptive `s`-sparse linear measurement threshold `m ≥ 2 * s`** (`2 * s ≤ N`;
[DonohoElad2003], [FoucartRauhut2013]). -/
theorem exists_matrix_sparse_decoder_iff {m N s : ℕ} (hsN : 2 * s ≤ N) :
    (∃ (A : Matrix (Fin m) (Fin N) ℝ) (Δ : (Fin m → ℝ) → (Fin N → ℝ)),
        ∀ x : Fin N → ℝ, IsSparse s x → Δ (A.mulVec x) = x) ↔
      2 * s ≤ m := by
  constructor
  · rintro ⟨A, Δ, hΔ⟩
    by_contra hlt
    have hmN : m < N := by omega
    have h3 : ((2 * s + 1 : ℕ) : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) :=
      ((exists_sparse_decoder_iff_spark A).1 ⟨Δ, hΔ⟩).trans (matrixSpark_le_rows_add_one A hmN)
    norm_cast at h3
    omega
  · intro hm
    exact ⟨Matrix.of fun i j => (j.val : ℝ) ^ i.val,
      (exists_sparse_decoder_iff_spark _).2 (vandermonde_spark_ge hsN hm)⟩

/-! ### 2. Adaptive Linear Measurement Protocols -/

/-- Depth-`m` adaptive real linear measurement protocol on `Fin N → ℝ`. -/
inductive AdaptiveLinearDecoder (N : ℕ) : ℕ → Type
  | done : (Fin N → ℝ) → AdaptiveLinearDecoder N 0
  | query {k : ℕ} : (Fin N → ℝ) → (ℝ → AdaptiveLinearDecoder N k) →
      AdaptiveLinearDecoder N (k + 1)

/-- Execution of an adaptive linear measurement protocol on `x : Fin N → ℝ`. -/
@[expose] noncomputable def AdaptiveLinearDecoder.eval {N : ℕ} :
    {m : ℕ} → AdaptiveLinearDecoder N m → (Fin N → ℝ) → (Fin N → ℝ)
  | 0, .done xHat, _ => xHat
  | _ + 1, .query q next, x => (next (∑ j : Fin N, q j * x j)).eval x

private def AdaptiveLinearDecoder.const {N : ℕ} (xHat : Fin N → ℝ) :
    (m : ℕ) → AdaptiveLinearDecoder N m
  | 0 => .done xHat
  | k + 1 => .query 0 fun _ => AdaptiveLinearDecoder.const xHat k

private theorem AdaptiveLinearDecoder.eval_const {N : ℕ} (xHat : Fin N → ℝ) (m : ℕ)
    (x : Fin N → ℝ) : (AdaptiveLinearDecoder.const xHat m).eval x = xHat := by
  induction m with
  | zero => rfl
  | succ k ih => exact ih

private theorem isSparse_single {N : ℕ} (j : Fin N) (c : ℝ) :
    IsSparse 1 (Pi.single j c) :=
  ⟨{j}, by simp, fun i hi => by simp [show i ≠ j by simpa using hi]⟩

private theorem adaptive_one_sparse_threshold_of_exists {m N : ℕ}
    (h : ∃ P : AdaptiveLinearDecoder N m,
      ∀ x : Fin N → ℝ, IsSparse 1 x → P.eval x = x) :
    N = 0 ∨ (N = 1 ∧ 1 ≤ m) ∨ 2 ≤ m := by
  classical
  rcases h with ⟨P, hP⟩
  by_contra hnot
  have hcases : (m = 0 ∧ 1 ≤ N) ∨ (m = 1 ∧ 2 ≤ N) := by omega
  rcases hcases with ⟨rfl, hN⟩ | ⟨rfl, hN⟩
  · cases P with
    | done xHat =>
      have h0 := hP 0 isSparse_zero
      have h1 := hP (Pi.single ⟨0, hN⟩ 1) (isSparse_single ⟨0, hN⟩ 1)
      have hne : (0 : Fin N → ℝ) ≠ Pi.single ⟨0, hN⟩ 1 := fun h => by
        have := congr_fun h ⟨0, hN⟩
        simp only [Pi.zero_apply, Pi.single_eq_same, zero_ne_one] at this
      exact hne (h0.symm.trans h1)
  · cases P with
    | query q next =>
      let j₀ : Fin N := ⟨0, by omega⟩
      let j₁ : Fin N := ⟨1, by omega⟩
      have hne : j₀ ≠ j₁ := fun h => by simp [j₀, j₁] at h
      have hsame (x₁ x₂ : Fin N → ℝ) (h1 : IsSparse 1 x₁) (h2 : IsSparse 1 x₂)
          (hdot : (∑ j : Fin N, q j * x₁ j) = ∑ j : Fin N, q j * x₂ j) : x₁ = x₂ := by
        have he1 := hP x₁ h1
        have he2 := hP x₂ h2
        simp only [AdaptiveLinearDecoder.eval] at he1 he2
        rw [hdot] at he1
        cases hnext : next (∑ j : Fin N, q j * x₂ j) with
        | done xHat =>
          rw [hnext] at he1 he2
          exact he1.symm.trans he2
      by_cases hq0 : q j₀ = 0
      · have heq := hsame (Pi.single j₀ 1) 0 (isSparse_single j₀ 1) isSparse_zero
          (by simp [Pi.single_apply, hq0])
        have := congr_fun heq j₀
        simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at this
      · by_cases hq1 : q j₁ = 0
        · have heq := hsame (Pi.single j₁ 1) 0 (isSparse_single j₁ 1) isSparse_zero
            (by simp [Pi.single_apply, hq1])
          have := congr_fun heq j₁
          simp only [Pi.single_eq_same, Pi.zero_apply, one_ne_zero] at this
        · have heq := hsame (Pi.single j₀ (q j₁)) (Pi.single j₁ (q j₀))
            (isSparse_single j₀ (q j₁)) (isSparse_single j₁ (q j₀))
            (by simp [Pi.single_apply, mul_comm])
          have := congr_fun heq j₀
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
          exact hq1 this

private theorem exists_adaptive_one_sparse_of_two_le {m N : ℕ} (hm : 2 ≤ m) :
    ∃ P : AdaptiveLinearDecoder N m,
      ∀ x : Fin N → ℝ, IsSparse 1 x → P.eval x = x := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  let P : AdaptiveLinearDecoder N (k + 2) :=
    .query (fun _ => 1) fun a =>
      .query (fun j => (j.val : ℝ)) fun b =>
        AdaptiveLinearDecoder.const (fun j => if b = (j.val : ℝ) * a then a else 0) k
  refine ⟨P, fun x ⟨S, hS, hx⟩ => ?_⟩
  simp only [P, AdaptiveLinearDecoder.eval, AdaptiveLinearDecoder.eval_const, one_mul]
  by_cases hEmpty : S = ∅
  · have hx0 : ∀ j : Fin N, x j = 0 := fun j => hx j (by simp [hEmpty])
    funext j
    simp only [hx0, sum_const_zero, mul_zero, ite_self]
  · obtain ⟨j₀, hj₀⟩ := ne_empty_iff_nonempty.1 hEmpty
    have hSj₀ : S = {j₀} := by
      have hcard1 : S.card = 1 := le_antisymm hS (card_pos.2 ⟨j₀, hj₀⟩)
      obtain ⟨j₁, hj₁⟩ := card_eq_one.1 hcard1
      have hmem : j₀ ∈ ({j₁} : Finset (Fin N)) := by rwa [← hj₁]
      rw [hj₁, mem_singleton.1 hmem]
    have hx_ne : ∀ j : Fin N, j ≠ j₀ → x j = 0 := fun j hj => hx j (by simp [hSj₀, hj])
    have hsum1 : ∑ j : Fin N, x j = x j₀ :=
      sum_eq_single j₀ (fun j _ hj => hx_ne j hj) (fun h => absurd (mem_univ j₀) h)
    have hsum2 : ∑ j : Fin N, (j.val : ℝ) * x j = (j₀.val : ℝ) * x j₀ :=
      sum_eq_single j₀ (fun j _ hj => by rw [hx_ne j hj, mul_zero])
        (fun h => absurd (mem_univ j₀) h)
    rw [hsum1, hsum2]
    funext j
    by_cases ha : x j₀ = 0
    · simp only [ha, mul_zero, ite_self]
      by_cases hj : j = j₀
      · rw [hj, ha]
      · exact (hx_ne j hj).symm
    · by_cases hj : j = j₀
      · subst hj
        simp only [↓reduceIte]
      · have hne_val : (j₀.val : ℝ) * x j₀ ≠ (j.val : ℝ) * x j₀ := by
          intro heq
          exact hj (Fin.ext (Nat.cast_injective (mul_right_cancel₀ ha heq)).symm)
        simp only [hne_val, ↓reduceIte, hx_ne j hj]

/-- **Exact adaptive `1`-sparse linear recovery threshold** (all `m, N : ℕ`). -/
theorem exists_adaptive_one_sparse_decoder_iff (m N : ℕ) :
    (∃ P : AdaptiveLinearDecoder N m,
        ∀ x : Fin N → ℝ, IsSparse 1 x → P.eval x = x) ↔
      N = 0 ∨ (N = 1 ∧ 1 ≤ m) ∨ 2 ≤ m := by
  refine ⟨adaptive_one_sparse_threshold_of_exists, ?_⟩
  rintro (rfl | ⟨rfl, hm⟩ | hm)
  · refine ⟨AdaptiveLinearDecoder.const 0 m, fun x _ => ?_⟩
    rw [AdaptiveLinearDecoder.eval_const]
    funext i
    exact i.elim0
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine ⟨.query (fun _ => 1) fun y => AdaptiveLinearDecoder.const (fun _ => y) k,
      fun x _ => ?_⟩
    simp only [AdaptiveLinearDecoder.eval, AdaptiveLinearDecoder.eval_const, one_mul,
      Fin.sum_univ_one]
    funext i
    rw [Fin.eq_zero i]
  · exact exists_adaptive_one_sparse_of_two_le hm

/-! ### 3. Universal `s`-Sparse Gilbert–Varshamov Packing in `B₁^N` -/

private theorem exists_hamming_packing {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (r : ℕ) :
    ∃ C : Finset (α → β),
      (∀ u ∈ C, ∀ v ∈ C, u ≠ v → r < hammingDist u v) ∧
      Fintype.card (α → β) ≤
        C.card * ∑ j ∈ range (r + 1), (Fintype.card α).choose j * (Fintype.card β - 1) ^ j := by
  obtain ⟨C, hCd, hCsize⟩ := Cslib.Code.exists_le_minDist_and_pow_le_card_mul_sum_choose
    (ι := α) (β := fun _ => β) (q := Fintype.card β) (fun _ => rfl) (Nat.succ_pos r)
  refine ⟨C, fun u hu v hv huv => ?_, by rwa [Fintype.card_fun]⟩
  have hle := Cslib.Code.le_minDist_iff.1 hCd u hu v hv huv
  exact Nat.lt_of_succ_le (Nat.cast_le.1 hle)

private theorem sum_choose_div_le_rpow {s r k : ℕ} (hk : 1 ≤ k) (hr : k * r ≤ s) :
    (∑ j ∈ range (r + 1), (s.choose j : ℝ)) ≤ (3 * (k : ℝ)) ^ ((s : ℝ) / k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr_le : (r : ℝ) ≤ (s : ℝ) / k := by
    rw [le_div_iff₀ hk_pos]
    cast_nlinarith
  have h1 := Cslib.sum_choose_le_exp_mul_pow s r k hk1
  exact h1.trans (by real_log [Real.exp_one_lt_three])

private theorem packing_sep_of_image {N s k : ℕ} {β : Type*} [DecidableEq β]
    (hk : 1 ≤ k) (C : Finset (Fin s → β)) (embed : (Fin s → β) → (Fin N → ℝ))
    (hCdist : ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (s - 1) / k < hammingDist u v)
    (c m : ℝ) (hc : 0 < c)
    (h_l1 : ∀ d : ℕ, s ≤ k * d → (1 / 4 : ℝ) ≤ m * (d : ℝ) * c)
    (h_l2 : ∀ d : ℕ, s ≤ k * d → 1 / (2 * (s : ℝ)) ≤ m * (d : ℝ) * c ^ 2)
    (hlb : ∀ w₁ w₂ : Fin s → β, ∀ f : ℝ → ℝ,
      (∀ t, 0 ≤ f t) → (∀ t, f (-t) = f t) →
      m * (hammingDist w₁ w₂ : ℝ) * f c ≤ ∑ j : Fin N, f ((embed w₁ - embed w₂) j)) :
    ∀ z₁ ∈ C.image embed, ∀ z₂ ∈ C.image embed, z₁ ≠ z₂ →
      (1 / 4 : ℝ) ≤ l1Norm (z₁ - z₂) ∧
        1 / Real.sqrt (2 * (s : ℝ)) ≤ l2Norm (z₁ - z₂) := by
  classical
  intro z₁ hz₁ z₂ hz₂ hne
  obtain ⟨w₁, hw₁, rfl⟩ := mem_image.1 hz₁
  obtain ⟨w₂, hw₂, rfl⟩ := mem_image.1 hz₂
  have hkd : s ≤ k * hammingDist w₁ w₂ := by
    have hdist := hCdist w₁ hw₁ w₂ hw₂ fun h => hne (congrArg embed h)
    have hdiv := Nat.div_add_mod (s - 1) k
    have hmod := Nat.mod_lt (s - 1) (by omega : 0 < k)
    have hmul : k * ((s - 1) / k + 1) ≤ k * hammingDist w₁ w₂ := Nat.mul_le_mul_left k hdist
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  constructor
  · have h1 := hlb w₁ w₂ (fun t => |t|) abs_nonneg abs_neg
    rw [abs_of_pos hc] at h1
    exact (h_l1 _ hkd).trans h1
  · have h1 := hlb w₁ w₂ (fun t => t ^ 2) sq_nonneg neg_sq
    have hsq := Real.sqrt_le_sqrt ((h_l2 _ hkd).trans h1)
    rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at hsq

private theorem gv_card_ge_rpow_half {s B c : ℕ} (hB12 : 12 ≤ B)
    (hCsize : Fintype.card (Fin s → Fin B) ≤
      c * ∑ j ∈ range ((s - 1) / 4 + 1),
        (Fintype.card (Fin s)).choose j * (Fintype.card (Fin B) - 1) ^ j) :
    (B : ℝ) ^ ((s : ℝ) / 2) ≤ (c : ℝ) := by
  set r : ℕ := (s - 1) / 4
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.2 (by omega)
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hCsize
  have hreal : (B : ℝ) ^ s ≤ (c : ℝ) *
      ∑ j ∈ range (r + 1), ((s.choose j : ℝ) * ((B - 1 : ℕ) : ℝ) ^ j) := by
    exact_mod_cast hCsize
  have hball : ∑ j ∈ range (r + 1), ((s.choose j : ℝ) * ((B - 1 : ℕ) : ℝ) ^ j) ≤
      (B : ℝ) ^ ((s : ℝ) / 2) := by
    have h1 : ∑ j ∈ range (r + 1), ((s.choose j : ℝ) * ((B - 1 : ℕ) : ℝ) ^ j) ≤
        (∑ j ∈ range (r + 1), (s.choose j : ℝ)) * (B : ℝ) ^ r := by
      rw [sum_mul]
      refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hjr : j ≤ r := Nat.lt_succ_iff.1 (mem_range.1 hj)
      have hB1 : ((B - 1 : ℕ) : ℝ) ≤ B := by exact_mod_cast Nat.sub_le B 1
      exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hB1 j).trans
        (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ B by omega)) hjr)
    have hsc : ∑ j ∈ range (r + 1), (s.choose j : ℝ) ≤ (3 * (4 : ℝ)) ^ ((s : ℝ) / 4) := by
      simpa only [Nat.cast_ofNat] using
        sum_choose_div_le_rpow (s := s) (r := r) (k := 4) (by omega) (by omega)
    have hr_le : (r : ℝ) ≤ (s : ℝ) / 4 := by
      have hr4 : 4 * r ≤ s := by omega
      cast_linarith
    exact h1.trans ((mul_le_mul_of_nonneg_right hsc (by positivity)).trans
      (by real_log [show (3 * (4 : ℝ)) ≤ B by cast_linarith]))
  have hmul : (B : ℝ) ^ s ≤ (c : ℝ) * (B : ℝ) ^ ((s : ℝ) / 2) :=
    hreal.trans (mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg _))
  have hc_pos : (0 : ℝ) < c :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hmul) (by positivity)
  real_log [hmul]

private noncomputable def blockEmbed (N s B : ℕ) (w : Fin s → Fin B) : Fin N → ℝ := fun j =>
  if h : j.val < s * B then
    if (w ⟨j.val / B, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩).val = j.val % B
    then 1 / (s : ℝ) else 0
  else 0

private theorem blockPt_idx {s B : ℕ} (hB_pos : 0 < B) (w : Fin s → Fin B) (i : Fin s) :
    i.val * B + (w i).val < s * B ∧
    (i.val * B + (w i).val) / B = i.val ∧
    (i.val * B + (w i).val) % B = (w i).val :=
  ⟨by
    have h1 := Nat.mul_le_mul_right B i.isLt
    have h2 := (w i).isLt
    nlinarith,
   by rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (w i).isLt, add_zero],
   by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (w i).isLt]⟩

private def blockPt {N s B : ℕ} (hB_pos : 0 < B) (hSB : s * B ≤ N)
    (w : Fin s → Fin B) (i : Fin s) : Fin N :=
  ⟨i.val * B + (w i).val, lt_of_lt_of_le (blockPt_idx hB_pos w i).1 hSB⟩

private theorem blockEmbed_apply_blockPt {N s B : ℕ} (hB_pos : 0 < B) (hSB : s * B ≤ N)
    (w w' : Fin s → Fin B) (i : Fin s) :
    blockEmbed N s B w (blockPt hB_pos hSB w' i) =
      if (w i).val = (w' i).val then 1 / (s : ℝ) else 0 := by
  obtain ⟨hidx, hdiv, hmod⟩ := blockPt_idx hB_pos w' i
  simp only [blockEmbed, blockPt, hidx, ↓reduceDIte, hdiv, hmod, Fin.eta]

private theorem blockPt_inj_left {N s B : ℕ} (hB_pos : 0 < B) (hSB : s * B ≤ N)
    (w₁ w₂ : Fin s → Fin B) (a b : Fin s)
    (hab : blockPt hB_pos hSB w₁ a = blockPt hB_pos hSB w₂ b) : a = b := by
  have hval : a.val * B + (w₁ a).val = b.val * B + (w₂ b).val := congrArg Fin.val hab
  exact Fin.ext (by rw [← (blockPt_idx hB_pos w₁ a).2.1, hval, (blockPt_idx hB_pos w₂ b).2.1])

private theorem blockEmbed_injective {N s B : ℕ} (hs : 1 ≤ s) (hB_pos : 0 < B) (hSB : s * B ≤ N) :
    Function.Injective (blockEmbed N s B) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  intro w₁ w₂ heq
  funext i
  have hval := congr_fun heq (blockPt hB_pos hSB w₁ i)
  rw [blockEmbed_apply_blockPt hB_pos hSB w₁ w₁ i, blockEmbed_apply_blockPt hB_pos hSB w₂ w₁ i,
    ite_eq_left rfl] at hval
  split_ifs at hval with h
  · exact Fin.ext h.symm
  · exact absurd hval (div_ne_zero one_ne_zero hs_pos.ne')

private theorem blockEmbed_eq_zero_of_not_mem {N s B : ℕ} (hB_pos : 0 < B) (hSB : s * B ≤ N)
    (w : Fin s → Fin B) (j : Fin N)
    (hj : j ∉ (univ : Finset (Fin s)).image (blockPt hB_pos hSB w)) :
    blockEmbed N s B w j = 0 := by
  by_cases hlt : j.val < s * B
  · have hne : (w ⟨j.val / B, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩).val ≠ j.val % B := by
      intro heq
      apply hj
      refine mem_image.2 ⟨⟨j.val / B, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
        mem_univ _, Fin.ext ?_⟩
      have hdm := Nat.div_add_mod j.val B
      change (j.val / B) * B +
        (w ⟨j.val / B, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩).val = j.val
      rw [heq]
      linarith
    simp only [blockEmbed, hlt, ↓reduceDIte, hne, ↓reduceIte]
  · simp only [blockEmbed, hlt, ↓reduceDIte]

private theorem blockEmbed_norms {N s B : ℕ} (hs : 1 ≤ s) (hB_pos : 0 < B) (hSB : s * B ≤ N)
    (w : Fin s → Fin B) :
    IsSparse s (blockEmbed N s B w) ∧
      l1Norm (blockEmbed N s B w) = 1 ∧
      l2Norm (blockEmbed N s B w) = 1 / Real.sqrt s := by
  classical
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hsum (f : ℝ → ℝ) (hf0 : f 0 = 0) :
      ∑ j : Fin N, f (blockEmbed N s B w j) = (s : ℝ) * f (1 / (s : ℝ)) := by
    have hsupp : ∑ j : Fin N, f (blockEmbed N s B w j) =
        ∑ j ∈ (univ : Finset (Fin s)).image (blockPt hB_pos hSB w), f (blockEmbed N s B w j) :=
      (sum_subset (subset_univ _) fun j _ hj => by
        rw [blockEmbed_eq_zero_of_not_mem hB_pos hSB w j hj, hf0]).symm
    rw [hsupp, sum_image (fun a _ b _ h => blockPt_inj_left hB_pos hSB w w a b h)]
    simp only [blockEmbed_apply_blockPt hB_pos hSB w w, ↓reduceIte, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  refine ⟨⟨(univ : Finset (Fin s)).image (blockPt hB_pos hSB w), card_image_le.trans (by simp),
    fun j hj => blockEmbed_eq_zero_of_not_mem hB_pos hSB w j hj⟩, ?_, ?_⟩
  · rw [l1Norm, hsum (fun t => |t|) abs_zero, abs_of_pos (by positivity),
      mul_one_div_cancel hs_pos.ne']
  · rw [l2Norm, l2NormSq, hsum (fun t => t ^ 2) (zero_pow two_ne_zero),
      one_div, inv_pow, ← div_eq_mul_inv, show (s : ℝ) / (s : ℝ) ^ 2 = 1 / s by field_simp,
      Real.sqrt_div zero_le_one, Real.sqrt_one]

private theorem block_embed_sep {N s B : ℕ} (hB_pos : 0 < B) (hSB : s * B ≤ N)
    (w₁ w₂ : Fin s → Fin B) (f : ℝ → ℝ) (hf_nn : ∀ t, 0 ≤ f t) (hf_neg : ∀ t, f (-t) = f t) :
    2 * (hammingDist w₁ w₂ : ℝ) * f (1 / (s : ℝ)) ≤
      ∑ j : Fin N, f ((blockEmbed N s B w₁ - blockEmbed N s B w₂) j) := by
  classical
  let D : Finset (Fin s) := univ.filter fun i => w₁ i ≠ w₂ i
  have hD_card : D.card = hammingDist w₁ w₂ := rfl
  have hdisj : Disjoint (D.image (blockPt hB_pos hSB w₁)) (D.image (blockPt hB_pos hSB w₂)) := by
    rw [disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨a, _, rfl⟩ := mem_image.1 hj₁
    obtain ⟨b, hb, hab⟩ := mem_image.1 hj₂
    have hab_eq : b = a := blockPt_inj_left hB_pos hSB w₂ w₁ b a hab
    subst hab_eq
    have hval : b.val * B + (w₂ b).val = b.val * B + (w₁ b).val := congrArg Fin.val hab
    exact (mem_filter.1 hb).2 (Fin.ext (by omega))
  have hle : ∑ j ∈ D.image (blockPt hB_pos hSB w₁) ∪ D.image (blockPt hB_pos hSB w₂),
        f ((blockEmbed N s B w₁ - blockEmbed N s B w₂) j) ≤
      ∑ j : Fin N, f ((blockEmbed N s B w₁ - blockEmbed N s B w₂) j) :=
    sum_le_univ_sum_of_nonneg fun j => hf_nn _
  rw [sum_union hdisj,
    sum_image (fun a _ b _ h => blockPt_inj_left hB_pos hSB w₁ w₁ a b h),
    sum_image (fun a _ b _ h => blockPt_inj_left hB_pos hSB w₂ w₂ a b h)] at hle
  have ht1 (i : Fin s) (hi : i ∈ D) :
      f ((blockEmbed N s B w₁ - blockEmbed N s B w₂) (blockPt hB_pos hSB w₁ i)) =
        f (1 / (s : ℝ)) := by
    have hne_i : (w₂ i).val ≠ (w₁ i).val := fun h => (mem_filter.1 hi).2 (Fin.ext h.symm)
    simp only [Pi.sub_apply, blockEmbed_apply_blockPt hB_pos hSB w₁ w₁ i,
      blockEmbed_apply_blockPt hB_pos hSB w₂ w₁ i, ↓reduceIte, hne_i, sub_zero]
  have ht2 (i : Fin s) (hi : i ∈ D) :
      f ((blockEmbed N s B w₁ - blockEmbed N s B w₂) (blockPt hB_pos hSB w₂ i)) =
        f (1 / (s : ℝ)) := by
    have hne_i : (w₁ i).val ≠ (w₂ i).val := fun h => (mem_filter.1 hi).2 (Fin.ext h)
    simp only [Pi.sub_apply, blockEmbed_apply_blockPt hB_pos hSB w₁ w₂ i,
      blockEmbed_apply_blockPt hB_pos hSB w₂ w₂ i, ↓reduceIte, hne_i, zero_sub, hf_neg]
  have hs1_eq : ∑ i ∈ D,
      f ((blockEmbed N s B w₁ - blockEmbed N s B w₂) (blockPt hB_pos hSB w₁ i)) =
        (hammingDist w₁ w₂ : ℝ) * f (1 / (s : ℝ)) := by
    rw [sum_congr rfl ht1, sum_const, nsmul_eq_mul, hD_card]
  have hs2_eq : ∑ i ∈ D,
      f ((blockEmbed N s B w₁ - blockEmbed N s B w₂) (blockPt hB_pos hSB w₂ i)) =
        (hammingDist w₁ w₂ : ℝ) * f (1 / (s : ℝ)) := by
    rw [sum_congr rfl ht2, sum_const, nsmul_eq_mul, hD_card]
  rw [hs1_eq, hs2_eq] at hle
  linarith

private theorem exists_sparse_l1_packing_large {N s : ℕ} (hs : 1 ≤ s) (hbig : 12 * s ≤ N) :
    ∃ P : Finset (Fin N → ℝ),
      2 ≤ P.card ∧
      (1 + (N : ℝ) / (2 * s)) ^ ((s : ℝ) / 8) ≤ (P.card : ℝ) ∧
      (∀ z ∈ P, IsSparse s z ∧ l1Norm z = 1 ∧ l2Norm z = 1 / Real.sqrt s) ∧
      ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
        (1 / 4 : ℝ) ≤ l1Norm (z₁ - z₂) ∧
          1 / Real.sqrt (2 * (s : ℝ)) ≤ l2Norm (z₁ - z₂) := by
  classical
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  set B : ℕ := N / s
  have hB12 : 12 ≤ B := by
    have := Nat.div_le_div_right (c := s) hbig
    rwa [Nat.mul_div_cancel _ (by omega)] at this
  have hB_pos : 0 < B := by omega
  have hSB : s * B ≤ N := by
    rw [mul_comm]
    exact Nat.div_mul_le_self N s
  obtain ⟨C, hCdist, hCsize⟩ := exists_hamming_packing (α := Fin s) (β := Fin B) ((s - 1) / 4)
  have hembed_inj := blockEmbed_injective (N := N) hs hB_pos hSB
  have hCcard_ge : (B : ℝ) ^ ((s : ℝ) / 2) ≤ (C.card : ℝ) := gv_card_ge_rpow_half hB12 hCsize
  refine ⟨C.image (blockEmbed N s B), ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective C hembed_inj]
    have h2 : (2 : ℝ) ≤ (C.card : ℝ) := by
      have hC_pos : (0 : ℝ) < C.card := lt_of_lt_of_le (by positivity) hCcard_ge
      real_log [hCcard_ge, show (4 : ℝ) ≤ B by cast_linarith, show (1 : ℝ) ≤ s by cast_linarith]
    exact_mod_cast h2
  · rw [card_image_of_injective C hembed_inj]
    have hbase : 1 + (N : ℝ) / (2 * s) ≤ B := by
      have hNlt : N < (B + 1) * s := by
        have hdm := Nat.div_add_mod N s
        have hml := Nat.mod_lt N (by omega : 0 < s)
        have hBdef : B = N / s := rfl
        nlinarith
      have hdiv : (N : ℝ) / (2 * s) ≤ ((B : ℝ) + 1) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        cast_nlinarith
      cast_linarith
    have hC_pos : (0 : ℝ) < C.card := lt_of_lt_of_le (by positivity) hCcard_ge
    real_log [hbase, hCcard_ge, show (1 : ℝ) ≤ B by cast_linarith]
  · intro z hz
    obtain ⟨w, _, rfl⟩ := mem_image.1 hz
    exact blockEmbed_norms hs hB_pos hSB w
  · refine packing_sep_of_image (k := 4) (by omega) C (blockEmbed N s B) hCdist
      (1 / (s : ℝ)) 2 (by positivity)
      (fun d hd => by
        rw [mul_one_div, le_div_iff₀ hs_pos]
        cast_linarith)
      (fun d hd => by
        rw [div_pow, one_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        cast_nlinarith)
      (block_embed_sep hB_pos hSB)

private theorem gv_card_bool_ge_seven_pow {s c : ℕ}
    (hCsize : Fintype.card (Fin s → Bool) ≤
      c * ∑ j ∈ range ((s - 1) / 8 + 1),
        (Fintype.card (Fin s)).choose j * (Fintype.card Bool - 1) ^ j) :
    (7 : ℝ) ^ ((s : ℝ) / 8) ≤ (c : ℝ) := by
  set r : ℕ := (s - 1) / 8
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hCsize
  simp only [show (2 - 1 : ℕ) = 1 from rfl, one_pow, mul_one] at hCsize
  have hreal : (2 : ℝ) ^ s ≤ (c : ℝ) * ∑ j ∈ range (r + 1), (s.choose j : ℝ) := by
    exact_mod_cast hCsize
  have hball : ∑ j ∈ range (r + 1), (s.choose j : ℝ) ≤ (24 : ℝ) ^ ((s : ℝ) / 8) := by
    simpa only [Nat.cast_ofNat, show (3 : ℝ) * 8 = 24 by norm_num] using
      sum_choose_div_le_rpow (s := s) (r := r) (k := 8) (by omega) (by omega)
  have h256 : (7 : ℝ) ^ ((s : ℝ) / 8) * (24 : ℝ) ^ ((s : ℝ) / 8) ≤ (2 : ℝ) ^ s := by
    real_log [show (7 : ℝ) * 24 ≤ 2 ^ 8 by norm_num]
  have hmul : (7 : ℝ) ^ ((s : ℝ) / 8) * (24 : ℝ) ^ ((s : ℝ) / 8) ≤
      (c : ℝ) * (24 : ℝ) ^ ((s : ℝ) / 8) :=
    h256.trans (hreal.trans (mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg _)))
  exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos (by norm_num) _)

private noncomputable def signEmbed (N s : ℕ) (b : Fin s → Bool) : Fin N → ℝ := fun j =>
  if h : j.val < s then (if b ⟨j.val, h⟩ then 1 / (s : ℝ) else -(1 / (s : ℝ))) else 0

private theorem signEmbed_injective {N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N) :
    Function.Injective (signEmbed N s) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  intro b₁ b₂ heq
  funext i
  have hi := congr_fun heq ⟨i.val, lt_of_lt_of_le i.isLt hsN⟩
  simp only [signEmbed, i.isLt, ↓reduceDIte, Fin.eta] at hi
  cases hb1 : b₁ i <;> cases hb2 : b₂ i <;>
    simp only [hb1, hb2, Bool.false_eq_true, ↓reduceIte] at hi
  · rfl
  · exfalso
    linarith [show (0 : ℝ) < 1 / (s : ℝ) by positivity]
  · exfalso
    linarith [show (0 : ℝ) < 1 / (s : ℝ) by positivity]
  · rfl

private theorem signEmbed_norms {N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N) (b : Fin s → Bool) :
    IsSparse s (signEmbed N s b) ∧
      l1Norm (signEmbed N s b) = 1 ∧
      l2Norm (signEmbed N s b) = 1 / Real.sqrt s := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hcard_init : (univ.filter fun j : Fin N => j.val < s).card = s :=
    Fin.card_filter_val_lt_of_le hsN
  have hsum_init (f : ℝ → ℝ) (hf0 : f 0 = 0) (hf_pm : f (-(1 / (s : ℝ))) = f (1 / (s : ℝ))) :
      ∑ j : Fin N, f (signEmbed N s b j) = (s : ℝ) * f (1 / (s : ℝ)) := by
    have hsub : ∑ j : Fin N, f (signEmbed N s b j) =
        ∑ j ∈ univ.filter (fun j : Fin N => j.val < s), f (signEmbed N s b j) :=
      (sum_subset (subset_univ _) fun j _ hj => by
        have hge : ¬ j.val < s := fun h => hj (mem_filter.2 ⟨mem_univ j, h⟩)
        simp only [signEmbed, hge, ↓reduceDIte, hf0]).symm
    rw [hsub, sum_congr rfl fun j hj => by
      have hlt := (mem_filter.1 hj).2
      simp only [signEmbed, hlt, ↓reduceDIte]
      split_ifs
      · rfl
      · exact hf_pm]
    rw [sum_const, nsmul_eq_mul, hcard_init]
  refine ⟨⟨univ.filter fun j : Fin N => j.val < s, hcard_init.le, fun j hj => by
    have hge : ¬ j.val < s := fun h => hj (mem_filter.2 ⟨mem_univ j, h⟩)
    simp only [signEmbed, hge, ↓reduceDIte]⟩, ?_, ?_⟩
  · rw [l1Norm, hsum_init (fun t => |t|) abs_zero (abs_neg _), abs_of_pos (by positivity),
      mul_one_div_cancel hs_pos.ne']
  · rw [l2Norm, l2NormSq, hsum_init (fun t => t ^ 2) (zero_pow two_ne_zero) (neg_sq _),
      show (s : ℝ) * (1 / (s : ℝ)) ^ 2 = 1 / s by field_simp,
      Real.sqrt_div zero_le_one, Real.sqrt_one]

private theorem signEmbed_sep {N s : ℕ} (hsN : s ≤ N)
    (b₁ b₂ : Fin s → Bool) (f : ℝ → ℝ) (hf_nn : ∀ t, 0 ≤ f t) (hf_neg : ∀ t, f (-t) = f t) :
    1 * (hammingDist b₁ b₂ : ℝ) * f (2 / (s : ℝ)) ≤
      ∑ j : Fin N, f ((signEmbed N s b₁ - signEmbed N s b₂) j) := by
  classical
  rw [one_mul]
  let D : Finset (Fin s) := univ.filter fun i => b₁ i ≠ b₂ i
  let g : Fin s → Fin N := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hsN⟩
  have hle : ∑ j ∈ D.image g, f ((signEmbed N s b₁ - signEmbed N s b₂) j) ≤
      ∑ j : Fin N, f ((signEmbed N s b₁ - signEmbed N s b₂) j) :=
    sum_le_univ_sum_of_nonneg fun j => hf_nn _
  rw [sum_image (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))] at hle
  have hterm (i : Fin s) (hi : i ∈ D) :
      f ((signEmbed N s b₁ - signEmbed N s b₂) (g i)) = f (2 / (s : ℝ)) := by
    have hne_i : b₁ i ≠ b₂ i := (mem_filter.1 hi).2
    simp only [Pi.sub_apply, signEmbed, g, i.isLt, ↓reduceDIte, Fin.eta]
    cases hb1 : b₁ i <;> cases hb2 : b₂ i <;> simp only [hb1, hb2] at hne_i ⊢
    · exact absurd rfl hne_i
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show -(1 / (s : ℝ)) - 1 / (s : ℝ) = -(2 / (s : ℝ)) by ring, hf_neg]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show 1 / (s : ℝ) - -(1 / (s : ℝ)) = 2 / (s : ℝ) by ring]
    · exact absurd rfl hne_i
  rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul] at hle
  exact hle

private theorem exists_sparse_l1_packing_small {N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N)
    (hsmall : N < 12 * s) :
    ∃ P : Finset (Fin N → ℝ),
      2 ≤ P.card ∧
      (1 + (N : ℝ) / (2 * s)) ^ ((s : ℝ) / 8) ≤ (P.card : ℝ) ∧
      (∀ z ∈ P, IsSparse s z ∧ l1Norm z = 1 ∧ l2Norm z = 1 / Real.sqrt s) ∧
      ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
        (1 / 4 : ℝ) ≤ l1Norm (z₁ - z₂) ∧
          1 / Real.sqrt (2 * (s : ℝ)) ≤ l2Norm (z₁ - z₂) := by
  classical
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  set r : ℕ := (s - 1) / 8
  obtain ⟨C, hCdist, hCsize⟩ := exists_hamming_packing (α := Fin s) (β := Bool) r
  have hembed_inj := signEmbed_injective hs hsN
  have hCcard_ge : (7 : ℝ) ^ ((s : ℝ) / 8) ≤ (C.card : ℝ) := gv_card_bool_ge_seven_pow hCsize
  refine ⟨C.image (signEmbed N s), ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injective C hembed_inj]
    by_cases hs8 : s ≤ 8
    · have hr0 : r = 0 := by omega
      rw [hr0, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at hCsize
      simp only [Nat.zero_add, range_one, sum_singleton, Nat.choose_zero_right, pow_zero,
        mul_one] at hCsize
      have h2s : 2 ≤ 2 ^ s :=
        (show 2 = 2 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) hs)
      omega
    · have h7 : (2 : ℝ) ≤ (C.card : ℝ) := by
        have hC_pos : (0 : ℝ) < C.card := lt_of_lt_of_le (by positivity) hCcard_ge
        real_log [hCcard_ge, show (8 : ℝ) ≤ s by exact_mod_cast (by omega : 8 ≤ s),
          show (2 : ℝ) ≤ 7 by norm_num]
      exact_mod_cast h7
  · rw [card_image_of_injective C hembed_inj]
    have hbase : 1 + (N : ℝ) / (2 * s) ≤ 7 := by
      have hdiv : (N : ℝ) / (2 * s) ≤ 6 := by
        rw [div_le_iff₀ (by positivity)]
        cast_linarith
      linarith
    exact (Real.rpow_le_rpow (by positivity) hbase (by positivity)).trans hCcard_ge
  · intro z hz
    obtain ⟨b, _, rfl⟩ := mem_image.1 hz
    exact signEmbed_norms hs hsN b
  · refine packing_sep_of_image (k := 8) (by omega) C (signEmbed N s) hCdist
      (2 / (s : ℝ)) 1 (by positivity)
      (fun d hd => by
        rw [one_mul, mul_div_assoc', le_div_iff₀ hs_pos]
        cast_linarith)
      (fun d hd => by
        rw [one_mul, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        cast_nlinarith)
      (signEmbed_sep hsN)

/-- **Universal `s`-sparse Gilbert–Varshamov packing in `B₁^N`** (`1 ≤ s ≤ N`; [Gilbert1952],
[Varshamov1957], [FoucartPajorRauhutUllrich2010]). -/
theorem exists_sparse_l1_packing {N s : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N) :
    ∃ P : Finset (Fin N → ℝ),
      2 ≤ P.card ∧
      (1 + (N : ℝ) / (2 * s)) ^ ((s : ℝ) / 8) ≤ (P.card : ℝ) ∧
      (∀ z ∈ P, IsSparse s z ∧ l1Norm z = 1 ∧ l2Norm z = 1 / Real.sqrt s) ∧
      ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
        (1 / 4 : ℝ) ≤ l1Norm (z₁ - z₂) ∧
          1 / Real.sqrt (2 * (s : ℝ)) ≤ l2Norm (z₁ - z₂) := by
  by_cases hbig : 12 * s ≤ N
  · exact exists_sparse_l1_packing_large hs hbig
  · exact exists_sparse_l1_packing_small hs hsN (not_le.1 hbig)

/-! ### 4. Haar-Volume Packing, Instance-Optimal Lower Bound, and Gelfand Width -/

private theorem norm_sum_smul_le {N d : ℕ} (f : (Fin N → ℝ) → ℝ)
    (hf0 : f 0 = 0) (hf_add : ∀ x y, f (x + y) ≤ f x + f y)
    (hf_smul : ∀ c x, f (c • x) = |c| * f x) (c : Fin d → ℝ) (w : Fin d → Fin N → ℝ) :
    f (∑ k : Fin d, c k • w k) ≤ ∑ k : Fin d, |c k| * f (w k) := by
  induction (univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simpa only [sum_empty] using hf0.le
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hf_add _ _).trans (add_le_add (by rw [hf_smul]) ih)

private theorem sum_abs_mul_le_of_mem_box {d : ℕ} {r₀ : ℝ} {c : Fin d → ℝ}
    (hc : c ∈ Set.pi Set.univ fun _ : Fin d => Set.Icc (-r₀) r₀)
    (g : Fin d → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∑ k : Fin d, |c k| * g k ≤ r₀ * ∑ k : Fin d, g k := by
  rw [mul_sum]
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hg k)
  have hck := hc k (Set.mem_univ k)
  exact abs_le.2 ⟨hck.1, hck.2⟩

open MeasureTheory in
private theorem haar_volume_image_ball_pos {N d s : ℕ} (hs : 1 ≤ s)
    (φ : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hsurj : Function.Surjective φ) :
    0 < volume (φ '' {u | l1Norm u ≤ 1 ∧ l2Norm u ≤ 1 / Real.sqrt s}) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  choose w hw using fun k : Fin d => hsurj (Pi.single k 1)
  let M : ℝ := 1 + ∑ k : Fin d, (l1Norm (w k) + Real.sqrt s * l2Norm (w k))
  have hM_pos : 0 < M := by
    have hnn : 0 ≤ ∑ k : Fin d, (l1Norm (w k) + Real.sqrt s * l2Norm (w k)) :=
      sum_nonneg fun k _ => add_nonneg (l1Norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _))
    linarith
  let r₀ : ℝ := 1 / M
  have hr₀_pos : 0 < r₀ := by positivity
  have hbox : Set.pi Set.univ (fun _ : Fin d => Set.Icc (-r₀) r₀) ⊆
      φ '' {u | l1Norm u ≤ 1 ∧ l2Norm u ≤ 1 / Real.sqrt s} := by
    intro c hc
    refine ⟨∑ k : Fin d, c k • w k, ⟨?_, ?_⟩, ?_⟩
    · have hle := (norm_sum_smul_le l1Norm (by simp [l1Norm]) l1Norm_add_le l1Norm_smul c w).trans
        (sum_abs_mul_le_of_mem_box hc (fun k => l1Norm (w k)) fun k => l1Norm_nonneg _)
      have hsum_le : ∑ k : Fin d, l1Norm (w k) ≤ M := by
        have h2 : ∑ k : Fin d, l1Norm (w k) ≤
            ∑ k : Fin d, (l1Norm (w k) + Real.sqrt s * l2Norm (w k)) :=
          sum_le_sum fun k _ => le_add_of_nonneg_right
            (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _))
        linarith
      calc l1Norm (∑ k : Fin d, c k • w k) ≤ r₀ * ∑ k : Fin d, l1Norm (w k) := hle
        _ ≤ r₀ * M := mul_le_mul_of_nonneg_left hsum_le hr₀_pos.le
        _ = 1 := one_div_mul_cancel hM_pos.ne'
    · have hle := (norm_sum_smul_le l2Norm (by simp [l2Norm, l2NormSq]) l2Norm_add_le l2Norm_smul c
        w).trans (sum_abs_mul_le_of_mem_box hc (fun k => l2Norm (w k)) fun k => l2Norm_nonneg _)
      have hsq : Real.sqrt s * ∑ k : Fin d, l2Norm (w k) ≤ M := by
        rw [mul_sum]
        have h2 : ∑ k : Fin d, Real.sqrt s * l2Norm (w k) ≤
            ∑ k : Fin d, (l1Norm (w k) + Real.sqrt s * l2Norm (w k)) :=
          sum_le_sum fun k _ => le_add_of_nonneg_left (l1Norm_nonneg _)
        linarith
      refine hle.trans ?_
      rw [le_div_iff₀ (Real.sqrt_pos.2 hs_pos), mul_comm, ← mul_assoc, mul_comm (Real.sqrt s),
        mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsq hr₀_pos.le).trans_eq (one_div_mul_cancel hM_pos.ne')
    · rw [map_sum]
      funext j
      simp only [map_smul, hw, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq, ite_eq_left (mem_univ j)]
  have hbox_pos : 0 < volume (Set.pi Set.univ (fun _ : Fin d => Set.Icc (-r₀) r₀)) := by
    rw [MeasureTheory.volume_pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add]
    rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro _ _
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  exact lt_of_lt_of_le hbox_pos (measure_mono hbox)

private theorem isCompact_l1_l2_ball_image {N d s : ℕ}
    (φ : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    IsCompact (φ '' {u : Fin N → ℝ | l1Norm u ≤ 1 ∧ l2Norm u ≤ 1 / Real.sqrt s}) := by
  have hclosed : IsClosed {u : Fin N → ℝ | l1Norm u ≤ 1 ∧ l2Norm u ≤ 1 / Real.sqrt s} := by
    have hc1 : Continuous (fun u : Fin N → ℝ => l1Norm u) := by
      unfold l1Norm
      fun_prop
    have hc2 : Continuous (fun u : Fin N → ℝ => l2Norm u) := by
      unfold l2Norm l2NormSq
      fun_prop
    exact (isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const)
  have hsub : {u : Fin N → ℝ | l1Norm u ≤ 1 ∧ l2Norm u ≤ 1 / Real.sqrt s} ⊆
      Metric.closedBall (0 : Fin N → ℝ) 1 := fun u hu => by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun j => (single_le_sum (fun _ _ => abs_nonneg _) (mem_univ j)).trans hu.1
  exact ((isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset hclosed hsub).image
    φ.continuous_of_finiteDimensional

open scoped Pointwise in
private theorem translate_ball_subset_dilate {N d s : ℕ}
    (φ : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ)) {z : Fin N → ℝ}
    (hz : l1Norm z ≤ 1 ∧ l2Norm z ≤ 1 / Real.sqrt s) {ε : ℝ} (hε : 0 < ε) :
    let K := φ '' {u : Fin N → ℝ | l1Norm u ≤ 1 ∧ l2Norm u ≤ 1 / Real.sqrt s}
    (φ z) +ᵥ (ε • K) ⊆ (1 + ε) • K := by
  intro K y hy
  rcases hy with ⟨w, ⟨v, ⟨u, huB, rfl⟩, rfl⟩, rfl⟩
  have h1e_pos : 0 < 1 + ε := by linarith
  refine ⟨φ ((1 + ε)⁻¹ • (z + ε • u)), ⟨(1 + ε)⁻¹ • (z + ε • u), ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · rw [l1Norm_smul, abs_of_pos (inv_pos.2 h1e_pos), inv_mul_le_iff₀ h1e_pos, mul_one]
    refine (l1Norm_add_le z (ε • u)).trans ?_
    rw [l1Norm_smul, abs_of_pos hε]
    nlinarith [hz.1, huB.1]
  · rw [l2Norm_smul, abs_of_pos (inv_pos.2 h1e_pos), inv_mul_le_iff₀ h1e_pos]
    refine (l2Norm_add_le z (ε • u)).trans ?_
    rw [l2Norm_smul, abs_of_pos hε]
    nlinarith [hz.2, huB.2]
  · simp only [map_smul, map_add, smul_smul, mul_inv_cancel₀ h1e_pos.ne', one_smul, vadd_eq_add]

open scoped Pointwise in
private theorem measurableSet_vadd_smul_of_isCompact {d : ℕ} {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (a : Fin d → ℝ) (ε : ℝ) : MeasurableSet (a +ᵥ (ε • K)) := by
  have heq : a +ᵥ (ε • K) = (fun y => a + ε • y) '' K := by
    ext y
    simp only [Set.mem_vadd_set, Set.mem_smul_set, Set.mem_image, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨ε • w, ⟨w, hw, rfl⟩, rfl⟩
  exact (heq ▸ hK.image (by fun_prop)).measurableSet

open MeasureTheory in
open scoped Pointwise in
/-- Shared Haar-volume packing bound inside `LinearMap.range A.mulVecLin`: if the translates
`A (z + ε • B)` are pairwise disjoint for `z ∈ P ⊆ B` (`B = B₁^N ∩ (1/√s) B₂^N`), then
`P.card ≤ (1 + 1 / ε) ^ m`. -/
private theorem haar_volume_packing_card_le {m N s : ℕ} (hs : 1 ≤ s)
    (A : Matrix (Fin m) (Fin N) ℝ) (P : Finset (Fin N → ℝ))
    (hP2 : 2 ≤ P.card)
    (hP_in : ∀ z ∈ P, l1Norm z ≤ 1 ∧ l2Norm z ≤ 1 / Real.sqrt s)
    {ε : ℝ} (hε : 0 < ε)
    (hdisj : ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
      ∀ u₁ u₂ : Fin N → ℝ,
        l1Norm u₁ ≤ 1 → l2Norm u₁ ≤ 1 / Real.sqrt s →
        l1Norm u₂ ≤ 1 → l2Norm u₂ ≤ 1 / Real.sqrt s →
        A.mulVec (z₁ + ε • u₁) ≠ A.mulVec (z₂ + ε • u₂)) :
    (P.card : ℝ) ≤ (1 + 1 / ε) ^ m := by
  classical
  let V : Submodule ℝ (Fin m → ℝ) := LinearMap.range A.mulVecLin
  set d : ℕ := Module.finrank ℝ V
  have hd_le : d ≤ m := by
    have hle := Submodule.finrank_le V
    rwa [Module.finrank_fin_fun ℝ] at hle
  have h1_eps : 1 ≤ 1 + 1 / ε := by linarith [show (0 : ℝ) < 1 / ε by positivity]
  by_cases hd0 : d = 0
  · exfalso
    have hVbot : V = ⊥ := Submodule.finrank_eq_zero.1 hd0
    obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := one_lt_card.1 (by omega : 1 < P.card)
    have h0 (z : Fin N → ℝ) : A.mulVec z = 0 := by
      have hmem : A.mulVec z ∈ V := ⟨z, rfl⟩
      rwa [hVbot, Submodule.mem_bot] at hmem
    exact hdisj z₁ hz₁ z₂ hz₂ hne 0 0
      (by simp [l1Norm]) (by simp [l2Norm, l2NormSq])
      (by simp [l1Norm]) (by simp [l2Norm, l2NormSq]) (by rw [h0, h0])
  · let e : V ≃ₗ[ℝ] (Fin d → ℝ) := (Module.finBasis ℝ V).equivFun
    let φ : (Fin N → ℝ) →ₗ[ℝ] (Fin d → ℝ) := e.toLinearMap.comp A.mulVecLin.rangeRestrict
    have hφ_eq (x y : Fin N → ℝ) : φ x = φ y ↔ A.mulVec x = A.mulVec y := by
      simp only [φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        EmbeddingLike.apply_eq_iff_eq, Subtype.ext_iff, LinearMap.codRestrict_apply,
        Matrix.mulVecLin_apply]
    let K : Set (Fin d → ℝ) := φ '' {u | l1Norm u ≤ 1 ∧ l2Norm u ≤ 1 / Real.sqrt s}
    have hK_compact : IsCompact K := isCompact_l1_l2_ball_image φ
    have hK_pos : 0 < volume K :=
      haar_volume_image_ball_pos hs φ (e.surjective.comp A.mulVecLin.surjective_rangeRestrict)
    let T : (Fin N → ℝ) → Set (Fin d → ℝ) := fun z => (φ z) +ᵥ (ε • K)
    have hT_disj : Set.Pairwise (P : Set (Fin N → ℝ)) fun z₁ z₂ => Disjoint (T z₁) (T z₂) := by
      intro z₁ hz₁ z₂ hz₂ hne
      rw [Set.disjoint_left]
      rintro y ⟨_, ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩, rfl⟩ ⟨_, ⟨_, ⟨u₂, hu₂, rfl⟩, rfl⟩, heq⟩
      have hφeq : φ (z₁ + ε • u₁) = φ (z₂ + ε • u₂) := by
        simpa only [map_add, map_smul, vadd_eq_add] using heq.symm
      exact hdisj z₁ hz₁ z₂ hz₂ hne u₁ u₂ hu₁.1 hu₁.2 hu₂.1 hu₂.2 ((hφ_eq _ _).1 hφeq)
    have hT_meas : ∀ z ∈ P, MeasurableSet (T z) := fun z _ =>
      measurableSet_vadd_smul_of_isCompact hK_compact (φ z) ε
    have hT_vol (z : Fin N → ℝ) : volume (T z) = ENNReal.ofReal (ε ^ d) * volume K := by
      rw [show T z = (φ z) +ᵥ (ε • K) from rfl, measure_vadd,
        Measure.addHaar_smul_of_nonneg volume hε.le K, Module.finrank_fin_fun ℝ]
    have hsum_le : ∑ z ∈ P, volume (T z) ≤ volume ((1 + ε) • K) := by
      rw [← measure_biUnion_finset hT_disj hT_meas]
      exact measure_mono (Set.iUnion₂_subset fun z hz => translate_ball_subset_dilate φ (hP_in z hz)
        hε)
    simp only [hT_vol, sum_const, nsmul_eq_mul, Measure.addHaar_smul_of_nonneg volume
      (by linarith : (0 : ℝ) ≤ 1 + ε) K, Module.finrank_fin_fun ℝ] at hsum_le
    have hcancel : (P.card : ENNReal) * ENNReal.ofReal (ε ^ d) ≤ ENNReal.ofReal ((1 + ε) ^ d) :=
      (ENNReal.mul_le_mul_iff_left hK_pos.ne' hK_compact.measure_lt_top.ne).1
        (by simpa only [mul_assoc] using hsum_le)
    have hreal : (P.card : ℝ) * ε ^ d ≤ (1 + ε) ^ d := by
      have h1 : ENNReal.ofReal ((P.card : ℝ) * ε ^ d) ≤ ENNReal.ofReal ((1 + ε) ^ d) := by
        rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
    have hpow_d : (P.card : ℝ) ≤ (1 + 1 / ε) ^ d := by
      have hdiv : (P.card : ℝ) ≤ (1 + ε) ^ d / ε ^ d := (le_div_iff₀ (pow_pos hε d)).2 hreal
      rwa [← div_pow, show (1 + ε) / ε = 1 + 1 / ε by
        rw [add_div, div_self hε.ne', add_comm]] at hdiv
    exact hpow_d.trans (pow_le_pow_right₀ h1_eps hd_le)

private theorem lt_one_div_sqrt_two {a : ℝ} (hsq : 2 * a ^ 2 < 1) :
    a < 1 / Real.sqrt 2 := by
  rw [lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have h : (a * Real.sqrt 2) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith [Real.sqrt_nonneg 2]

private theorem instance_optimal_disjoint_packing {m N s : ℕ} {C : ℝ}
    (hs : 1 ≤ s) (hC : 0 ≤ C)
    (A : Matrix (Fin m) (Fin N) ℝ) (Δ : (Fin m → ℝ) → (Fin N → ℝ))
    (hrec : ∀ x : Fin N → ℝ,
      l2Norm (x - Δ (A.mulVec x)) ≤ C / Real.sqrt s * bestSparseErrL1 s x)
    (P : Finset (Fin N → ℝ))
    (hPprop : ∀ z ∈ P, IsSparse s z ∧ l1Norm z = 1 ∧ l2Norm z = 1 / Real.sqrt s)
    (hPsep : ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
      (1 / 4 : ℝ) ≤ l1Norm (z₁ - z₂) ∧ 1 / Real.sqrt (2 * (s : ℝ)) ≤ l2Norm (z₁ - z₂)) :
    let ε : ℝ := 1 / (5 * (1 + 2 * C))
    ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
      ∀ u₁ u₂ : Fin N → ℝ,
        l1Norm u₁ ≤ 1 → l2Norm u₁ ≤ 1 / Real.sqrt s →
        l1Norm u₂ ≤ 1 → l2Norm u₂ ≤ 1 / Real.sqrt s →
        A.mulVec (z₁ + ε • u₁) ≠ A.mulVec (z₂ + ε • u₂) := by
  intro ε z₁ hz₁ z₂ hz₂ hne u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2 heq
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs_pos
  have hε : 0 < ε := by positivity
  set x₁ := z₁ + ε • u₁
  set xHat := Δ (A.mulVec x₁)
  have htri (z u : Fin N → ℝ) (hz : IsSparse s z) (hu1 : l1Norm u ≤ 1)
      (hu2 : l2Norm u ≤ 1 / Real.sqrt s) (hAeq : A.mulVec (z + ε • u) = A.mulVec x₁) :
      l2Norm (z - xHat) ≤ (1 + C) * ε / Real.sqrt s := by
    have hσ : bestSparseErrL1 s (z + ε • u) ≤ ε := by
      have hsub : bestSparseErrL1 s (z + ε • u) ≤ l1Norm (ε • u) := by
        simpa only [add_sub_cancel_left] using bestSparseErrL1_le_l1Norm_sub (z + ε • u) z hz
      refine hsub.trans ?_
      rw [l1Norm_smul, abs_of_pos hε]
      nlinarith
    have hr : l2Norm ((z + ε • u) - xHat) ≤ C / Real.sqrt s * ε := by
      have h := hrec (z + ε • u)
      rw [hAeq] at h
      exact h.trans (mul_le_mul_of_nonneg_left hσ (by positivity))
    have h := l2Norm_sub_le z (z + ε • u) xHat
    have hzx : l2Norm (z - (z + ε • u)) = ε * l2Norm u := by
      rw [show z - (z + ε • u) = -(ε • u) by simp, l2Norm_neg, l2Norm_smul, abs_of_pos hε]
    rw [hzx] at h
    have hu : ε * l2Norm u ≤ ε / Real.sqrt s := by
      calc ε * l2Norm u ≤ ε * (1 / Real.sqrt s) := mul_le_mul_of_nonneg_left hu2 hε.le
        _ = ε / Real.sqrt s := by ring
    have hc : C / Real.sqrt s * ε = C * ε / Real.sqrt s := by ring
    have hsum : ε / Real.sqrt s + C * ε / Real.sqrt s = (1 + C) * ε / Real.sqrt s := by ring
    linarith
  have htri1 : l2Norm (z₁ - xHat) ≤ (1 + C) * ε / Real.sqrt s :=
    htri z₁ u₁ (hPprop z₁ hz₁).1 hu₁1 hu₁2 rfl
  have htri2 : l2Norm (xHat - z₂) ≤ (1 + C) * ε / Real.sqrt s := by
    rw [← l2Norm_neg, neg_sub]
    exact htri z₂ u₂ (hPprop z₂ hz₂).1 hu₂1 hu₂2 heq.symm
  have hsep := (hPsep z₁ hz₁ z₂ hz₂ hne).2
  have hcomb := hsep.trans ((l2Norm_sub_le z₁ xHat z₂).trans (add_le_add htri1 htri2))
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← div_div] at hcomb
  have hmul := mul_le_mul_of_nonneg_right hcomb hsq_pos.le
  have hcancel1 : 1 / Real.sqrt 2 / Real.sqrt s * Real.sqrt s = 1 / Real.sqrt 2 :=
    div_mul_cancel₀ _ hsq_pos.ne'
  have hcancel2 : ((1 + C) * ε / Real.sqrt s + (1 + C) * ε / Real.sqrt s) * Real.sqrt s =
      2 * (1 + C) * ε := by
    field_simp
    ring
  rw [hcancel1, hcancel2] at hmul
  have hlt : 2 * (1 + C) * ε < 1 / Real.sqrt 2 := by
    have h1 : 2 * (1 + C) * ε ≤ 2 / 5 := by
      dsimp only [ε]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact lt_of_le_of_lt h1 (lt_one_div_sqrt_two (by norm_num))
  linarith

/-- **Instance-optimal `ℓ₁/ℓ₂` measurement lower bound** ([CohenDahmenDeVore2009],
[FoucartPajorRauhutUllrich2010], [DoBaIndykPriceWoodruff2010]) against arbitrary nonlinear
decoders. -/
theorem instance_optimal_l1_l2_measurements_ge {m N s : ℕ} {C : ℝ}
    (hs : 1 ≤ s) (hsN : s ≤ N) (hC : 0 ≤ C)
    (A : Matrix (Fin m) (Fin N) ℝ) (Δ : (Fin m → ℝ) → (Fin N → ℝ))
    (hrec : ∀ x : Fin N → ℝ,
      l2Norm (x - Δ (A.mulVec x)) ≤ C / Real.sqrt s * bestSparseErrL1 s x) :
    (s : ℝ) * Real.log (1 + (N : ℝ) / (2 * s)) / (8 * Real.log (11 + 20 * C)) ≤ m := by
  obtain ⟨P, hP2, hPcard, hPprop, hPsep⟩ := exists_sparse_l1_packing hs hsN
  let ε : ℝ := 1 / (5 * (1 + 2 * C))
  have hε : 0 < ε := by positivity
  have hdisj := instance_optimal_disjoint_packing hs hC A Δ hrec P hPprop hPsep
  have hpack := haar_volume_packing_card_le hs A P hP2
    (fun z hz => ⟨(hPprop z hz).2.1.le, (hPprop z hz).2.2.le⟩) hε hdisj
  have hbase_le : 1 + 1 / ε ≤ 11 + 20 * C := by
    dsimp only [ε]
    rw [one_div_one_div]
    linarith
  have hcard_le : (1 + (N : ℝ) / (2 * s)) ^ ((s : ℝ) / 8) ≤ (11 + 20 * C) ^ m :=
    hPcard.trans (hpack.trans (pow_le_pow_left₀ (by positivity) hbase_le m))
  have hlog_pos : 0 < Real.log (11 + 20 * C) := Real.log_pos (by linarith)
  rw [div_le_iff₀ (by positivity)]
  real_log [hcard_le]

/-- The `m`-th **Gelfand width** `d^m(B₁^N, ℓ₂)` of the unit `ℓ₁` ball in Euclidean `ℓ₂` norm
([GarnaevGluskin1984], [FoucartRauhut2013]). -/
@[expose] noncomputable def gelfandWidthL1L2 (N m : ℕ) : ℝ :=
  sInf {γ : ℝ | ∃ A : Matrix (Fin m) (Fin N) ℝ,
    ∀ v : Fin N → ℝ, A.mulVec v = 0 → l1Norm v ≤ 1 → l2Norm v ≤ γ}

/-- Exact boundary values of `gelfandWidthL1L2` at `m = 0` (`1`) and `N ≤ m` (`0`). -/
theorem gelfandWidthL1L2_boundary (N m : ℕ) :
    (1 ≤ N → gelfandWidthL1L2 N 0 = 1) ∧ (N ≤ m → gelfandWidthL1L2 N m = 0) := by
  have hbdd (k : ℕ) : BddBelow {γ : ℝ | ∃ A : Matrix (Fin k) (Fin N) ℝ,
      ∀ v : Fin N → ℝ, A.mulVec v = 0 → l1Norm v ≤ 1 → l2Norm v ≤ γ} := by
    refine ⟨0, ?_⟩
    rintro γ ⟨A, hA⟩
    have h0 := hA 0 (Matrix.mulVec_zero A) (by simp [l1Norm])
    simpa only [l2Norm, l2NormSq, Pi.zero_apply, zero_pow two_ne_zero, sum_const_zero,
      Real.sqrt_zero] using h0
  constructor
  · intro hN
    refine le_antisymm ?_ ?_
    · refine csInf_le (hbdd 0) ⟨0, fun v _ hv1 => (l2Norm_le_l1Norm v).trans hv1⟩
    · refine le_csInf ⟨1, 0, fun v _ hv1 => (l2Norm_le_l1Norm v).trans hv1⟩ ?_
      rintro γ ⟨A, hA⟩
      let e₀ : Fin N → ℝ := Pi.single ⟨0, hN⟩ 1
      have hAe : A.mulVec e₀ = 0 := funext fun i => i.elim0
      have hl1 : l1Norm e₀ = 1 := by
        rw [l1Norm, sum_eq_single ⟨0, hN⟩ (fun j _ hj => by simp [e₀, Pi.single_eq_of_ne hj])
          (fun h => absurd (mem_univ _) h)]
        simp [e₀]
      have hl2 : l2Norm e₀ = 1 := by
        rw [l2Norm, l2NormSq, sum_eq_single ⟨0, hN⟩
          (fun j _ hj => by simp [e₀, Pi.single_eq_of_ne hj]) (fun h => absurd (mem_univ _) h)]
        simp [e₀]
      simpa only [hl2] using hA e₀ hAe hl1.le
  · intro hNm
    let A : Matrix (Fin m) (Fin N) ℝ := Matrix.of fun i j => if i.val = j.val then 1 else 0
    have h0mem : (0 : ℝ) ∈ {γ : ℝ | ∃ A : Matrix (Fin m) (Fin N) ℝ,
        ∀ v : Fin N → ℝ, A.mulVec v = 0 → l1Norm v ≤ 1 → l2Norm v ≤ γ} := by
      refine ⟨A, fun v hAv _ => ?_⟩
      have hv0 : v = 0 := by
        funext j
        have hj := congr_fun hAv ⟨j.val, lt_of_lt_of_le j.isLt hNm⟩
        simp only [A, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
          Pi.zero_apply] at hj
        have hsum : (∑ k : Fin N, if j.val = k.val then v k else 0) = v j := by
          rw [sum_eq_single j (fun k _ hkj => ite_eq_right fun h => hkj (Fin.ext h.symm))
            (fun h => absurd (mem_univ j) h), ite_eq_left rfl]
        rwa [hsum] at hj
      simp [hv0, l2Norm, l2NormSq]
    refine le_antisymm (csInf_le (hbdd m) h0mem) (le_csInf ⟨0, h0mem⟩ ?_)
    rintro γ ⟨A', hA'⟩
    have h0 := hA' 0 (Matrix.mulVec_zero A') (by simp [l1Norm])
    simpa only [l2Norm, l2NormSq, Pi.zero_apply, zero_pow two_ne_zero, sum_const_zero,
      Real.sqrt_zero] using h0

private theorem log_one_add_le_mul_log_one_add_div {u t : ℝ} (hu : 0 ≤ u) (ht : 1 ≤ t) :
    Real.log (1 + u) ≤ t * Real.log (1 + u / t) := by
  have ht0 : 0 < t := by linarith
  set a : ℝ := Real.log (1 + u / t)
  have hexp : 1 + u ≤ Real.exp (t * a) := by
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (t * a))
      (show (0 : ℝ) ≤ 1 - 1 / t by
        rw [sub_nonneg, div_le_one ht0]
        exact ht)
      (by positivity : (0 : ℝ) ≤ 1 / t) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
      show 1 / t * (t * a) = a by field_simp] at hconv
    rw [show Real.exp a = 1 + u / t from Real.exp_log (by positivity)] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv ht0.le
    have hlhs : t * (1 + u / t) = t + u := by field_simp
    have hrhs : t * (1 - 1 / t + 1 / t * Real.exp (t * a)) = t - 1 + Real.exp (t * a) := by
      field_simp
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < 1 + u) hexp
  rwa [Real.log_exp] at hlog

private theorem gelfandWidth_kernel_disjoint_packing {m N s : ℕ} {γ : ℝ}
    (hs1 : 1 ≤ s) (h25s : 25 * γ ^ 2 * (s : ℝ) ≤ 1)
    (A : Matrix (Fin m) (Fin N) ℝ)
    (hker_scale : ∀ v : Fin N → ℝ, A.mulVec v = 0 → l2Norm v ≤ γ * l1Norm v)
    (P : Finset (Fin N → ℝ))
    (hPprop : ∀ z ∈ P, IsSparse s z ∧ l1Norm z = 1 ∧ l2Norm z = 1 / Real.sqrt s)
    (hPsep : ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
      (1 / 4 : ℝ) ≤ l1Norm (z₁ - z₂) ∧ 1 / Real.sqrt (2 * (s : ℝ)) ≤ l2Norm (z₁ - z₂)) :
    ∀ z₁ ∈ P, ∀ z₂ ∈ P, z₁ ≠ z₂ →
      ∀ u₁ u₂ : Fin N → ℝ,
        l1Norm u₁ ≤ 1 → l2Norm u₁ ≤ 1 / Real.sqrt s →
        l1Norm u₂ ≤ 1 → l2Norm u₂ ≤ 1 / Real.sqrt s →
        A.mulVec (z₁ + (1 / 8 : ℝ) • u₁) ≠ A.mulVec (z₂ + (1 / 8 : ℝ) • u₂) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  intro z₁ hz₁ z₂ hz₂ hne u₁ u₂ hu₁1 hu₁2 hu₂1 hu₂2 heq
  set v : Fin N → ℝ := (z₁ + (1 / 8 : ℝ) • u₁) - (z₂ + (1 / 8 : ℝ) • u₂)
  have hAv : A.mulVec v = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
  have hl1_step (z u : Fin N → ℝ) (hz : z ∈ P) (hu : l1Norm u ≤ 1) :
      l1Norm (z + (1 / 8 : ℝ) • u) ≤ 9 / 8 := by
    refine (l1Norm_add_le _ _).trans ?_
    rw [(hPprop z hz).2.1, l1Norm_smul, abs_of_pos (by norm_num)]
    linarith
  have hv_l1 : l1Norm v ≤ 9 / 4 := by
    rw [show v = (z₁ + (1 / 8 : ℝ) • u₁) + -(z₂ + (1 / 8 : ℝ) • u₂) from sub_eq_add_neg _ _]
    refine (l1Norm_add_le _ _).trans ?_
    rw [l1Norm_neg]
    linarith [hl1_step z₁ u₁ hz₁ hu₁1, hl1_step z₂ u₂ hz₂ hu₂1]
  have hv_l2 : (9 / 20 : ℝ) / Real.sqrt s < l2Norm v := by
    have hsep := (hPsep z₁ hz₁ z₂ hz₂ hne).2
    have htri : l2Norm (z₁ - z₂) ≤ l2Norm v + 1 / (4 * Real.sqrt s) := by
      have hdecomp : z₁ - z₂ = v + ((1 / 8 : ℝ) • u₂ + (-(1 / 8 : ℝ)) • u₁) := by
        ext j
        simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hdecomp]
      have hu12 : l2Norm ((1 / 8 : ℝ) • u₂ + (-(1 / 8 : ℝ)) • u₁) ≤ 1 / (4 * Real.sqrt s) := by
        refine (l2Norm_add_le _ _).trans ?_
        rw [l2Norm_smul, l2Norm_smul, abs_of_pos (by norm_num), abs_neg, abs_of_pos (by norm_num)]
        have hsum : (1 / 8 : ℝ) * (1 / Real.sqrt s) + (1 / 8 : ℝ) * (1 / Real.sqrt s) =
            1 / (4 * Real.sqrt s) := by ring
        linarith
      exact (l2Norm_add_le _ _).trans (add_le_add le_rfl hu12)
    have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.2 hs_pos
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), ← div_div] at hsep
    have hlt : (7 / 10 : ℝ) / Real.sqrt s < l2Norm (z₁ - z₂) :=
      lt_of_lt_of_le (div_lt_div_of_pos_right (lt_one_div_sqrt_two (by norm_num)) hsq_pos) hsep
    have hdiff : (7 / 10 : ℝ) / Real.sqrt s - 1 / (4 * Real.sqrt s) =
        (9 / 20 : ℝ) / Real.sqrt s := by
      field_simp
      ring
    linarith
  have hγs : γ * Real.sqrt s ≤ 1 / 5 := by
    have hsq : (γ * Real.sqrt s) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs_pos.le]
      linarith
    nlinarith
  have hupper : γ * l1Norm v ≤ (9 / 20 : ℝ) / Real.sqrt s := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hs_pos)]
    calc γ * l1Norm v * Real.sqrt s = (γ * Real.sqrt s) * l1Norm v := by ring
      _ ≤ (1 / 5 : ℝ) * (9 / 4 : ℝ) := mul_le_mul hγs hv_l1 (l1Norm_nonneg v) (by norm_num)
      _ = 9 / 20 := by norm_num
  linarith [hker_scale v hAv]

private theorem two_fifths_le_log_three_halves : (2 / 5 : ℝ) ≤ Real.log (3 / 2) := by
  real_log [Real.exp_one_lt_d9, show (2.7182818286 : ℝ) ^ 2 ≤ (3 / 2 : ℝ) ^ 5 by norm_num]

private theorem gelfandWidth_log_ratio_of_N_le {N m : ℕ} {γ : ℝ}
    (hm : 1 ≤ m) (hN : 1 ≤ N) (hγ_ge : 1 / Real.sqrt N ≤ γ)
    (hmaster : (N : ℝ) * Real.log (1 + (N : ℝ) / (2 * N)) ≤ 18 * m) :
    Real.log (1 + (N : ℝ) / (2 * m)) / m ≤ (160 * γ) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  have hN32 : (N : ℝ) * (2 / 5 : ℝ) ≤ 18 * m := by
    have hdiv : 1 + (N : ℝ) / (2 * N) = 3 / 2 := by
      field_simp
      ring
    rw [hdiv] at hmaster
    nlinarith [two_fifths_le_log_three_halves]
  have hN45 : (N : ℝ) ≤ 45 * m := by linarith
  have hlog47 : Real.log (1 + (N : ℝ) / (2 * m)) ≤ 4 := by
    have harg : 1 + (N : ℝ) / (2 * m) ≤ 47 / 2 := by
      have hdiv : (N : ℝ) / (2 * m) ≤ 45 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    real_log [harg, show (47 / 2 : ℝ) ≤ (2.7 : ℝ) ^ 4 by norm_num,
      show (2.7 : ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]]
  have hγ2 : 1 / (N : ℝ) ≤ γ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity) hγ_ge 2
    rwa [div_pow, one_pow, Real.sq_sqrt hN_pos.le] at h
  have h1m : 1 / (45 * m : ℝ) ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    linarith
  calc Real.log (1 + (N : ℝ) / (2 * m)) / m ≤ 4 / m :=
        div_le_div_of_nonneg_right hlog47 hm_pos.le
    _ ≤ 25600 * (1 / (45 * m : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ hm_pos (by positivity)]
        linarith
    _ ≤ 25600 * γ ^ 2 := mul_le_mul_of_nonneg_left (h1m.trans hγ2) (by norm_num)
    _ = (160 * γ) ^ 2 := by ring

private theorem gelfandWidth_log_ratio_of_m_lt_s {N m s : ℕ} {γ : ℝ}
    (hm : 1 ≤ m) (hs1 : 1 ≤ s) (hsN : s ≤ N) (hsm : m < s)
    (hinv26 : 1 / (26 * γ ^ 2) ≤ s) (hγ_pos : 0 < γ)
    (hmaster : (s : ℝ) * Real.log (1 + (N : ℝ) / (2 * s)) ≤ 18 * m) :
    Real.log (1 + (N : ℝ) / (2 * m)) / m ≤ (160 * γ) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  set t : ℝ := (s : ℝ) / m
  set u : ℝ := (N : ℝ) / (2 * m)
  have ht1 : 1 ≤ t := by
    rw [le_div_iff₀ hm_pos, one_mul]
    exact_mod_cast hsm.le
  have hut : u / t = (N : ℝ) / (2 * s) := by
    dsimp only [u, t]
    field_simp
  have htlog : t * Real.log (1 + u / t) ≤ 18 := by
    rw [hut, show t * Real.log (1 + (N : ℝ) / (2 * s)) =
        (s : ℝ) * Real.log (1 + (N : ℝ) / (2 * s)) / m by
          dsimp only [t]
          ring,
      div_le_iff₀ hm_pos]
    exact hmaster
  have hlog_ut : (2 / 5 : ℝ) ≤ Real.log (1 + u / t) := by
    refine two_fifths_le_log_three_halves.trans (Real.log_le_log (by norm_num) ?_)
    rw [hut]
    have hdiv : (1 / 2 : ℝ) ≤ (N : ℝ) / (2 * s) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      cast_linarith
    linarith
  have ht45 : t ≤ 45 := by nlinarith
  have hlogu : Real.log (1 + u) ≤ 18 :=
    (log_one_add_le_mul_log_one_add_div (by positivity) ht1).trans htlog
  have hinv_m : 1 / (m : ℝ) ≤ 26 * 45 * γ ^ 2 := by
    have h1 : 1 / (m : ℝ) = t / s := by
      dsimp only [t]
      field_simp
    rw [h1, div_le_iff₀ hs_pos]
    have h2 : 1 ≤ (s : ℝ) * (26 * γ ^ 2) := by rwa [div_le_iff₀ (by positivity)] at hinv26
    nlinarith [sq_nonneg γ]
  calc Real.log (1 + (N : ℝ) / (2 * m)) / m ≤ 18 * (1 / (m : ℝ)) := by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hlogu hm_pos.le
    _ ≤ 18 * (26 * 45 * γ ^ 2) := mul_le_mul_of_nonneg_left hinv_m (by norm_num)
    _ ≤ (160 * γ) ^ 2 := by nlinarith [sq_nonneg γ]

private theorem gelfandWidth_log_ratio_of_s_eq {N m s : ℕ} {γ : ℝ}
    (hm : 1 ≤ m) (hs1 : 1 ≤ s) (hsN : s ≤ N) (hγ_pos : 0 < γ)
    (hs_eq : s = Nat.floor (1 / (25 * γ ^ 2))) (hs_ge : 1024 ≤ s)
    (hmaster : (s : ℝ) * Real.log (1 + (N : ℝ) / (2 * s)) ≤ 18 * m) :
    Real.log (1 + (N : ℝ) / (2 * m)) / m ≤ (160 * γ) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hinv26 : 1 / (26 * γ ^ 2) ≤ s := by
    have hlt : 1 / (25 * γ ^ 2) < (s : ℝ) + 1 := by
      rw [hs_eq]
      exact Nat.lt_floor_add_one _
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 < ((s : ℝ) + 1) * (25 * γ ^ 2) := by rwa [div_lt_iff₀ (by positivity)] at hlt
    cast_nlinarith [sq_pos_of_pos hγ_pos]
  by_cases hsm : s ≤ m
  · have hsmr : (s : ℝ) ≤ m := by exact_mod_cast hsm
    have hlog_mono : Real.log (1 + (N : ℝ) / (2 * m)) ≤ Real.log (1 + (N : ℝ) / (2 * s)) :=
      Real.log_le_log (by positivity) (by gcongr)
    have hlog_nn : 0 ≤ Real.log (1 + (N : ℝ) / (2 * m)) :=
      Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (N : ℝ) / (2 * m) by positivity])
    have h1 : (1 / (26 * γ ^ 2)) * Real.log (1 + (N : ℝ) / (2 * m)) ≤ 18 * m :=
      (mul_le_mul hinv26 hlog_mono hlog_nn hs_pos.le).trans hmaster
    rw [div_le_iff₀ hm_pos]
    have h2 : Real.log (1 + (N : ℝ) / (2 * m)) ≤ 468 * γ ^ 2 * m := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 26 * γ ^ 2)
      have hl : 26 * γ ^ 2 * (1 / (26 * γ ^ 2) * Real.log (1 + (N : ℝ) / (2 * m))) =
          Real.log (1 + (N : ℝ) / (2 * m)) := by field_simp
      rw [hl] at hmul
      linarith
    nlinarith [sq_nonneg γ]
  · exact gelfandWidth_log_ratio_of_m_lt_s hm hs1 hsN (not_le.1 hsm) hinv26 hγ_pos hmaster

private theorem gelfandWidth_log_ratio_of_master {N m s : ℕ} {γ : ℝ}
    (hm : 1 ≤ m) (hs1 : 1 ≤ s) (hsN : s ≤ N)
    (hγ_pos : 0 < γ) (hγ_ge : 1 / Real.sqrt N ≤ γ)
    (hs_def : s = min N (Nat.floor (1 / (25 * γ ^ 2))))
    (hs₀_ge : 1024 ≤ Nat.floor (1 / (25 * γ ^ 2)))
    (hmaster : (s : ℝ) * Real.log (1 + (N : ℝ) / (2 * s)) ≤ 18 * m) :
    Real.log (1 + (N : ℝ) / (2 * m)) / m ≤ (160 * γ) ^ 2 := by
  by_cases hNs₀ : N ≤ Nat.floor (1 / (25 * γ ^ 2))
  · have hs_eq : s = N := hs_def.trans (min_eq_left hNs₀)
    rw [hs_eq] at hmaster
    exact gelfandWidth_log_ratio_of_N_le hm (by omega) hγ_ge hmaster
  · have hs_eq : s = Nat.floor (1 / (25 * γ ^ 2)) := hs_def.trans (min_eq_right (le_of_not_ge hNs₀))
    exact gelfandWidth_log_ratio_of_s_eq hm hs1 hsN hγ_pos hs_eq (hs_eq ▸ hs₀_ge) hmaster

private theorem ker_l2_le_mul_l1_and_inv_sqrt_le {m N : ℕ} {γ : ℝ} (hmN : m < N)
    (A : Matrix (Fin m) (Fin N) ℝ)
    (hA : ∀ v : Fin N → ℝ, A.mulVec v = 0 → l1Norm v ≤ 1 → l2Norm v ≤ γ) :
    (∀ v : Fin N → ℝ, A.mulVec v = 0 → l2Norm v ≤ γ * l1Norm v) ∧
      1 / Real.sqrt N ≤ γ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨v₀, hv₀_ne, hv₀_ker⟩ := exists_nonzero_ker_of_lt A hmN
  have hl1_pos_of_ne : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < l1Norm v := fun v hv => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    exact lt_of_lt_of_le (abs_pos.2 hj)
      (single_le_sum (f := fun k => |v k|) (fun _ _ => abs_nonneg _) (mem_univ j))
  have hl2_v₀ : 0 < l2Norm v₀ := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv₀_ne
    exact Real.sqrt_pos.2 (lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (single_le_sum (f := fun k => v₀ k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)))
  have hker_scale (v : Fin N → ℝ) (hv : A.mulVec v = 0) : l2Norm v ≤ γ * l1Norm v := by
    by_cases hv0 : v = 0
    · simp [hv0, l2Norm, l2NormSq, l1Norm]
    · have hl1_pos : 0 < l1Norm v := hl1_pos_of_ne v hv0
      have hnorm := hA ((l1Norm v)⁻¹ • v) (by rw [Matrix.mulVec_smul, hv, smul_zero])
        (by rw [l1Norm_smul, abs_of_pos (inv_pos.2 hl1_pos), inv_mul_cancel₀ hl1_pos.ne'])
      rw [l2Norm_smul, abs_of_pos (inv_pos.2 hl1_pos), inv_mul_le_iff₀ hl1_pos] at hnorm
      linarith
  refine ⟨hker_scale, ?_⟩
  have h1 := hker_scale v₀ hv₀_ker
  have h2 := l1Norm_le_sqrt_mul_l2Norm v₀
  have hγ_nn : 0 ≤ γ := by nlinarith [hl1_pos_of_ne v₀ hv₀_ne]
  have h4 : 1 ≤ γ * Real.sqrt N := le_of_mul_le_mul_right (by nlinarith) hl2_v₀
  rwa [div_le_iff₀ (Real.sqrt_pos.2 hN_pos)]

/-- **Foucart–Pajor–Rauhut–Ullrich / Garnaev–Gluskin Gelfand-width lower bound** (`1 ≤ m < N`;
[GarnaevGluskin1984], [FoucartPajorRauhutUllrich2010], [FoucartRauhut2013]). -/
theorem gelfandWidth_l1_l2_ge {N m : ℕ} (hm : 1 ≤ m) (hmN : m < N) :
    (1 / 160 : ℝ) * min 1 (Real.sqrt (Real.log (1 + (N : ℝ) / (2 * m)) / m)) ≤
      gelfandWidthL1L2 N m := by
  have hnonempty : {γ : ℝ | ∃ A : Matrix (Fin m) (Fin N) ℝ,
      ∀ v : Fin N → ℝ, A.mulVec v = 0 → l1Norm v ≤ 1 → l2Norm v ≤ γ}.Nonempty :=
    ⟨1, 0, fun v _ hv1 => (l2Norm_le_l1Norm v).trans hv1⟩
  refine le_csInf hnonempty ?_
  rintro γ ⟨A, hA⟩
  by_cases hγ_big : (1 / 160 : ℝ) ≤ γ
  · exact (mul_le_of_le_one_right (by norm_num) (min_le_left _ _)).trans hγ_big
  push Not at hγ_big
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (by omega)
  obtain ⟨hker_scale, hγ_ge_invSqrtN⟩ := ker_l2_le_mul_l1_and_inv_sqrt_le hmN A hA
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge_invSqrtN
  set s₀ : ℕ := Nat.floor (1 / (25 * γ ^ 2))
  have hs₀_ge : 1024 ≤ s₀ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    cast_nlinarith
  set s : ℕ := min N s₀
  have hs1 : 1 ≤ s := le_min (by omega) (by omega)
  have hsN : s ≤ N := min_le_left _ _
  have h25s : 25 * γ ^ 2 * (s : ℝ) ≤ 1 := by
    have hle : (s : ℝ) ≤ 1 / (25 * γ ^ 2) :=
      (Nat.cast_le.2 (min_le_right N s₀)).trans (Nat.floor_le (by positivity))
    rwa [le_div_iff₀ (by positivity), mul_comm] at hle
  obtain ⟨P, hP2, hPcard, hPprop, hPsep⟩ := exists_sparse_l1_packing hs1 hsN
  have hdisj := gelfandWidth_kernel_disjoint_packing hs1 h25s A hker_scale P hPprop hPsep
  have hpack := haar_volume_packing_card_le hs1 A P hP2
    (fun z hz => ⟨(hPprop z hz).2.1.le, (hPprop z hz).2.2.le⟩) (by norm_num : (0 : ℝ) < 1 / 8) hdisj
  have hcard_le : (1 + (N : ℝ) / (2 * s)) ^ ((s : ℝ) / 8) ≤ (9 : ℝ) ^ m := by
    simpa only [show (1 : ℝ) + 1 / (1 / 8 : ℝ) = 9 by norm_num] using hPcard.trans hpack
  have hmaster : (s : ℝ) * Real.log (1 + (N : ℝ) / (2 * s)) ≤ 18 * m := by
    real_log [hcard_le, Real.log_three_lt_d9]
  have hsq := gelfandWidth_log_ratio_of_master hm hs1 hsN hγ_pos hγ_ge_invSqrtN rfl hs₀_ge hmaster
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (by linarith)] at h1
  linarith

end Cslib.CompressedSensing
