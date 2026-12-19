/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Log
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.Code.Justesen
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-code matrix rigidity and explicit square `ZMod 2` Justesen rigidity

This module derives lower bounds on Valiant's matrix rigidity (`Matrix.rigidity`) from linear-code
minimum distance and minimum pairwise row distance, and instantiates them on Justesen codes
[Justesen1972] over `BinaryField (16 * s)` to construct an unconditional, explicit infinite family
of square `ZMod 2` matrices (`rank ≤ n_in ≤ N / 3`) with rigidity `Ω(N ^ 2 / r)` for target ranks
`r + 1 ≤ n_in / 2` (superlinear for `r = o(N)`) and `Ω(N ^ 2)` at logarithmic rank.

1. **Disjoint-submatrix, linear-code, and distinct-rows rigidity bounds:**
   * `Matrix.sum_submatrix_rigidity_le` and `Matrix.sum_submatrix_rigidity_rows_le`: pairwise
     cell-disjoint (and row-disjoint) submatrices have additive rigidity.
   * `Matrix.linearCode_rigidity_ge_div_mul_dist`: if every nonzero left linear combination `x ᵥ* G`
     of an `m × n` generator matrix `G` over a field `K` has Hamming weight at least `d`, then
     `(m / (r + 1)) * d ≤ G.rigidity r` for every `r` (every `(r + 1)`-row block of a rank-`≤ r`
     approximation `B` has a nontrivial left-kernel vector).
   * `Matrix.distinctRows_two_mul_rigidity_ge`: over a finite field `K`, if every pair of distinct
     rows of `G` has Hamming distance at least `d`, then
     `(m - Fintype.card K ^ r) * d ≤ 2 * G.rigidity r` (choosing in each equal-row fiber of `B` the
     row minimizing `hammingDist (G i) b` avoids any alphabet-dependent Plotkin bound).
   * `Matrix.mul_rigidity_le_stackRows`: stacking `k` vertical copies of `G` inside an `N × n`
     zero-padded matrix (`k * m ≤ N`) multiplies rigidity by at least `k`.
2. **Explicit square `ZMod 2` Justesen matrix family (`s ≥ 1`):**
   * `Matrix.justesenGenMatrix s` (`8 s · 2 ^ (16 s)` rows by `N = 32 s · (2 ^ (16 s) - 1)` columns)
     and `Matrix.justesenSquareMatrix s : Matrix (Fin N) (Fin N) (ZMod 2)` (three stacked vertical
     copies of `justesenGenMatrix s`, zero-padded to `N` rows since `3 * n_in ≤ N`).
   * `Matrix.justesenSquareMatrix_rigidity_allRank`: `3 * N ^ 2 ≤ 1024 * (r + 1) * R` for
     `r + 1 ≤ n_in / 2`.
   * `Matrix.justesenSquareMatrix_rigidity_logRank`: `3 * N ^ 2 ≤ 2048 * R` for
     `r ≤ Nat.log 2 n_in / 2`.

## Baseline and scope

* Existing rigidity constructions on `main` either require large fields (`TotallyRegular.lean` needs
  `2 * N ≤ |F|`) or characteristic `≠ 2` (`Hadamard.lean` needs `(2 : K) ≠ 0`; over `ZMod 2` the
  Sylvester–Hadamard matrix is all-ones of rank `1`). The Justesen family here is unconditional over
  `ZMod 2`.
* Standard linear-code rigidity gives `Ω(N ^ 2 / r)` ([Friedman1993] / Pudlák–Rödl rank-distance
  tradeoff), reaching `Ω(N ^ 2)` up to `r = Θ(log N)` (and beating `I_N`'s `N - r` for `r = o(N)`;
  note `justesenSquareMatrix s` has rank at most `n_in ≤ N / 3`, so rigidity is `0` for `r ≥ n_in`)
  rather than Valiant's `r = Ω(N)` target for depth-`O(log N)` circuits.

## Main definitions

* `Matrix.stackRows`: vertical repetition of an `m × n` matrix `k` times inside `N × n`,
  zero-padded.
* `Matrix.justesenInDim`, `Matrix.justesenDim`: row count `8 s · 2 ^ (16 s)` and square dimension
  `N = 32 s · (2 ^ (16 s) - 1)` of the scale-`s` Justesen family.
* `Matrix.justesenGenMatrix`, `Matrix.justesenSquareMatrix`: explicit `ZMod 2` generator and square
  matrices.

## Main results

* `Matrix.sum_submatrix_rigidity_le`, `Matrix.sum_submatrix_rigidity_rows_le`,
  `Matrix.exists_vecMul_eq_submatrix_of_injective`
* `Matrix.linearCode_rigidity_ge_div_mul_dist`
* `Matrix.distinctRows_two_mul_rigidity_ge`
* `Matrix.mul_rigidity_le_stackRows`
* `Matrix.justesenGenMatrix_dist`, `Matrix.justesenInDim_bounds`
* `Matrix.justesenSquareMatrix_rigidity_allRank`
* `Matrix.justesenSquareMatrix_rigidity_logRank`

## References

* [J. Friedman, *A note on matrix rigidity*][Friedman1993]
* [J. Justesen, *A class of constructive asymptotically good algebraic codes*][Justesen1972]
* [S. V. Lokam, *Complexity lower bounds using linear algebra*][Lokam2009]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Matrix

open Finset Cslib Cslib.Code
open scoped Polynomial

/-! ### Section 1: Disjoint submatrices, linear-code distance, and vertical stacking -/

/-- Pairwise cell-disjoint injective submatrices of `A` contribute additively to `A.rigidity r`. -/
theorem sum_submatrix_rigidity_le {m n κ : Type*} [Finite m] [Finite n] [Fintype κ]
    {K : Type*} [Field K] {ι : κ → Type*} {ν : κ → Type*}
    [∀ t, Finite (ι t)] [∀ t, Finite (ν t)]
    (A : Matrix m n K) (row : ∀ t, ι t → m) (col : ∀ t, ν t → n)
    (hinj : ∀ t, Function.Injective (fun p : ι t × ν t => (row t p.1, col t p.2)))
    (hdisj : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ (p₁ : ι t₁ × ν t₁) (p₂ : ι t₂ × ν t₂),
      (row t₁ p₁.1, col t₁ p₁.2) ≠ (row t₂ p₂.1, col t₂ p₂.2))
    (r : ℕ) :
    ∑ t, (A.submatrix (row t) (col t)).rigidity r ≤ A.rigidity r := by
  classical
  cases nonempty_fintype m
  cases nonempty_fintype n
  have _ := fun t => Fintype.ofFinite (ι t)
  have _ := fun t => Fintype.ofFinite (ν t)
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
  rw [← hAB, diffCount_eq_card_filter]
  let S : Finset (m × n) := univ.filter fun p => A p.1 p.2 ≠ B p.1 p.2
  let cell (t : κ) : ι t × ν t → m × n := fun p => (row t p.1, col t p.2)
  let S_blk (t : κ) : Finset (m × n) :=
    (univ.filter fun p : ι t × ν t => A (row t p.1) (col t p.2) ≠ B (row t p.1) (col t p.2)).image
      (cell t)
  have hblock (t : κ) : (A.submatrix (row t) (col t)).rigidity r ≤ #(S_blk t) := by
    have hrk : (B.submatrix (row t) (col t)).rank ≤ r :=
      (rank_submatrix_le B (row t) (col t)).trans hB
    refine (rigidity_le hrk).trans ?_
    rw [diffCount_eq_card_filter]
    exact (card_image_of_injective _ (hinj t)).symm.le
  have hpd : ((univ : Finset κ) : Set κ).PairwiseDisjoint S_blk := by
    intro t₁ _ t₂ _ hne
    refine disjoint_left.2 fun q hq₁ hq₂ => ?_
    obtain ⟨p₁, -, rfl⟩ := mem_image.1 hq₁
    obtain ⟨p₂, -, heq⟩ := mem_image.1 hq₂
    exact hdisj t₁ t₂ hne p₁ p₂ heq.symm
  have hsub : univ.biUnion S_blk ⊆ S := by
    intro q hq
    obtain ⟨t, -, hqt⟩ := mem_biUnion.1 hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hqt
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩
  calc ∑ t, (A.submatrix (row t) (col t)).rigidity r
      ≤ ∑ t, #(S_blk t) := sum_le_sum fun t _ => hblock t
    _ = #(univ.biUnion S_blk) := (card_biUnion hpd).symm
    _ ≤ #S := card_le_card hsub

/-- Pairwise row-disjoint row-submatrices of `A` contribute additively to `A.rigidity r`. -/
theorem sum_submatrix_rigidity_rows_le {m n κ : Type*} [Finite m] [Finite n] [Fintype κ]
    {K : Type*} [Field K] {ι : κ → Type*} [∀ t, Finite (ι t)]
    (A : Matrix m n K) (emb : ∀ t, ι t → m)
    (hinj : ∀ t, Function.Injective (emb t))
    (hdisj : ∀ t₁ t₂, t₁ ≠ t₂ → ∀ u₁ u₂, emb t₁ u₁ ≠ emb t₂ u₂) (r : ℕ) :
    ∑ t, (A.submatrix (emb t) id).rigidity r ≤ A.rigidity r :=
  sum_submatrix_rigidity_le A emb (fun _ => id)
    (fun t _ _ hp => Prod.ext (hinj t (Prod.mk.inj hp).1) (Prod.mk.inj hp).2)
    (fun t₁ t₂ hne p₁ p₂ hp => hdisj t₁ t₂ hne p₁.1 p₂.1 (Prod.mk.inj hp).1) r

/-- Hamming weight of a left linear combination is bounded by the sum of row Hamming weights. -/
private theorem hammingNorm_vecMul_le_sum {m n : Type*} [Fintype m] [Fintype n]
    {K : Type*} [Semiring K] [DecidableEq K] (c : m → K) (S : Matrix m n K) :
    hammingNorm (c ᵥ* S) ≤ ∑ i, hammingNorm (S i) := by
  classical
  have hsub : (univ.filter fun j : n => (c ᵥ* S) j ≠ 0) ⊆
      univ.biUnion fun i : m => univ.filter fun j : n => S i j ≠ 0 := by
    intro j hj
    have hne : ∑ i, c i * S i j ≠ 0 := (mem_filter.1 hj).2
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨mem_univ j, right_ne_zero_of_mul hi⟩⟩
  exact (card_le_card hsub).trans card_biUnion_le

/-- Extending a nonzero vector `c : ι → K` by `0` outside an injective row embedding `emb : ι → m`
yields a nonzero `x : m → K` satisfying `x ᵥ* M = c ᵥ* M.submatrix emb id` for every `M`. -/
theorem exists_vecMul_eq_submatrix_of_injective {m n ι : Type*} [Fintype m]
    [Fintype ι] {K : Type*} [Semiring K] {emb : ι → m} (hinj : Function.Injective emb)
    {c : ι → K} (hc0 : c ≠ 0) :
    ∃ x : m → K, x ≠ 0 ∧ ∀ M : Matrix m n K, x ᵥ* M = c ᵥ* M.submatrix emb id := by
  classical
  let x : m → K := fun i => ∑ u : ι, if emb u = i then c u else 0
  have hx_emb (u : ι) : x (emb u) = c u := by
    dsimp only [x]
    rw [sum_eq_single u (fun v _ hv => ite_eq_right_iff.2 fun h => absurd (hinj h) hv)
      (fun h => absurd (mem_univ u) h)]
    simp only [↓reduceIte]
  have hx0 : x ≠ 0 := by
    obtain ⟨u, hu⟩ := Function.ne_iff.1 hc0
    exact fun hx => hu (by rw [← hx_emb u, hx]; rfl)
  refine ⟨x, hx0, fun M => ?_⟩
  ext j
  simp only [vecMul, dotProduct, submatrix_apply, id_eq, x, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

/-- **Linear-code row-block rigidity bound.** If every nonzero left linear combination
`x ᵥ* G` of an `m × n` matrix `G` over a field `K` [DecidableEq K] has Hamming weight at least `d`,
then `(m / (r + 1)) * d ≤ G.rigidity r` for every `r`. -/
theorem linearCode_rigidity_ge_div_mul_dist {m n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (G : Matrix (Fin m) (Fin n) K) (d : ℕ)
    (hdist : ∀ x : Fin m → K, x ≠ 0 → d ≤ hammingNorm (x ᵥ* G)) (r : ℕ) :
    (m / (r + 1)) * d ≤ G.rigidity r := by
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq G r
  rw [← hAB]
  let S : Matrix (Fin m) (Fin n) K := G - B
  have hdiff : diffCount G B = ∑ i : Fin m, hammingNorm (S i) := by
    rw [diffCount_eq_sum]
    exact sum_congr rfl fun i _ => (Cslib.ForMathlib.hammingNorm_sub (G i) (B i)).symm
  rw [hdiff]
  let emb : Fin (m / (r + 1)) → Fin (r + 1) → Fin m := fun t u =>
    ⟨t.val * (r + 1) + u.val, by
      have := Nat.div_mul_le_self m (r + 1)
      nlinarith [t.isLt, u.isLt]⟩
  have hinj (t : Fin (m / (r + 1))) : Function.Injective (emb t) := fun u₁ u₂ h => by
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    exact Fin.ext (by omega)
  have hdisj : ((univ : Finset (Fin (m / (r + 1)))) : Set _).PairwiseDisjoint
      fun t => univ.image (emb t) := by
    intro t₁ _ t₂ _ hne
    refine disjoint_left.2 fun i hi₁ hi₂ => ?_
    obtain ⟨u₁, -, rfl⟩ := mem_image.1 hi₁
    obtain ⟨u₂, -, heq⟩ := mem_image.1 hi₂
    have hv := congrArg Fin.val heq
    dsimp only [emb] at hv
    have ht : t₁.val = t₂.val := by nlinarith [u₁.isLt, u₂.isLt]
    exact hne (Fin.ext ht)
  have hblock (t : Fin (m / (r + 1))) : d ≤ ∑ i ∈ univ.image (emb t), hammingNorm (S i) := by
    have hrk : (B.submatrix (emb t) id).rank < r + 1 :=
      Nat.lt_succ_of_le ((rank_submatrix_le B (emb t) id).trans hB)
    obtain ⟨c, hc0, hcB⟩ := Matrix.exists_vecMul_eq_zero_of_rank_lt _ (by rwa [Fintype.card_fin])
    obtain ⟨x, hx0, hxM⟩ := exists_vecMul_eq_submatrix_of_injective (n := Fin n) (hinj t) hc0
    have hxS : x ᵥ* S = x ᵥ* G := by
      have : x ᵥ* S = x ᵥ* G - x ᵥ* B := vecMul_sub G B x
      rw [this, hxM B, hcB, sub_zero]
    calc d ≤ hammingNorm (x ᵥ* G) := hdist x hx0
      _ = hammingNorm (c ᵥ* S.submatrix (emb t) id) := by rw [← hxS, hxM S]
      _ ≤ ∑ u : Fin (r + 1), hammingNorm ((S.submatrix (emb t) id) u) :=
          hammingNorm_vecMul_le_sum c _
      _ = ∑ i ∈ univ.image (emb t), hammingNorm (S i) := by
          rw [sum_image fun _ _ _ _ h => hinj t h]
          rfl
  calc (m / (r + 1)) * d
      = ∑ _t : Fin (m / (r + 1)), d := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ t : Fin (m / (r + 1)), ∑ i ∈ univ.image (emb t), hammingNorm (S i) :=
        sum_le_sum fun t _ => hblock t
    _ = ∑ i ∈ univ.biUnion (fun t => univ.image (emb t)), hammingNorm (S i) :=
        (sum_biUnion hdisj).symm
    _ ≤ ∑ i : Fin m, hammingNorm (S i) := sum_le_sum_of_subset (subset_univ _)

/-- **`argmin` distinct-rows bucket bound.** Over a finite field `K`, if any two
distinct rows of `G` are at Hamming distance at least `d`, then
`(m - Fintype.card K ^ r) * d ≤ 2 * G.rigidity r`. -/
theorem distinctRows_two_mul_rigidity_ge {m n : ℕ} {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (G : Matrix (Fin m) (Fin n) K) (d : ℕ)
    (hdist : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → d ≤ hammingDist (G i₁) (G i₂)) (r : ℕ) :
    (m - Fintype.card K ^ r) * d ≤ 2 * G.rigidity r := by
  classical
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq G r
  rw [← hAB, diffCount_eq_sum]
  have hdiff_row (i : Fin m) : #{j : Fin n | G i j ≠ B i j} = hammingDist (G i) (B i) := rfl
  simp_rw [hdiff_row]
  let R : Finset (Fin n → K) := univ.image fun i : Fin m => B i
  have hR_card : #R ≤ Fintype.card K ^ r := by
    let W := Submodule.span K (Set.range B.row)
    have hsub : (R : Set (Fin n → K)) ⊆ (W : Set (Fin n → K)) := by
      intro b hb
      rw [mem_coe, mem_image] at hb
      obtain ⟨i, -, rfl⟩ := hb
      exact Submodule.subset_span ⟨i, rfl⟩
    have _ : Fintype W := Fintype.ofFinite W
    calc #R = Set.ncard (R : Set (Fin n → K)) := (Set.ncard_coe_finset R).symm
      _ ≤ Set.ncard (W : Set (Fin n → K)) := Set.ncard_le_ncard hsub
      _ = Nat.card W := rfl
      _ = Fintype.card K ^ Module.finrank K W := by
          rw [@Nat.card_eq_fintype_card W, @Module.card_eq_pow_finrank K W]
      _ ≤ Fintype.card K ^ r :=
          Nat.pow_le_pow_right Fintype.card_pos (B.finrank_span_range_row.symm ▸ hB)
  let P : (Fin n → K) → Finset (Fin m) := fun b => univ.filter fun i => B i = b
  have hbucket (b : Fin n → K) (hb : b ∈ R) :
      (#(P b) - 1) * d ≤ 2 * ∑ i ∈ P b, hammingDist (G i) b := by
    have hne : (P b).Nonempty := by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hb
      exact ⟨i, mem_filter.2 ⟨mem_univ i, rfl⟩⟩
    obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image (P b) (fun i => hammingDist (G i) b) hne
    have hpair (i : Fin m) (hi : i ∈ (P b).erase i₀) : d ≤ 2 * hammingDist (G i) b := by
      have hine : i ≠ i₀ := ne_of_mem_erase hi
      have hiP : i ∈ P b := mem_of_mem_erase hi
      calc d ≤ hammingDist (G i) (G i₀) := hdist i i₀ hine
        _ ≤ hammingDist (G i) b + hammingDist b (G i₀) := hammingDist_triangle (G i) b (G i₀)
        _ = hammingDist (G i) b + hammingDist (G i₀) b := by rw [hammingDist_comm b (G i₀)]
        _ ≤ 2 * hammingDist (G i) b := by have := hmin i hiP; omega
    calc (#(P b) - 1) * d
        = #((P b).erase i₀) * d := by rw [card_erase_of_mem hi₀]
      _ = ∑ _i ∈ (P b).erase i₀, d := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ (P b).erase i₀, 2 * hammingDist (G i) b := sum_le_sum fun i hi => hpair i hi
      _ ≤ ∑ i ∈ P b, 2 * hammingDist (G i) b := sum_le_sum_of_subset (erase_subset i₀ (P b))
      _ = 2 * ∑ i ∈ P b, hammingDist (G i) b := (mul_sum _ _ _).symm
  have hpartR : R.biUnion P = (univ : Finset (Fin m)) := by
    ext i
    simp only [mem_biUnion, P, mem_filter, mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => ⟨B i, mem_image.2 ⟨i, mem_univ i, rfl⟩, rfl⟩⟩
  have hdisjP : (R : Set (Fin n → K)).PairwiseDisjoint P := by
    intro b₁ _ b₂ _ hne
    refine disjoint_left.2 fun i hi₁ hi₂ => ?_
    exact hne ((mem_filter.1 hi₁).2.symm.trans (mem_filter.1 hi₂).2)
  have hm_eq : ∑ b ∈ R, #(P b) = m := by
    have := congrArg Finset.card hpartR
    rwa [card_biUnion hdisjP, card_univ, Fintype.card_fin] at this
  have hsub_sum : m - #R ≤ ∑ b ∈ R, (#(P b) - 1) := by
    have hle : ∑ b ∈ R, #(P b) ≤ (∑ b ∈ R, (#(P b) - 1)) + ∑ _b ∈ R, 1 := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun b _ => by omega
    rw [sum_const, smul_eq_mul, mul_one, hm_eq] at hle
    omega
  have htot : ∑ b ∈ R, ∑ i ∈ P b, hammingDist (G i) b = ∑ i : Fin m, hammingDist (G i) (B i) := by
    have hcongr : ∑ b ∈ R, ∑ i ∈ P b, hammingDist (G i) b =
        ∑ b ∈ R, ∑ i ∈ P b, hammingDist (G i) (B i) :=
      sum_congr rfl fun b _ => sum_congr rfl fun i hi => by
        have hBi : B i = b := (mem_filter.1 hi).2
        rw [hBi]
    rw [hcongr, ← sum_biUnion hdisjP, hpartR]
  calc (m - Fintype.card K ^ r) * d
      ≤ (m - #R) * d := Nat.mul_le_mul_right d (Nat.sub_le_sub_left hR_card m)
    _ ≤ (∑ b ∈ R, (#(P b) - 1)) * d := Nat.mul_le_mul_right d hsub_sum
    _ = ∑ b ∈ R, (#(P b) - 1) * d := sum_mul _ _ _
    _ ≤ ∑ b ∈ R, 2 * ∑ i ∈ P b, hammingDist (G i) b := sum_le_sum fun b hb => hbucket b hb
    _ = 2 * ∑ i : Fin m, hammingDist (G i) (B i) := by rw [← mul_sum, htot]

/-- Stack `k` vertical copies of an `m × n` matrix `G` in the first `k * m` rows of an `N × n`
matrix, padding any remaining rows with `0`. -/
@[expose] def stackRows {m n : ℕ} {α : Type*} [Zero α] (k N : ℕ) (G : Matrix (Fin m) (Fin n) α) :
    Matrix (Fin N) (Fin n) α :=
  of fun i j =>
    if hm : 0 < m ∧ i.val < k * m then
      G ⟨i.val % m, Nat.mod_lt _ hm.1⟩ j
    else 0

/-- **Vertical stacking multiplies rigidity.** If `k * m ≤ N`, stacking `k` vertical
copies of `G` in an `N × n` matrix has rigidity at least `k * G.rigidity r`. -/
theorem mul_rigidity_le_stackRows {m n : ℕ} {K : Type*} [Field K] {k N : ℕ} (hkN : k * m ≤ N)
    (G : Matrix (Fin m) (Fin n) K) (r : ℕ) :
    k * G.rigidity r ≤ (stackRows k N G).rigidity r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : G.rigidity r = 0 := by
      have := G.rigidity_le_card r
      simp only [Fintype.card_fin, zero_mul, Nat.le_zero] at this
      exact this
    simp only [h0, mul_zero, zero_le]
  let emb : Fin k → Fin m → Fin N := fun t u =>
    ⟨t.val * m + u.val, by nlinarith [t.isLt, u.isLt]⟩
  have hinj (t : Fin k) : Function.Injective (emb t) := fun u₁ u₂ h => by
    have hv := congrArg Fin.val h
    dsimp only [emb] at hv
    exact Fin.ext (by omega)
  have hdisj : ∀ t₁ t₂ : Fin k, t₁ ≠ t₂ → ∀ u₁ u₂ : Fin m, emb t₁ u₁ ≠ emb t₂ u₂ := by
    intro t₁ t₂ hne u₁ u₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [emb] at hv
    have ht : t₁.val = t₂.val := by nlinarith [u₁.isLt, u₂.isLt]
    exact hne (Fin.ext ht)
  have hsub (t : Fin k) : (stackRows k N G).submatrix (emb t) id = G := by
    ext u j
    simp only [submatrix_apply, id_eq, stackRows, of_apply, emb]
    have hlt : t.val * m + u.val < k * m := by nlinarith [t.isLt, u.isLt]
    have hcond : 0 < m ∧ t.val * m + u.val < k * m := ⟨hm, hlt⟩
    simp only [hcond, and_self, ↓reduceDIte]
    have hmod : (t.val * m + u.val) % m = u.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
    exact congrArg (fun idx => G idx j) (Fin.ext hmod)
  calc k * G.rigidity r
      = ∑ t : Fin k, ((stackRows k N G).submatrix (emb t) id).rigidity r := by
          simp only [hsub, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ (stackRows k N G).rigidity r :=
        sum_submatrix_rigidity_rows_le (stackRows k N G) emb hinj hdisj r

/-! ### Section 2: Explicit square `ZMod 2` Justesen matrix family -/

/-- Row count `n_in = (16 * s) * 2 ^ (16 * s - 1) = 8 * s * 2 ^ (16 * s)` of the scale-`s` Justesen
generator matrix. -/
@[expose] def justesenInDim (s : ℕ) : ℕ :=
  2 ^ (16 * s - 1) * (16 * s)

/-- Block length and square matrix dimension `N = 32 * s * (2 ^ (16 * s) - 1)` of the scale-`s`
Justesen matrix family. -/
@[expose] def justesenDim (s : ℕ) : ℕ :=
  (2 ^ (16 * s) - 1) * (2 * (16 * s))

/-- Nonzero elements of `BinaryField b` indexed by `Fin (2 ^ b - 1)` via positive bit patterns. -/
private noncomputable def binaryFieldUnitEquiv {b : ℕ} (hb : b ≠ 0) :
    Fin (2 ^ b - 1) ≃ (BinaryField b)ˣ where
  toFun i :=
    Units.mk0 ((BinaryField.equivBits hb).symm
      ((BitString.equivFin b).symm ⟨i.val + 1, by have := i.isLt; omega⟩)) (by
      intro h
      have h1 := congrArg (fun x => ((BitString.equivFin b) (BinaryField.equivBits hb x)).val) h
      have h0 : ((BitString.equivFin b) (BinaryField.equivBits hb 0)).val = 0 := by
        rw [map_zero]
        exact BitString.val_equivFin_false b
      rw [AddEquiv.apply_symm_apply, Equiv.apply_symm_apply, h0] at h1
      dsimp only at h1
      omega)
  invFun u :=
    let r := BitString.equivFin b (BinaryField.equivBits hb u)
    ⟨r.val - 1, by
      have hr := r.isLt
      have hpos : 0 < r.val := Nat.pos_of_ne_zero fun h => u.ne_zero <|
        (BinaryField.equivBits hb).injective <| (BitString.equivFin b).injective <| Fin.ext <| by
          rw [map_zero]
          exact h.trans (BitString.val_equivFin_false b).symm
      omega⟩
  left_inv i := by
    apply Fin.ext
    simp only [Units.val_mk0, AddEquiv.apply_symm_apply, Equiv.apply_symm_apply,
      Nat.add_sub_cancel]
  right_inv u := by
    apply Units.ext
    simp only [Units.val_mk0]
    set r := BitString.equivFin b (BinaryField.equivBits hb u)
    have hpos : 0 < r.val := Nat.pos_of_ne_zero fun h => u.ne_zero <|
      (BinaryField.equivBits hb).injective <| (BitString.equivFin b).injective <| Fin.ext <| by
        rw [map_zero]
        exact h.trans (BitString.val_equivFin_false b).symm
    have hfin : (⟨r.val - 1 + 1, by have := r.isLt; omega⟩ : Fin (2 ^ b)) = r :=
      Fin.ext (by dsimp only; omega)
    rw [hfin]
    simp only [r, Equiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- Coordinate equivalence between `Fin (justesenDim s)` and Justesen codeword coordinates
`(BinaryField (16 * s))ˣ × (Fin 2 × Fin (16 * s))` for `s ≥ 1`. -/
private noncomputable def justesenCoordEquiv {s : ℕ} (hs : 1 ≤ s) :
    Fin (justesenDim s) ≃ (BinaryField (16 * s))ˣ × (Fin 2 × Fin (16 * s)) :=
  have hb : 16 * s ≠ 0 := by omega
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr (binaryFieldUnitEquiv hb) finProdFinEquiv.symm)

/-- Row-index equivalence between `(k, t)` and `Fin (justesenInDim s)`. -/
private def justesenInEquiv (s : ℕ) :
    Fin (2 ^ (16 * s - 1)) × Fin (16 * s) ≃ Fin (justesenInDim s) :=
  finProdFinEquiv

/-- Generator matrix of the scale-`s` Justesen code over `ZMod 2`: for `s ≥ 1`, row `(k, t)` (under
`finProdFinEquiv : Fin (2 ^ (16 s - 1)) × Fin (16 s) ≃ Fin (justesenInDim s)`) is the Justesen
encoding of the monomial evaluation `u ↦ e_t * u ^ k` in `BinaryField (16 * s)`. -/
noncomputable def justesenGenMatrix (s : ℕ) :
    Matrix (Fin (justesenInDim s)) (Fin (justesenDim s)) (ZMod 2) :=
  if hs : 1 ≤ s then
    have hb : 16 * s ≠ 0 := by omega
    let φ := BinaryField.equivBits hb
    of fun i j =>
      let (k, t) := (justesenInEquiv s).symm i
      let c : (BinaryField (16 * s))ˣ → BinaryField (16 * s) := fun u =>
        φ.symm (Pi.single t true) * (u : BinaryField (16 * s)) ^ k.val
      BitString.bitEquiv.symm (justesen φ c (justesenCoordEquiv hs j))
  else 0

/-- **Explicit square `ZMod 2` Justesen matrix (`N × N`, `N = 32 s · (2 ^ (16 s) - 1)`):** stacks
three vertical copies of `justesenGenMatrix s` and pads the remaining `N - 3 * n_in` rows with `0`.
-/
noncomputable def justesenSquareMatrix (s : ℕ) :
    Matrix (Fin (justesenDim s)) (Fin (justesenDim s)) (ZMod 2) :=
  stackRows 3 (justesenDim s) (justesenGenMatrix s)

/-- Unfolding lemma for `justesenSquareMatrix`. -/
theorem justesenSquareMatrix_eq (s : ℕ) :
    justesenSquareMatrix s = stackRows 3 (justesenDim s) (justesenGenMatrix s) := by rfl

/-- `justesen φ` is additive (with `Bool`'s `xor` addition from `BooleanRing Bool`). -/
private theorem justesen_add {F : Type*} [Field F] {b : ℕ} (φ : F ≃+ BitString b)
    (c₁ c₂ : Fˣ → F) : justesen φ (c₁ + c₂) = justesen φ c₁ + justesen φ c₂ := by
  funext ⟨u, h, t⟩
  have hsub := wozencraft_sub φ (u : F) (c₁ u + c₂ u) (c₂ u)
  rw [add_sub_cancel_right] at hsub
  have h1 : justesen φ (c₁ + c₂) (u, (h, t)) = wozencraft φ (u : F) (c₁ u + c₂ u) (h, t) := rfl
  have h2 : (justesen φ c₁ + justesen φ c₂) (u, (h, t)) =
      wozencraft φ (u : F) (c₁ u) (h, t) + wozencraft φ (u : F) (c₂ u) (h, t) := rfl
  rw [h1, h2]
  have hbool : ∀ x y : Bool, x - y = x + y := by decide
  have hpt := congrFun hsub (h, t)
  simp only [Pi.sub_apply, hbool] at hpt
  have : wozencraft φ (u : F) (c₁ u + c₂ u) (h, t) + wozencraft φ (u : F) (c₂ u) (h, t) +
      wozencraft φ (u : F) (c₂ u) (h, t) =
      wozencraft φ (u : F) (c₁ u) (h, t) + wozencraft φ (u : F) (c₂ u) (h, t) := by
    rw [← hpt]
  have hcancel : ∀ a b : Bool, a + b + b = a := by decide
  rwa [hcancel] at this

private theorem justesen_zero {F : Type*} [Field F] {b : ℕ} (φ : F ≃+ BitString b) :
    justesen φ 0 = 0 := by
  have h := justesen_add φ 0 0
  rw [add_zero] at h
  have hc : ∀ x : Fˣ × (Fin 2 × Fin b) → Bool, x = x + x → x = 0 := fun x hx => funext fun p => by
    have hp := congrFun hx p
    simp only [Pi.add_apply, Pi.zero_apply] at hp ⊢
    revert hp
    cases x p <;> decide
  exact hc _ h

/-- Every nonzero `ZMod 2`-linear combination of rows of `justesenGenMatrix s` (`s ≥ 1`) has
Hamming weight at least `(justesenDim s + 127) / 128`. -/
theorem justesenGenMatrix_dist {s : ℕ} (hs : 1 ≤ s) (x : Fin (justesenInDim s) → ZMod 2)
    (hx : x ≠ 0) :
    (justesenDim s + 127) / 128 ≤ hammingNorm (x ᵥ* justesenGenMatrix s) := by
  classical
  have hb : 16 * s ≠ 0 := by omega
  let F := BinaryField (16 * s)
  let φ : F ≃+ BitString (16 * s) := BinaryField.equivBits hb
  let Kdim : ℕ := 2 ^ (16 * s - 1)
  let coeffBits : Fin Kdim → BitString (16 * s) := fun k t =>
    BitString.bitEquiv (x (justesenInEquiv s (k, t)))
  let coeffF : Fin Kdim → F := fun k => φ.symm (coeffBits k)
  let p : F[X] := ∑ k : Fin Kdim, Polynomial.C (coeffF k) * Polynomial.X ^ k.val
  have hbits_sum (k : Fin Kdim) :
      ∑ t : Fin (16 * s),
          (if x (justesenInEquiv s (k, t)) = 1 then φ.symm (Pi.single t true) else 0) =
        coeffF k := by
    apply φ.injective
    rw [map_sum, AddEquiv.apply_symm_apply]
    funext t₀
    simp only [Finset.sum_apply]
    have hterm (t : Fin (16 * s)) :
        φ (if x (justesenInEquiv s (k, t)) = 1 then φ.symm (Pi.single t true) else 0) t₀ =
          if t = t₀ then BitString.bitEquiv (x (justesenInEquiv s (k, t))) else 0 := by
      by_cases hx1 : x (justesenInEquiv s (k, t)) = 1 <;> by_cases htt : t = t₀
      · subst htt
        simp only [hx1, ↓reduceIte, AddEquiv.apply_symm_apply, Pi.single_eq_same]
        rfl
      · simp only [hx1, htt, ↓reduceIte, AddEquiv.apply_symm_apply,
          Pi.single_eq_of_ne (Ne.symm htt)]
      · subst htt
        have hx0 : x (justesenInEquiv s (k, t)) = 0 := by
          generalize x (justesenInEquiv s (k, t)) = z at hx1 ⊢
          decide +revert
        simp only [hx1, ↓reduceIte, map_zero]
        rw [hx0]
        rfl
      · simp only [hx1, htt, ↓reduceIte, map_zero]
        rfl
    simp_rw [hterm]
    rw [sum_eq_single t₀ (fun t _ ht => by simp only [ht, ↓reduceIte])
      (fun h => absurd (mem_univ t₀) h)]
    simp only [↓reduceIte, coeffBits]
  have hvec (j : Fin (justesenDim s)) :
      (x ᵥ* justesenGenMatrix s) j =
        BitString.bitEquiv.symm (justesen φ (fun u : Fˣ => p.eval (u : F))
          (justesenCoordEquiv hs j)) := by
    let jMap : (Fˣ → F) →+ (Fˣ × (Fin 2 × Fin (16 * s)) → Bool) :=
      { toFun := justesen φ
        map_zero' := justesen_zero φ
        map_add' := justesen_add φ }
    have hsum_eq :
        (x ᵥ* justesenGenMatrix s) j =
          ∑ i : Fin Kdim × Fin (16 * s),
            x (justesenInEquiv s i) *
              BitString.bitEquiv.symm
                (justesen φ
                  (fun u : Fˣ => φ.symm (Pi.single i.2 true) * (u : F) ^ i.1.val)
                  (justesenCoordEquiv hs j)) := by
      simp only [vecMul, dotProduct]
      refine (Fintype.sum_equiv (justesenInEquiv s) _ _ fun i => ?_).symm
      simp only [justesenGenMatrix, hs, ↓reduceDIte, of_apply, Equiv.symm_apply_apply]
      rfl
    rw [hsum_eq]
    have hscalar (z : ZMod 2) (w : Bool) :
        z * BitString.bitEquiv.symm w = BitString.bitEquiv.symm (if z = 1 then w else false) := by
      fin_cases z <;> cases w <;> decide
    simp_rw [hscalar]
    rw [← map_sum BitString.bitEquiv.symm]
    congr 1
    have hite (i : Fin Kdim × Fin (16 * s)) :
        (if x (justesenInEquiv s i) = 1 then
            justesen φ (fun u : Fˣ => φ.symm (Pi.single i.2 true) * (u : F) ^ i.1.val)
              (justesenCoordEquiv hs j)
          else false) =
        jMap (fun u : Fˣ =>
          (if x (justesenInEquiv s i) = 1 then φ.symm (Pi.single i.2 true) else 0) *
            (u : F) ^ i.1.val) (justesenCoordEquiv hs j) := by
      split_ifs with h1
      · rfl
      · simp only [zero_mul]
        change false = jMap 0 (justesenCoordEquiv hs j)
        rw [map_zero]
        rfl
    simp_rw [hite]
    change (∑ i : Fin Kdim × Fin (16 * s), jMap _ (justesenCoordEquiv hs j)) = _
    rw [← Finset.sum_apply, ← map_sum jMap, Fintype.sum_prod_type]
    change justesen φ _ (justesenCoordEquiv hs j) = justesen φ _ (justesenCoordEquiv hs j)
    congr 2
    funext u
    simp only [Finset.sum_apply, ← sum_mul, hbits_sum, p]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hp_ne : p ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    let kt : Fin Kdim × Fin (16 * s) := (justesenInEquiv s).symm i
    have hkt : x (justesenInEquiv s kt) ≠ 0 := by
      dsimp only [kt]
      rw [Equiv.apply_symm_apply]
      exact hi
    have hcf : coeffF kt.1 ≠ 0 := by
      intro h0
      have hb0 : coeffBits kt.1 kt.2 = false := by
        have := congrFun (congrArg φ h0) kt.2
        rw [AddEquiv.apply_symm_apply, map_zero] at this
        exact this
      have : x (justesenInEquiv s kt) = 0 := by
        have hbt : BitString.bitEquiv (x (justesenInEquiv s kt)) = BitString.bitEquiv 0 := hb0
        exact BitString.bitEquiv.injective hbt
      exact hkt this
    intro hp0
    have hcoeff : p.coeff kt.1.val = coeffF kt.1 := by
      simp only [p, Polynomial.finsetSum_coeff]
      rw [sum_eq_single kt.1]
      · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      · intro k _ hk
        have hval : kt.1.val ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp only [Polynomial.coeff_C_mul_X_pow, hval, ↓reduceIte]
      · exact fun h => absurd (mem_univ _) h
    rw [hp0, Polynomial.coeff_zero] at hcoeff
    exact hcf hcoeff.symm
  have hp_deg : p.degree < Kdim := by nat_degree
  have hmem_rs : (fun u : Fˣ => p.eval (u : F)) ∈ reedSolomon (fun u : Fˣ => (u : F)) Kdim :=
    eval_mem_reedSolomon _ hp_deg
  have heval_ne : (fun u : Fˣ => p.eval (u : F)) ≠ 0 := by
    intro he0
    have hroots : #{u : Fˣ | p.eval (u : F) = 0} = Fintype.card Fˣ := by
      rw [← card_univ]
      refine congrArg Finset.card (Finset.ext fun u => ?_)
      simp only [mem_filter, mem_univ, true_and]
      exact iff_of_true (congrFun he0 u) trivial
    have hle := card_filter_eval_eq_zero_le (α := fun u : Fˣ => (u : F)) Units.val_injective hp_ne
    rw [hroots] at hle
    have hnd : p.natDegree < Kdim := (Polynomial.natDegree_lt_iff_degree_lt hp_ne).2 hp_deg
    have hcardF : Fintype.card Fˣ = 2 ^ (16 * s) - 1 := by
      rw [Fintype.card_units, BinaryField.card hb]
    have h2 : 2 * Kdim = 2 ^ (16 * s) := by
      dsimp only [Kdim]
      rw [← pow_succ']
      congr 1
      omega
    have hK2 : 2 ≤ Kdim := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 1 ≤ 16 * s - 1)
    omega
  have hc_mem : justesen φ (fun u : Fˣ => p.eval (u : F)) ∈ justesenCode φ Kdim :=
    ⟨_, hmem_rs, rfl⟩
  have hc0_mem : (0 : Fˣ × (Fin 2 × Fin (16 * s)) → Bool) ∈ justesenCode φ Kdim :=
    ⟨0, Submodule.zero_mem _, justesen_zero φ⟩
  have hc_ne : justesen φ (fun u : Fˣ => p.eval (u : F)) ≠ 0 := fun h =>
    heval_ne (justesen_injective φ (h.trans (justesen_zero φ).symm))
  have hmd : (Fintype.card (Fˣ × (Fin 2 × Fin (16 * s))) : ℕ∞) ≤
      128 * (hammingDist (justesen φ fun u : Fˣ => p.eval (u : F)) 0 : ℕ∞) :=
    (card_le_mul_minDist_justesenCode hs φ).trans
      (mul_le_mul_of_nonneg_left (minDist_le_hammingDist hc_mem hc0_mem hc_ne) zero_le)
  have hlen : Fintype.card (Fˣ × (Fin 2 × Fin (16 * s))) = justesenDim s := by
    rw [Fintype.card_prod, Fintype.card_units, BinaryField.card hb, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, justesenDim]
  rw [hlen, ← Nat.cast_ofNat, ← Nat.cast_mul, Nat.cast_le, hammingDist_zero_right] at hmd
  have hwt_eq : hammingNorm (x ᵥ* justesenGenMatrix s) =
      hammingNorm (justesen φ fun u : Fˣ => p.eval (u : F)) := by
    simp only [hammingNorm]
    refine card_bij (fun j _ => justesenCoordEquiv hs j) (fun j hj => ?_)
      (fun _ _ _ _ h => (justesenCoordEquiv hs).injective h) (fun q hq => ?_)
    · rw [mem_filter] at hj ⊢
      refine ⟨mem_univ _, fun hfalse => hj.2 ?_⟩
      rw [hvec j, show justesen φ (fun u : Fˣ => p.eval (u : F)) (justesenCoordEquiv hs j) = false
        from hfalse, BitString.bitEquiv_symm_false]
    · refine ⟨(justesenCoordEquiv hs).symm q, ?_, (justesenCoordEquiv hs).apply_symm_apply q⟩
      rw [mem_filter] at hq ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hvec, (justesenCoordEquiv hs).apply_symm_apply]
      intro h0
      apply hq.2
      have := congrArg BitString.bitEquiv h0
      simpa only [RingEquiv.apply_symm_apply, map_zero] using this
  rw [hwt_eq]
  omega

/-- Dimension bounds for the scale-`s` Justesen family (`s ≥ 1`): `3 * n_in ≤ N ≤ 4 * n_in`. -/
theorem justesenInDim_bounds {s : ℕ} (hs : 1 ≤ s) :
    3 * justesenInDim s ≤ justesenDim s ∧ justesenDim s ≤ 4 * justesenInDim s := by
  have hpow : 2 ^ (16 * s) = 2 * 2 ^ (16 * s - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hge : 2 ≤ 2 ^ (16 * s - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 1 ≤ 16 * s - 1)
  have h1 : 3 * 2 ^ (16 * s - 1) ≤ (2 * 2 ^ (16 * s - 1) - 1) * 2 := by omega
  have h2 : (2 * 2 ^ (16 * s - 1) - 1) * 2 ≤ 4 * 2 ^ (16 * s - 1) := by omega
  dsimp only [justesenInDim, justesenDim]
  rw [hpow]
  refine ⟨?_, ?_⟩
  · calc 3 * (2 ^ (16 * s - 1) * (16 * s))
        = (3 * 2 ^ (16 * s - 1)) * (16 * s) := by ring
      _ ≤ ((2 * 2 ^ (16 * s - 1) - 1) * 2) * (16 * s) := Nat.mul_le_mul_right _ h1
      _ = (2 * 2 ^ (16 * s - 1) - 1) * (2 * (16 * s)) := by ring
  · calc (2 * 2 ^ (16 * s - 1) - 1) * (2 * (16 * s))
        = ((2 * 2 ^ (16 * s - 1) - 1) * 2) * (16 * s) := by ring
      _ ≤ (4 * 2 ^ (16 * s - 1)) * (16 * s) := Nat.mul_le_mul_right _ h2
      _ = 4 * (2 ^ (16 * s - 1) * (16 * s)) := by ring

/-- **Explicit square `ZMod 2` Justesen rigidity for `r + 1 ≤ justesenInDim s / 2`.** For every
`s ≥ 1` and `r + 1 ≤ justesenInDim s / 2`,
`3 * (justesenDim s) ^ 2 ≤ 1024 * (r + 1) * (justesenSquareMatrix s).rigidity r` (superlinear for
`r = o(N)`; note `justesenSquareMatrix s` has rank `≤ justesenInDim s`, so rigidity is `0` for
`r ≥ justesenInDim s`). -/
theorem justesenSquareMatrix_rigidity_allRank {s : ℕ} (hs : 1 ≤ s) {r : ℕ}
    (hr : r + 1 ≤ justesenInDim s / 2) :
    3 * justesenDim s ^ 2 ≤ 1024 * (r + 1) * (justesenSquareMatrix s).rigidity r := by
  obtain ⟨h3le, hle4⟩ := justesenInDim_bounds hs
  have hstack := mul_rigidity_le_stackRows h3le (justesenGenMatrix s) r
  have hcode := linearCode_rigidity_ge_div_mul_dist (justesenGenMatrix s)
    ((justesenDim s + 127) / 128) (justesenGenMatrix_dist hs) r
  have hdiv : justesenInDim s ≤ 2 * (r + 1) * (justesenInDim s / (r + 1)) := by
    have hdm := Nat.div_add_mod (justesenInDim s) (r + 1)
    have hlt := Nat.mod_lt (justesenInDim s) (by omega : 0 < r + 1)
    have hq1 : 2 ≤ justesenInDim s / (r + 1) :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    nlinarith
  have hd : justesenDim s ≤ 128 * ((justesenDim s + 127) / 128) := by omega
  have hR : 3 * (justesenInDim s / (r + 1)) * ((justesenDim s + 127) / 128) ≤
      (justesenSquareMatrix s).rigidity r := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left 3 hcode).trans hstack
  have hN2 : justesenDim s ^ 2 ≤
      1024 * (r + 1) * ((justesenInDim s / (r + 1)) * ((justesenDim s + 127) / 128)) := by
    have hN8 : justesenDim s ≤ 8 * (r + 1) * (justesenInDim s / (r + 1)) := by
      calc justesenDim s ≤ 4 * justesenInDim s := hle4
        _ ≤ 4 * (2 * (r + 1) * (justesenInDim s / (r + 1))) := Nat.mul_le_mul_left 4 hdiv
        _ = 8 * (r + 1) * (justesenInDim s / (r + 1)) := by ring
    calc justesenDim s ^ 2 = justesenDim s * justesenDim s := sq _
      _ ≤ (8 * (r + 1) * (justesenInDim s / (r + 1))) *
            (128 * ((justesenDim s + 127) / 128)) := Nat.mul_le_mul hN8 hd
      _ = 1024 * (r + 1) * ((justesenInDim s / (r + 1)) * ((justesenDim s + 127) / 128)) := by
          ring
  calc 3 * justesenDim s ^ 2
      ≤ 3 * (1024 * (r + 1) *
          ((justesenInDim s / (r + 1)) * ((justesenDim s + 127) / 128))) :=
        Nat.mul_le_mul_left 3 hN2
    _ = 1024 * (r + 1) *
          (3 * (justesenInDim s / (r + 1)) * ((justesenDim s + 127) / 128)) := by ring
    _ ≤ 1024 * (r + 1) * (justesenSquareMatrix s).rigidity r :=
        Nat.mul_le_mul_left _ hR

/-- **Explicit square `ZMod 2` Justesen rigidity at logarithmic rank.** For every
`s ≥ 1` and `r ≤ Nat.log 2 (justesenInDim s) / 2`,
`3 * (justesenDim s) ^ 2 ≤ 2048 * (justesenSquareMatrix s).rigidity r`. -/
theorem justesenSquareMatrix_rigidity_logRank {s : ℕ} (hs : 1 ≤ s) {r : ℕ}
    (hr : r ≤ Nat.log 2 (justesenInDim s) / 2) :
    3 * justesenDim s ^ 2 ≤ 2048 * (justesenSquareMatrix s).rigidity r := by
  obtain ⟨h3le, hle4⟩ := justesenInDim_bounds hs
  have hstack := mul_rigidity_le_stackRows h3le (justesenGenMatrix s) r
  have hpair : ∀ i₁ i₂ : Fin (justesenInDim s), i₁ ≠ i₂ →
      (justesenDim s + 127) / 128 ≤
        hammingDist (justesenGenMatrix s i₁) (justesenGenMatrix s i₂) := by
    intro i₁ i₂ hne
    let x : Fin (justesenInDim s) → ZMod 2 := Pi.single i₁ 1 - Pi.single i₂ 1
    have hx0 : x ≠ 0 := by
      intro hx
      have := congrFun hx i₁
      simp only [x, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero,
        Pi.zero_apply, one_ne_zero] at this
    have hv : x ᵥ* justesenGenMatrix s = justesenGenMatrix s i₁ - justesenGenMatrix s i₂ := by
      rw [sub_vecMul, single_one_vecMul, single_one_vecMul]
      rfl
    rw [← Cslib.ForMathlib.hammingNorm_sub, ← hv]
    exact justesenGenMatrix_dist hs x hx0
  have hbuck := distinctRows_two_mul_rigidity_ge (justesenGenMatrix s)
    ((justesenDim s + 127) / 128) hpair r
  have hcardK : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  rw [hcardK] at hbuck
  have hin_ge : 128 ≤ justesenInDim s := by
    have : 2 ^ 15 ≤ 2 ^ (16 * s - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    dsimp only [justesenInDim]
    nlinarith
  have h2r : 2 ^ r ≤ justesenInDim s / 2 := by
    have hr2 : 2 * r ≤ Nat.log 2 (justesenInDim s) := by omega
    have hp : 2 ^ (2 * r) ≤ justesenInDim s :=
      (Nat.pow_le_pow_right Nat.zero_lt_two hr2).trans
        (Nat.pow_log_le_self 2 (by omega))
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · omega
    · have h2r2 : 2 ≤ 2 ^ r := Nat.pow_le_pow_right Nat.zero_lt_two hrpos
      have hmul : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by rw [← pow_add, two_mul]
      refine (Nat.le_div_iff_mul_le Nat.zero_lt_two).2 ?_
      calc 2 ^ r * 2 ≤ 2 ^ r * 2 ^ r := Nat.mul_le_mul_left _ h2r2
        _ = 2 ^ (2 * r) := hmul
        _ ≤ justesenInDim s := hp
  have hd : justesenDim s ≤ 128 * ((justesenDim s + 127) / 128) := by omega
  have hN8 : justesenDim s ≤ 8 * (justesenInDim s - 2 ^ r) := by omega
  have h6 : 3 * ((justesenInDim s - 2 ^ r) * ((justesenDim s + 127) / 128)) ≤
      2 * (justesenSquareMatrix s).rigidity r := by
    have h1 := Nat.mul_le_mul_left 3 hbuck
    have h2 := Nat.mul_le_mul_left 2 hstack
    dsimp only [justesenSquareMatrix] at *
    omega
  have hN2 : justesenDim s ^ 2 ≤
      1024 * ((justesenInDim s - 2 ^ r) * ((justesenDim s + 127) / 128)) := by
    calc justesenDim s ^ 2 = justesenDim s * justesenDim s := sq _
      _ ≤ (8 * (justesenInDim s - 2 ^ r)) *
            (128 * ((justesenDim s + 127) / 128)) := Nat.mul_le_mul hN8 hd
      _ = 1024 * ((justesenInDim s - 2 ^ r) * ((justesenDim s + 127) / 128)) := by ring
  calc 3 * justesenDim s ^ 2
      ≤ 3 * (1024 * ((justesenInDim s - 2 ^ r) * ((justesenDim s + 127) / 128))) :=
        Nat.mul_le_mul_left 3 hN2
    _ = 1024 * (3 * ((justesenInDim s - 2 ^ r) * ((justesenDim s + 127) / 128))) := by ring
    _ ≤ 1024 * (2 * (justesenSquareMatrix s).rigidity r) := Nat.mul_le_mul_left 1024 h6
    _ = 2048 * (justesenSquareMatrix s).rigidity r := by ring

end Matrix
