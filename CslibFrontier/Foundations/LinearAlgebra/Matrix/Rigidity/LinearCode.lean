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
import CslibFrontier.Foundations.Data.Code.Justesen
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.Linarith

/-!
# Linear-code matrix rigidity and explicit square `ZMod 2` Justesen rigidity

This module derives lower bounds on Valiant's matrix rigidity (`Matrix.rigidity`) from linear-code
minimum distance and minimum pairwise row distance, and instantiates them on Justesen codes
[Justesen1972] over `BinaryField (16 * s)` to construct an unconditional, explicit infinite family
of square `ZMod 2` matrices (`rank ≤ n_in ≤ N / 3`) with rigidity `Ω(N ^ 2 / r)` for target ranks
`r + 1 ≤ n_in / 2` (superlinear for `r = o(N)`) and `Ω(N ^ 2)` at logarithmic rank.

1. **Disjoint-submatrix, linear-code, and distinct-rows rigidity bounds:**
   * `Cslib.ForMathlib.Matrix.sum_submatrix_rigidity_le` and
     `Cslib.ForMathlib.Matrix.sum_submatrix_rigidity_rows_le`: pairwise cell-disjoint (and
     row-disjoint) submatrices have additive rigidity.
   * `Cslib.ForMathlib.Matrix.linearCode_rigidity_ge_div_mul_dist`: if every nonzero left linear
     combination `x ᵥ* G` of an `m × n` generator matrix `G` over a field `K` has Hamming weight at
     least `d`, then `(m / (r + 1)) * d ≤ G.rigidity r` for every `r` (every `(r + 1)`-row block of
     a rank-`≤ r` approximation `B` has a nontrivial left-kernel vector).
   * `Cslib.ForMathlib.Matrix.distinctRows_two_mul_rigidity_ge`: over a finite field `K`, if every
     pair of distinct rows of `G` has Hamming distance at least `d`, then
     `(m - Fintype.card K ^ r) * d ≤ 2 * G.rigidity r` (choosing in each equal-row fiber of `B` the
     row minimizing `hammingDist (G i) b` avoids any alphabet-dependent Plotkin bound).
   * `Cslib.ForMathlib.Matrix.mul_rigidity_le_stackRows`: stacking `k` vertical copies of `G` inside
     an `N × n` zero-padded matrix (`k * m ≤ N`) multiplies rigidity by at least `k`.
2. **Explicit square `ZMod 2` Justesen matrix family (`s ≥ 1`):**
   * `Cslib.ForMathlib.Matrix.justesenGenMatrix s` (`8 s · 2 ^ (16 s)` rows by
     `N = 32 s · (2 ^ (16 s) - 1)` columns) and
     `Cslib.ForMathlib.Matrix.justesenSquareMatrix s : Matrix (Fin N) (Fin N) (ZMod 2)` (three
     stacked vertical copies of `justesenGenMatrix s`, zero-padded to `N` rows since
     `3 * n_in ≤ N`).
   * `Cslib.ForMathlib.Matrix.justesenSquareMatrix_rigidity_allRank`:
     `3 * N ^ 2 ≤ 1024 * (r + 1) * R` for `r + 1 ≤ n_in / 2`.
   * `Cslib.ForMathlib.Matrix.justesenSquareMatrix_rigidity_logRank`: `3 * N ^ 2 ≤ 2048 * R` for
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

* `Cslib.ForMathlib.Matrix.stackRows`: vertical repetition of an `m × n` matrix `k` times inside
  `N × n`, zero-padded.
* `Cslib.ForMathlib.Matrix.justesenInDim`, `Cslib.ForMathlib.Matrix.justesenDim`: row count
  `8 s · 2 ^ (16 s)` and square dimension `N = 32 s · (2 ^ (16 s) - 1)` of the scale-`s` Justesen
  family.
* `Cslib.ForMathlib.Matrix.justesenGenMatrix`, `Cslib.ForMathlib.Matrix.justesenSquareMatrix`:
  explicit `ZMod 2` generator and square matrices.

## Main results

* `Cslib.ForMathlib.Matrix.sum_submatrix_rigidity_le`,
  `Cslib.ForMathlib.Matrix.sum_submatrix_rigidity_rows_le`,
  `Cslib.ForMathlib.Matrix.exists_vecMul_eq_submatrix_of_injective`
* `Cslib.ForMathlib.Matrix.linearCode_rigidity_ge_div_mul_dist`
* `Cslib.ForMathlib.Matrix.distinctRows_two_mul_rigidity_ge`
* `Cslib.ForMathlib.Matrix.mul_rigidity_le_stackRows`
* `Cslib.ForMathlib.Matrix.justesenGenMatrix_dist`, `Cslib.ForMathlib.Matrix.justesenInDim_bounds`
* `Cslib.ForMathlib.Matrix.justesenSquareMatrix_rigidity_allRank`
* `Cslib.ForMathlib.Matrix.justesenSquareMatrix_rigidity_logRank`

## References

* [J. Friedman, *A note on matrix rigidity*][Friedman1993]
* [J. Justesen, *A class of constructive asymptotically good algebraic codes*][Justesen1972]
* [S. V. Lokam, *Complexity lower bounds using linear algebra*][Lokam2009]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Finset Cslib Cslib.Code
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
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  have := fun t => Fintype.ofFinite (ι t)
  have := fun t => Fintype.ofFinite (ν t)
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq A r
  let blk (t : κ) : Finset (m × n) :=
    (univ.filter fun p : ι t × ν t => A (row t p.1) (col t p.2) ≠ B (row t p.1) (col t p.2)).image
      fun p => (row t p.1, col t p.2)
  rw [← hAB, diffCount_eq_card_filter]
  calc ∑ t, (A.submatrix (row t) (col t)).rigidity r
      ≤ ∑ t, #(blk t) := sum_le_sum fun t _ =>
        (rigidity_le ((rank_submatrix_le_of_finite_width B (row t) (col t)).trans hB)).trans <| by
          rw [diffCount_eq_card_filter, card_image_of_injective _ (hinj t)]
          exact le_rfl
    _ = #(univ.biUnion blk) := (card_biUnion fun t₁ _ t₂ _ hne =>
        disjoint_left.2 fun q h₁ h₂ => by
          obtain ⟨p₁, -, rfl⟩ := mem_image.1 h₁
          obtain ⟨p₂, -, heq⟩ := mem_image.1 h₂
          exact hdisj t₁ t₂ hne p₁ p₂ heq.symm).symm
    _ ≤ #_ := card_le_card fun q hq => by
        obtain ⟨t, -, hqt⟩ := mem_biUnion.1 hq
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hqt
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2⟩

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
  refine (card_le_card fun j hj => ?_).trans card_biUnion_le
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (mem_filter.1 hj).2
  exact mem_biUnion.2 ⟨i, mem_univ i, mem_filter.2 ⟨mem_univ j, right_ne_zero_of_mul hi⟩⟩

/-- Extending a nonzero vector `c : ι → K` by `0` outside an injective row embedding `emb : ι → m`
yields a nonzero `x : m → K` satisfying `x ᵥ* M = c ᵥ* M.submatrix emb id` for every `M`. -/
theorem exists_vecMul_eq_submatrix_of_injective {m n ι : Type*} [Fintype m]
    [Fintype ι] {K : Type*} [Semiring K] {emb : ι → m} (hinj : Function.Injective emb)
    {c : ι → K} (hc0 : c ≠ 0) :
    ∃ x : m → K, x ≠ 0 ∧ ∀ M : Matrix m n K, x ᵥ* M = c ᵥ* M.submatrix emb id := by
  classical
  let x : m → K := fun i => ∑ u : ι, if emb u = i then c u else 0
  refine ⟨x, fun hx => ?_, fun M => funext fun j => ?_⟩
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hc0
    exact hu (by simpa [x, hinj.eq_iff] using congrFun hx (emb u))
  · simp only [vecMul, dotProduct, submatrix_apply, id_eq, x, sum_mul]
    rw [sum_comm]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]

/-- **Linear-code row-block rigidity bound.** If every nonzero left linear combination
`x ᵥ* G` of an `m × n` matrix `G` over a field `K` [DecidableEq K] has Hamming weight at least `d`,
then `(m / (r + 1)) * d ≤ G.rigidity r` for every `r`. -/
theorem linearCode_rigidity_ge_div_mul_dist {m n : ℕ} {K : Type*} [Field K] [DecidableEq K]
    (G : Matrix (Fin m) (Fin n) K) (d : ℕ)
    (hdist : ∀ x : Fin m → K, x ≠ 0 → d ≤ hammingNorm (x ᵥ* G)) (r : ℕ) :
    (m / (r + 1)) * d ≤ G.rigidity r := by
  have hle : m / (r + 1) * (r + 1) ≤ m := Nat.div_mul_le_self m (r + 1)
  let emb (t : Fin (m / (r + 1))) (u : Fin (r + 1)) : Fin m :=
    (finProdFinEquiv (t, u)).castLE hle
  have hinj (t : Fin (m / (r + 1))) : Function.Injective (emb t) := fun _ _ h =>
    (Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective hle h))).2
  have hblock (t : Fin (m / (r + 1))) : d ≤ (G.submatrix (emb t) id).rigidity r := by
    rw [le_rigidity_iff]
    intro B hB
    obtain ⟨c, hc0, hcB⟩ := Matrix.exists_vecMul_eq_zero_of_rank_lt B
      (by simpa only [Fintype.card_fin] using Nat.lt_succ_of_le hB)
    obtain ⟨x, hx0, hxM⟩ := exists_vecMul_eq_submatrix_of_injective (n := Fin n) (hinj t) hc0
    calc d ≤ hammingNorm (x ᵥ* G) := hdist x hx0
      _ = hammingNorm (c ᵥ* (G.submatrix (emb t) id - B)) := by
          rw [vecMul_sub, hcB, sub_zero, hxM G]
      _ ≤ ∑ u, hammingNorm ((G.submatrix (emb t) id - B) u) := hammingNorm_vecMul_le_sum c _
      _ = diffCount (G.submatrix (emb t) id) B := by
          rw [diffCount_eq_sum]
          exact sum_congr rfl fun u _ => Cslib.ForMathlib.hammingNorm_sub _ _
  calc (m / (r + 1)) * d
      = ∑ _t : Fin (m / (r + 1)), d := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ t, (G.submatrix (emb t) id).rigidity r := sum_le_sum fun t _ => hblock t
    _ ≤ G.rigidity r := sum_submatrix_rigidity_rows_le G emb hinj
        (fun _ _ hne _ _ h => hne (Prod.mk.inj (finProdFinEquiv.injective
          (Fin.castLE_injective hle h))).1) r

/-- **`argmin` distinct-rows bucket bound.** Over a finite field `K`, if any two
distinct rows of `G` are at Hamming distance at least `d`, then
`(m - Fintype.card K ^ r) * d ≤ 2 * G.rigidity r`. -/
theorem distinctRows_two_mul_rigidity_ge {m n : ℕ} {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (G : Matrix (Fin m) (Fin n) K) (d : ℕ)
    (hdist : ∀ i₁ i₂ : Fin m, i₁ ≠ i₂ → d ≤ hammingDist (G i₁) (G i₂)) (r : ℕ) :
    (m - Fintype.card K ^ r) * d ≤ 2 * G.rigidity r := by
  classical
  obtain ⟨B, hB, hAB⟩ := exists_rigidity_eq G r
  let rowB : Fin m → Fin n → K := fun i => B i
  let R : Finset (Fin n → K) := univ.image rowB
  let P (b : Fin n → K) : Finset (Fin m) := univ.filter fun i => rowB i = b
  have hmaps : ∀ i ∈ (univ : Finset (Fin m)), rowB i ∈ R := fun i hi => mem_image_of_mem rowB hi
  have hR_card : #R ≤ Fintype.card K ^ r := by
    let W := Submodule.span K (Set.range B.row)
    have _ : Fintype W := Fintype.ofFinite W
    have hsub : (R : Set (Fin n → K)) ⊆ (W : Set (Fin n → K)) := fun b hb => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hb)
      exact Submodule.subset_span ⟨i, rfl⟩
    calc #R = Set.ncard (R : Set (Fin n → K)) := (Set.ncard_coe_finset R).symm
      _ ≤ Nat.card W := Set.ncard_le_ncard hsub
      _ = Fintype.card K ^ Module.finrank K W := by
          rw [@Nat.card_eq_fintype_card W, @Module.card_eq_pow_finrank K W]
      _ ≤ Fintype.card K ^ r :=
          Nat.pow_le_pow_right Fintype.card_pos (B.finrank_span_range_row.symm ▸ hB)
  have hbucket (b : Fin n → K) (hb : b ∈ R) :
      (#(P b) - 1) * d ≤ 2 * ∑ i ∈ P b, hammingDist (G i) (B i) := by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hb
    obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image (P (rowB i)) (fun k => hammingDist (G k) (rowB i))
      ⟨i, mem_filter.2 ⟨mem_univ i, rfl⟩⟩
    calc (#(P (rowB i)) - 1) * d
        = ∑ _k ∈ (P (rowB i)).erase i₀, d := by
            rw [← card_erase_of_mem hi₀, sum_const, smul_eq_mul]
      _ ≤ ∑ k ∈ (P (rowB i)).erase i₀, 2 * hammingDist (G k) (B k) := sum_le_sum fun k hk => by
          have hkP := mem_of_mem_erase hk
          have htri := hammingDist_triangle (G k) (rowB i) (G i₀)
          rw [hammingDist_comm (rowB i) (G i₀)] at htri
          have := hdist k i₀ (ne_of_mem_erase hk)
          have := hmin k hkP
          have hBk : B k = rowB i := (mem_filter.1 hkP).2
          rw [hBk]
          omega
      _ ≤ 2 * ∑ k ∈ P (rowB i), hammingDist (G k) (B k) := by
          rw [mul_sum]
          exact sum_le_sum_of_subset (erase_subset _ _)
  have hsub_sum : m - #R ≤ ∑ b ∈ R, (#(P b) - 1) := by
    have hm : m = ∑ b ∈ R, #(P b) := by
      simpa only [P, card_univ, Fintype.card_fin] using card_eq_sum_card_fiberwise hmaps
    have hle : ∑ b ∈ R, #(P b) ≤ (∑ b ∈ R, (#(P b) - 1)) + #R := by
      rw [card_eq_sum_ones, ← sum_add_distrib]
      exact sum_le_sum fun _ _ => by omega
    omega
  rw [← hAB, diffCount_eq_sum]
  calc (m - Fintype.card K ^ r) * d
      ≤ (∑ b ∈ R, (#(P b) - 1)) * d :=
        Nat.mul_le_mul_right d ((Nat.sub_le_sub_left hR_card m).trans hsub_sum)
    _ = ∑ b ∈ R, (#(P b) - 1) * d := sum_mul _ _ _
    _ ≤ ∑ b ∈ R, 2 * ∑ i ∈ P b, hammingDist (G i) (B i) := sum_le_sum hbucket
    _ = 2 * ∑ i : Fin m, hammingDist (G i) (B i) := by
        dsimp only [P]
        rw [← mul_sum, sum_fiberwise_of_maps_to hmaps]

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
  · have := G.rigidity_le_card r
    simp only [Fintype.card_fin, zero_mul, Nat.le_zero] at this
    simp [this]
  let emb (t : Fin k) (u : Fin m) : Fin N := (finProdFinEquiv (t, u)).castLE hkN
  have hsub (t : Fin k) : (stackRows k N G).submatrix (emb t) id = G := by
    ext u j
    have hlt : (emb t u).val < k * m := (finProdFinEquiv (t, u)).isLt
    simp only [submatrix_apply, id_eq, stackRows, of_apply, hm, hlt, and_self, ↓reduceDIte]
    exact congrArg (fun idx => G idx j)
      (Fin.ext (by simp [emb, finProdFinEquiv, Nat.mod_eq_of_lt u.isLt]))
  calc k * G.rigidity r
      = ∑ t : Fin k, ((stackRows k N G).submatrix (emb t) id).rigidity r := by
          simp only [hsub, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ (stackRows k N G).rigidity r := sum_submatrix_rigidity_rows_le (stackRows k N G) emb
        (fun _ _ _ h => (Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective hkN h))).2)
        (fun _ _ hne _ _ h =>
          hne (Prod.mk.inj (finProdFinEquiv.injective (Fin.castLE_injective hkN h))).1) r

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
  funext ⟨u, j⟩
  simp only [justesen, concat, wozencraft, Pi.add_apply, mul_add]
  split_ifs <;> simp [map_add]

private theorem justesen_zero {F : Type*} [Field F] {b : ℕ} (φ : F ≃+ BitString b) :
    justesen φ 0 = 0 := by
  funext ⟨u, j⟩
  simp only [justesen, concat, wozencraft, Pi.zero_apply, mul_zero]
  split_ifs <;> simp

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
  let coeffBits (k : Fin Kdim) : BitString (16 * s) :=
    fun t => BitString.bitEquiv (x (justesenInEquiv s (k, t)))
  let coeffF (k : Fin Kdim) : F := φ.symm (coeffBits k)
  let p : F[X] := ∑ k : Fin Kdim, Polynomial.C (coeffF k) * Polynomial.X ^ k.val
  have hbits_sum (k : Fin Kdim) :
      ∑ t : Fin (16 * s),
          (if x (justesenInEquiv s (k, t)) = 1 then φ.symm (Pi.single t true) else 0) =
        coeffF k := by
    apply φ.injective
    rw [map_sum, AddEquiv.apply_symm_apply]
    funext t₀
    have hzb (z : ZMod 2) : (if z = 1 then true else (0 : Bool)) = BitString.bitEquiv z := by
      fin_cases z <;> decide
    simp only [Finset.sum_apply, apply_ite φ, AddEquiv.apply_symm_apply, map_zero,
      apply_ite (fun f : BitString (16 * s) => f t₀), Pi.zero_apply, Pi.single_apply]
    rw [sum_eq_single t₀ (fun t _ ht => by simp [Ne.symm ht]) (fun h => absurd (mem_univ t₀) h)]
    simp only [↓reduceIte, coeffBits]
    exact hzb _
  have hvec (j : Fin (justesenDim s)) :
      (x ᵥ* justesenGenMatrix s) j =
        BitString.bitEquiv.symm (justesen φ (fun u : Fˣ => p.eval (u : F))
          (justesenCoordEquiv hs j)) := by
    let jMap : (Fˣ → F) →+ (Fˣ × (Fin 2 × Fin (16 * s)) → Bool) :=
      ⟨⟨justesen φ, justesen_zero φ⟩, justesen_add φ⟩
    have hscalar (z : ZMod 2) (w : Bool) :
        z * BitString.bitEquiv.symm w = BitString.bitEquiv.symm (if z = 1 then w else false) := by
      fin_cases z <;> cases w <;> decide
    have hsum_eq :
        (x ᵥ* justesenGenMatrix s) j =
          ∑ i : Fin Kdim × Fin (16 * s),
            BitString.bitEquiv.symm
              (jMap (fun u : Fˣ =>
                (if x (justesenInEquiv s i) = 1 then φ.symm (Pi.single i.2 true) else 0) *
                  (u : F) ^ i.1.val) (justesenCoordEquiv hs j)) := by
      refine (Fintype.sum_equiv (justesenInEquiv s) _ _ fun i => ?_).symm
      simp only [justesenGenMatrix, hs, ↓reduceDIte, of_apply, Equiv.symm_apply_apply, hscalar]
      congr 1
      split_ifs
      · rfl
      · simp only [zero_mul]
        exact congrFun (justesen_zero φ) (justesenCoordEquiv hs j)
    rw [hsum_eq, ← map_sum BitString.bitEquiv.symm, ← Finset.sum_apply, ← map_sum jMap,
      Fintype.sum_prod_type]
    change BitString.bitEquiv.symm (justesen φ _ _) = _
    congr 2
    funext u
    simp only [Finset.sum_apply, ← sum_mul, hbits_sum, p]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hp_ne : p ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    let kt := (justesenInEquiv s).symm i
    intro hp0
    have hcoeff : p.coeff kt.1.val = coeffF kt.1 := by
      simp [p, ← Fin.ext_iff]
    have hcf : coeffF kt.1 = 0 := by rw [← hcoeff, hp0, Polynomial.coeff_zero]
    have hbt := congrFun (congrArg φ hcf) kt.2
    simp only [coeffF, AddEquiv.apply_symm_apply, map_zero, coeffBits] at hbt
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at hbt
    exact hi (BitString.bitEquiv.injective (hbt.trans BitString.bitEquiv.map_zero.symm))
  have hp_deg : p.degree < Kdim := by nat_degree
  have heval_ne : (fun u : Fˣ => p.eval (u : F)) ≠ 0 := fun he0 => by
    have hle := card_filter_eval_eq_zero_le (α := fun u : Fˣ => (u : F)) Units.val_injective hp_ne
    have hroots : #{u : Fˣ | p.eval (u : F) = 0} = Fintype.card Fˣ := by
      rw [filter_true_of_mem (s := (univ : Finset Fˣ)) fun u _ => by simpa using congrFun he0 u,
        card_univ]
    have hnd : p.natDegree < Kdim := (Polynomial.natDegree_lt_iff_degree_lt hp_ne).2 hp_deg
    have hcardF : Fintype.card Fˣ = 2 ^ (16 * s) - 1 := by
      rw [Fintype.card_units, BinaryField.card hb]
    have h2 : 2 * Kdim = 2 ^ (16 * s) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hK2 : 2 ≤ Kdim := Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 1 ≤ 16 * s - 1)
    omega
  have hmd : (Fintype.card (Fˣ × (Fin 2 × Fin (16 * s))) : ℕ∞) ≤
      128 * (hammingDist (justesen φ fun u : Fˣ => p.eval (u : F)) 0 : ℕ∞) :=
    (card_le_mul_minDist_justesenCode hs φ).trans <|
      mul_le_mul_of_nonneg_left
        (minDist_le_hammingDist ⟨_, eval_mem_reedSolomon _ hp_deg, rfl⟩
          ⟨0, Submodule.zero_mem _, justesen_zero φ⟩
          fun h => heval_ne (justesen_injective φ (h.trans (justesen_zero φ).symm)))
        zero_le
  have hlen : Fintype.card (Fˣ × (Fin 2 × Fin (16 * s))) = justesenDim s := by
    rw [Fintype.card_prod, Fintype.card_units, BinaryField.card hb, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, justesenDim]
  rw [hlen, ← Nat.cast_ofNat, ← Nat.cast_mul, Nat.cast_le, hammingDist_zero_right] at hmd
  have hwt_eq : hammingNorm (x ᵥ* justesenGenMatrix s) =
      hammingNorm (justesen φ fun u : Fˣ => p.eval (u : F)) := by
    simp only [hammingNorm, card_filter, hvec,
      map_ne_zero_iff _ BitString.bitEquiv.symm.injective]
    exact Fintype.sum_equiv (justesenCoordEquiv hs) _ _ fun _ => rfl
  omega

/-- Dimension bounds for the scale-`s` Justesen family (`s ≥ 1`): `3 * n_in ≤ N ≤ 4 * n_in`. -/
theorem justesenInDim_bounds {s : ℕ} (hs : 1 ≤ s) :
    3 * justesenInDim s ≤ justesenDim s ∧ justesenDim s ≤ 4 * justesenInDim s := by
  have hpow : 2 ^ (16 * s) = 2 * 2 ^ (16 * s - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hge : 2 ≤ 2 ^ (16 * s - 1) :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by omega : 1 ≤ 16 * s - 1)
  have h1 : 3 * 2 ^ (16 * s - 1) ≤ (2 * 2 ^ (16 * s - 1) - 1) * 2 := by omega
  have h2 : (2 * 2 ^ (16 * s - 1) - 1) * 2 ≤ 4 * 2 ^ (16 * s - 1) := by omega
  dsimp only [justesenInDim, justesenDim]
  rw [hpow]
  exact ⟨by nlinarith, by nlinarith⟩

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
    have := Nat.div_add_mod (justesenInDim s) (r + 1)
    have := Nat.mod_lt (justesenInDim s) (Nat.succ_pos r)
    have : 2 ≤ justesenInDim s / (r + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).2 (by omega)
    nlinarith
  have hd : justesenDim s ≤ 128 * ((justesenDim s + 127) / 128) := by omega
  have hN8 : justesenDim s ≤ 8 * (r + 1) * (justesenInDim s / (r + 1)) := by nlinarith
  have hN2 : justesenDim s ^ 2 ≤
      1024 * (r + 1) * ((justesenInDim s / (r + 1)) * ((justesenDim s + 127) / 128)) := by
    nlinarith [Nat.mul_le_mul hN8 hd]
  dsimp only [justesenSquareMatrix]
  nlinarith

/-- **Explicit square `ZMod 2` Justesen rigidity at logarithmic rank.** For every
`s ≥ 1` and `r ≤ Nat.log 2 (justesenInDim s) / 2`,
`3 * (justesenDim s) ^ 2 ≤ 2048 * (justesenSquareMatrix s).rigidity r`. -/
theorem justesenSquareMatrix_rigidity_logRank {s : ℕ} (hs : 1 ≤ s) {r : ℕ}
    (hr : r ≤ Nat.log 2 (justesenInDim s) / 2) :
    3 * justesenDim s ^ 2 ≤ 2048 * (justesenSquareMatrix s).rigidity r := by
  obtain ⟨h3le, hle4⟩ := justesenInDim_bounds hs
  have hstack := mul_rigidity_le_stackRows h3le (justesenGenMatrix s) r
  have hpair (i₁ i₂ : Fin (justesenInDim s)) (hne : i₁ ≠ i₂) :
      (justesenDim s + 127) / 128 ≤
        hammingDist (justesenGenMatrix s i₁) (justesenGenMatrix s i₂) := by
    let x : Fin (justesenInDim s) → ZMod 2 := Pi.single i₁ 1 - Pi.single i₂ 1
    have hx0 : x ≠ 0 := fun hx => by simpa [x, hne] using congrFun hx i₁
    have hv : x ᵥ* justesenGenMatrix s = justesenGenMatrix s i₁ - justesenGenMatrix s i₂ := by
      simp [x, sub_vecMul, row]
    rw [← Cslib.ForMathlib.hammingNorm_sub, ← hv]
    exact justesenGenMatrix_dist hs x hx0
  have hbuck := distinctRows_two_mul_rigidity_ge (justesenGenMatrix s)
    ((justesenDim s + 127) / 128) hpair r
  rw [ZMod.card 2] at hbuck
  have hin_ge : 128 ≤ justesenInDim s := by
    have : 2 ^ 15 ≤ 2 ^ (16 * s - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    dsimp only [justesenInDim]
    nlinarith
  have h2r : 2 ^ r ≤ justesenInDim s / 2 := by
    have hp : 2 ^ (2 * r) ≤ justesenInDim s :=
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans (Nat.pow_log_le_self 2 (by omega))
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · omega
    · have : 2 ≤ 2 ^ r := Nat.pow_le_pow_right Nat.zero_lt_two hrpos
      have : 2 ^ r * 2 ^ r = 2 ^ (2 * r) := by rw [← pow_add, two_mul]
      exact (Nat.le_div_iff_mul_le Nat.zero_lt_two).2 (by nlinarith)
  have hd : justesenDim s ≤ 128 * ((justesenDim s + 127) / 128) := by omega
  have hN8 : justesenDim s ≤ 8 * (justesenInDim s - 2 ^ r) := by omega
  have hN2 : justesenDim s ^ 2 ≤
      1024 * ((justesenInDim s - 2 ^ r) * ((justesenDim s + 127) / 128)) := by
    nlinarith [Nat.mul_le_mul hN8 hd]
  dsimp only [justesenSquareMatrix]
  nlinarith

end Cslib.ForMathlib.Matrix
