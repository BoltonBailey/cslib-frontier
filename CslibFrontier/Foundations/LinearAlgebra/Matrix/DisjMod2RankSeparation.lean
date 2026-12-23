/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerRank
import Mathlib.Tactic.NormNum

/-!
# `DISJ_k` Hadamard Rank Doubling and `MOD_2` / `IP_k` / `DISJ_k` Rank Separation

Elementary linear-algebraic separation of functional truth-table matrices on `Fin k → Bool`
relevant to communication and circuit-locality rank barriers (cf.
[ChenHiraharaOliveiraPichRajgopalSanthanam2020]):

* Submultiplicativity of matrix rank under entrywise (Hadamard) product
  (`Cslib.ForMathlib.Matrix.rank_hadamard_le`): `(A ⊙ B).rank ≤ A.rank * B.rank`.
* Every coordinate `NAND` matrix `nandCoord K k i` has exact rank `2` over every field `K`
  (`Cslib.ForMathlib.Matrix.rank_nandCoord`).
* The prefix disjointness wire `disjPrefix K k m` satisfies the exact binary-`AND` (Hadamard
  entrywise product) recurrence `disjPrefix K k (m + 1) = disjPrefix K k m ⊙ nandCoord K k m`
  (`Cslib.ForMathlib.Matrix.disjPrefix_succ_eq_hadamard`) with exact rank `2 ^ m`
  (`Cslib.ForMathlib.Matrix.rank_disjPrefix`), saturating `Cslib.ForMathlib.Matrix.rank_hadamard_le`
  (`Cslib.ForMathlib.Matrix.rank_disjPrefix_succ_eq_mul`) and strictly breaking rank
  sum-subadditivity for all `m ≥ 2` (`Cslib.ForMathlib.Matrix.rank_disjPrefix_succ_gt_add`).
* Fan-in-`2k` `MOD_2` has constant `𝔽₂` truth-table rank `2` for all `k ≥ 1`
  (`Cslib.ForMathlib.Matrix.rank_mod2Matrix_eq_two`) and signed `{±1}` rank `1` over every field `K`
  (`Cslib.ForMathlib.Matrix.rank_mod2SignedMatrix`), strictly separated from inner product `IP_k` of
  `𝔽₂`-rank `k` (`Cslib.ForMathlib.Matrix.rank_ipMatrix`), signed `{±1}` inner-product
  Sylvester–Hadamard matrix `ipSignedMatrix K k` satisfying `H_kᵀ H_k = 2 ^ k • I`
  (`Cslib.ForMathlib.Matrix.ipSignedMatrix_transpose_mul_self`, rank `2 ^ k` whenever `2 ≠ 0` vs
  rank `1` whenever `2 = 0`), and full-rank `DISJ_k` (`2 < k < 2 ^ k` for `k ≥ 3`,
  `Cslib.ForMathlib.Matrix.rank_mod2_lt_ip_lt_disj`).

## Main definitions

* `Cslib.ForMathlib.Matrix.nandCoord`: coordinate `i` `NAND` gate truth-table matrix `¬(x_i ∧ y_i)`.
* `Cslib.ForMathlib.Matrix.disjPrefix`: prefix disjointness wire matrix `⋀_{i < m} ¬(x_i ∧ y_i)`
  (`m = k` is `DISJ_k`).
* `Cslib.ForMathlib.Matrix.mod2Matrix`: `{0, 1}` fan-in-`2k` `MOD_2` truth-table matrix over
  `ZMod 2`.
* `Cslib.ForMathlib.Matrix.mod2SignedMatrix`: signed `{±1}` fan-in-`2k` `MOD_2` matrix
  `(-1)^{|x| + |y|}`.
* `Cslib.ForMathlib.Matrix.ipMatrix`: `{0, 1}` inner-product matrix `⟨x, y⟩ mod 2` over `ZMod 2`.
* `Cslib.ForMathlib.Matrix.ipSignedMatrix`: signed `{±1}` inner-product (Sylvester–Hadamard) matrix
  `(-1)^{⟨x, y⟩}` on `Fin k → Bool` (a `Fin k → Bool` Kronecker-power reindexing alongside
  `Matrix.sylvesterHadamard` in
  `CslibFrontier/Foundations/LinearAlgebra/Matrix/Rigidity/Hadamard.lean` and
  `Cslib.Communication.signMatrix` in
  `CslibFrontier/Computability/Communication/InnerProductRank.lean`).

## Main results

* `Cslib.ForMathlib.Matrix.rank_hadamard_le`: submultiplicativity of matrix rank under entrywise
  product.
* `Cslib.ForMathlib.Matrix.rank_nandCoord`, `Cslib.ForMathlib.Matrix.rank_disjPrefix`,
  `Cslib.ForMathlib.Matrix.disjPrefix_succ_eq_hadamard`,
  `Cslib.ForMathlib.Matrix.rank_disjPrefix_succ_eq_mul`,
  `Cslib.ForMathlib.Matrix.rank_disjPrefix_succ_gt_add`: exact rank `2 ^ m` and Hadamard
  rank-doubling on `DISJ_k`.
* `Cslib.ForMathlib.Matrix.rank_mod2Matrix_le_two`,
  `Cslib.ForMathlib.Matrix.rank_mod2Matrix_eq_two`,
  `Cslib.ForMathlib.Matrix.rank_mod2SignedMatrix`, `Cslib.ForMathlib.Matrix.rank_ipMatrix`: exact
  `MOD_2` and `IP_k` ranks.
* `Cslib.ForMathlib.Matrix.ipSignedMatrix_transpose_mul_self`,
  `Cslib.ForMathlib.Matrix.rank_ipSignedMatrix_of_two_ne_zero`,
  `Cslib.ForMathlib.Matrix.rank_ipSignedMatrix_of_two_eq_zero`: signed `IP_k` orthogonality and
  characteristic-`2` dichotomy.
* `Cslib.ForMathlib.Matrix.rank_mod2_lt_ip_lt_disj`: strict `𝔽₂`-rank separation chain
  `2 < k < 2 ^ k` for `k ≥ 3`.

## References

* [L. Chen, S. Hirahara, I. C. Oliveira, J. Pich, N. Rajgopal, and R. Santhanam,
  *Beyond Natural Proofs: Hardness Magnification and Locality*
  ][ChenHiraharaOliveiraPichRajgopalSanthanam2020]
-/

@[expose] public section

namespace Cslib.ForMathlib.Matrix

open Finset _root_.Matrix
open scoped Kronecker

/-! ### Hadamard-product rank submultiplicativity -/

/-- Submultiplicativity of matrix rank under entrywise (Hadamard) product:
`A ⊙ B` is a principal submatrix of `A ⊗ₖ B`, so `(A ⊙ B).rank ≤ A.rank * B.rank`. -/
theorem rank_hadamard_le {α β K : Type*} [Field K] [Finite β]
    (A B : Matrix α β K) :
    (of fun i j => A i j * B i j).rank ≤ A.rank * B.rank := by
  have hsub : (of fun i j => A i j * B i j) =
      (A ⊗ₖ B).submatrix (fun i => (i, i)) (fun j => (j, j)) := by
    ext i j
    simp only [of_apply, submatrix_apply, kroneckerMap_apply]
  rw [hsub]
  exact (rank_submatrix_le_of_finite_width _ _ _).trans (rank_kronecker_le A B)

/-! ### Gate and oracle truth-table matrix definitions -/

/-- Coordinate `i` `NAND` gate truth-table matrix `¬(x_i ∧ y_i)` over a field `K`. -/
def nandCoord (K : Type*) [Field K] (k : ℕ) (i : Fin k) :
    Matrix (Fin k → Bool) (Fin k → Bool) K :=
  of fun x y => if !(x i && y i) then 1 else 0

/-- Prefix disjointness wire matrix `⋀_{i < m} ¬(x_i ∧ y_i)` (`m = k` is `DISJ_k`). -/
def disjPrefix (K : Type*) [Field K] (k m : ℕ) :
    Matrix (Fin k → Bool) (Fin k → Bool) K :=
  of fun x y => if ∀ i : Fin k, i.val < m → !(x i && y i) then 1 else 0

/-- Fan-in-`2k` `MOD_2` truth-table matrix over `ZMod 2`. -/
def mod2Matrix (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) (ZMod 2) :=
  of fun x y => (∑ i, if x i then (1 : ZMod 2) else 0) + ∑ i, if y i then 1 else 0

/-- Signed `{±1}` fan-in-`2k` `MOD_2` matrix `(-1)^{|x| + |y|}` over a field `K`. -/
def mod2SignedMatrix (K : Type*) [Field K] (k : ℕ) :
    Matrix (Fin k → Bool) (Fin k → Bool) K :=
  of fun x y => (-1 : K) ^ ((∑ i : Fin k, if x i then 1 else 0) +
    ∑ i : Fin k, if y i then 1 else 0)

/-- Inner-product `{0, 1}` truth-table matrix `IP_k(x, y) = ∑ x_i y_i` over `ZMod 2`. -/
def ipMatrix (k : ℕ) : Matrix (Fin k → Bool) (Fin k → Bool) (ZMod 2) :=
  of fun x y => ∑ i : Fin k, if x i && y i then (1 : ZMod 2) else 0

/-- Signed `{±1}` inner-product (Sylvester–Hadamard) matrix `H_k[x, y] = (-1)^{⟨x, y⟩}` on
`Fin k → Bool` over a field `K`. -/
def ipSignedMatrix (K : Type*) [Field K] (k : ℕ) :
    Matrix (Fin k → Bool) (Fin k → Bool) K :=
  of fun x y => (-1 : K) ^ (∑ i : Fin k, if x i && y i then 1 else 0)

/-! ### Exact `NAND` and `DISJ_k` ranks and binary-`AND` Hadamard doubling -/

private def disj1 (K : Type*) [Field K] : Matrix Bool Bool K :=
  of fun x y => if !(x && y) then 1 else 0

private theorem rank_disj1 (K : Type*) [Field K] : (disj1 K).rank = 2 := by
  have hli : LinearIndependent K (disj1 K).row :=
    Fintype.linearIndependent_iff.mpr fun g hg i => by
      have hT := congrFun hg true
      have hF := congrFun hg false
      simp only [Fintype.sum_bool, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        row_apply, disj1, of_apply, Bool.and_self, Bool.not_true, Bool.false_and, Bool.and_false,
        Bool.not_false, ↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, zero_add] at hT hF
      cases i
      · exact hT
      · rw [hT, add_zero] at hF
        exact hF
  simpa only [Fintype.card_bool] using hli.rank_matrix

/-- Every coordinate `NAND` gate matrix has exact rank `2` over every field `K`. -/
theorem rank_nandCoord (K : Type*) [Field K] (k : ℕ) (i : Fin k) :
    (nandCoord K k i).rank = 2 := by
  have h1 : nandCoord K k i = (disj1 K).submatrix (fun x => x i) (fun y => y i) := rfl
  have h2 : disj1 K = (nandCoord K k i).submatrix (fun b _ => b) (fun b _ => b) := rfl
  rw [← rank_disj1 K]
  exact le_antisymm (h1 ▸ rank_submatrix_le_of_finite_width _ _ _)
    (h2 ▸ rank_submatrix_le_of_finite_width _ _ _)

/-- Exact binary-`AND` (Hadamard entrywise product) recurrence for `disjPrefix`. -/
theorem disjPrefix_succ_eq_hadamard (K : Type*) [Field K] {k m : ℕ} (hm : m < k) :
    disjPrefix K k (m + 1) =
      of fun x y => disjPrefix K k m x y * nandCoord K k ⟨m, hm⟩ x y := by
  ext x y
  simp only [disjPrefix, nandCoord, of_apply]
  have hiff : (∀ i : Fin k, i.val < m + 1 → !(x i && y i)) ↔
      (∀ i : Fin k, i.val < m → !(x i && y i)) ∧ !(x ⟨m, hm⟩ && y ⟨m, hm⟩) :=
    ⟨fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨m, hm⟩ (Nat.lt_succ_self m)⟩,
      fun ⟨a, b⟩ i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (a i)
        (fun e => (Fin.ext e : i = ⟨m, hm⟩) ▸ b)⟩
  simp only [hiff]
  by_cases h1 : ∀ i : Fin k, i.val < m → !(x i && y i)
  · by_cases h2 : !(x ⟨m, hm⟩ && y ⟨m, hm⟩)
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, mul_one]
    · rw [ite_eq_right fun h => h2 h.2, ite_eq_right h2, mul_zero]
  · rw [ite_eq_right fun h => h1 h.1, ite_eq_right h1, zero_mul]

/-- Every prefix `DISJ` wire matrix has exact rank `2 ^ m` over every field `K`. -/
theorem rank_disjPrefix (K : Type*) [Field K] {k m : ℕ} (hm : m ≤ k) :
    (disjPrefix K k m).rank = 2 ^ m := by
  have hkp : ∀ u v : Fin m → Bool, kroneckerPow (disj1 K) m u v =
      if ∀ j : Fin m, !(u j && v j) then 1 else 0 := fun u v => by
    simp only [kroneckerPow_apply, disj1, of_apply]
    split_ifs with hp
    · exact Finset.prod_eq_one fun j _ => ite_eq_left_iff.mpr fun h' => absurd (hp j) h'
    · push Not at hp
      obtain ⟨j, hj⟩ := hp
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (ite_eq_right_iff.mpr fun h' => absurd h' hj)
  let p (x : Fin k → Bool) (j : Fin m) := x ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  let e (u : Fin m → Bool) (i : Fin k) := if h : i.val < m then u ⟨i.val, h⟩ else false
  have h1 : disjPrefix K k m = (kroneckerPow (disj1 K) m).submatrix p p := by
    ext x y
    simp only [disjPrefix, submatrix_apply, of_apply, hkp, p]
    exact if_congr ⟨fun h j => h ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ j.isLt,
      fun h i hi => h ⟨i.val, hi⟩⟩ rfl rfl
  have h2 : kroneckerPow (disj1 K) m = (disjPrefix K k m).submatrix e e := by
    ext u v
    simp only [disjPrefix, submatrix_apply, of_apply, hkp, e]
    exact if_congr
      ⟨fun h i hi => by simp only [hi, ↓reduceDIte]; exact h ⟨i.val, hi⟩,
        fun h j => by
          have := h ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ j.isLt
          simpa only [j.isLt, ↓reduceDIte] using this⟩ rfl rfl
  rw [← rank_disj1 K, ← rank_kroneckerPow]
  exact le_antisymm (h1 ▸ rank_submatrix_le_of_finite_width _ _ _)
    (h2 ▸ rank_submatrix_le_of_finite_width _ _ _)

/-- Binary `AND` on `disjPrefix` saturates `Cslib.ForMathlib.Matrix.rank_hadamard_le` with exact
rank doubling. -/
theorem rank_disjPrefix_succ_eq_mul (K : Type*) [Field K] {k m : ℕ} (hm : m < k) :
    (disjPrefix K k (m + 1)).rank = (disjPrefix K k m).rank * (nandCoord K k ⟨m, hm⟩).rank := by
  rw [rank_disjPrefix K hm, rank_disjPrefix K hm.le, rank_nandCoord, pow_succ]

/-- For every `m ≥ 2`, the `m`-th binary `AND` gate of `DISJ_k` strictly breaks rank
sum-subadditivity (`2 ^ m + 2 < 2 ^ (m + 1)`). -/
theorem rank_disjPrefix_succ_gt_add (K : Type*) [Field K] {k m : ℕ} (hm2 : 2 ≤ m) (hm : m < k) :
    (disjPrefix K k m).rank + (nandCoord K k ⟨m, hm⟩).rank < (disjPrefix K k (m + 1)).rank := by
  rw [rank_disjPrefix K hm.le, rank_nandCoord, rank_disjPrefix K hm, pow_succ]
  have h4 : 4 ≤ 2 ^ m := (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) hm2
  omega

/-! ### Exact `MOD_2`, `IP_k`, and Sylvester–Hadamard ranks -/

/-- The `{0, 1}` fan-in-`2k` `MOD_2` truth-table matrix has `𝔽₂`-rank at most `2`. -/
theorem rank_mod2Matrix_le_two (k : ℕ) : (mod2Matrix k).rank ≤ 2 := by
  let p (x : Fin k → Bool) : ZMod 2 := ∑ i, if x i then 1 else 0
  have hs : mod2Matrix k = vecMulVec p (fun _ => 1) + vecMulVec (fun _ => 1) p := by
    ext x y
    simp only [mod2Matrix, Matrix.add_apply, of_apply, vecMulVec_apply, mul_one, one_mul, p]
  exact hs ▸ (Cslib.ForMathlib.Matrix.rank_add_le _ _).trans
    (Nat.add_le_add (rank_vecMulVec_le _ _) (rank_vecMulVec_le _ _))

/-- Tightness of `MOD_2` `𝔽₂`-rank: exact rank `2` for every `k ≥ 1`. -/
theorem rank_mod2Matrix_eq_two {k : ℕ} (hk : 1 ≤ k) : (mod2Matrix k).rank = 2 := by
  let f : Bool → Fin k → Bool := fun b =>
    if b then Function.update (fun _ => false) ⟨0, hk⟩ true else fun _ => false
  have hs1 : (∑ i : Fin k, if Function.update (fun _ : Fin k => false) ⟨0, hk⟩ true i then
      (1 : ZMod 2) else 0) = 1 := by
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp only [Function.update_self, ↓reduceIte]
    · intro i _ hi
      simp only [Function.update_of_ne hi, Bool.false_eq_true, ↓reduceIte]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hli : LinearIndependent (ZMod 2) ((mod2Matrix k).submatrix f f).row :=
    Fintype.linearIndependent_iff.mpr fun g hg b => by
      have hT := congrFun hg true
      have hF := congrFun hg false
      simp only [Fintype.sum_bool, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        row_apply, submatrix_apply, mod2Matrix, of_apply, f, ↓reduceIte, Bool.false_eq_true,
        Finset.sum_const_zero, hs1, add_zero, zero_add] at hT hF
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, mul_zero, zero_add, mul_one] at hT
      rw [mul_one, mul_zero, add_zero] at hF
      cases b
      · exact hT
      · exact hF
  exact le_antisymm (rank_mod2Matrix_le_two k) <| by
    simpa only [Fintype.card_bool] using
      hli.rank_matrix.ge.trans (rank_submatrix_le_of_finite_width (mod2Matrix k) f f)

/-- Signed `{±1}` fan-in-`2k` `MOD_2` has exact rank `1` over every field `K`. -/
theorem rank_mod2SignedMatrix (K : Type*) [Field K] (k : ℕ) :
    (mod2SignedMatrix K k).rank = 1 := by
  let u (x : Fin k → Bool) : K := (-1 : K) ^ (∑ i : Fin k, if x i then 1 else 0)
  have houter : mod2SignedMatrix K k = vecMulVec u u := by
    ext x y
    simp only [mod2SignedMatrix, of_apply, vecMulVec_apply, pow_add, u]
  have hle : (mod2SignedMatrix K k).rank ≤ 1 := houter ▸ rank_vecMulVec_le u u
  have hne : mod2SignedMatrix K k ≠ 0 := fun hz => by
    have h0 := congrFun (congrFun hz (fun _ => false)) (fun _ => false)
    simp only [mod2SignedMatrix, of_apply, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
      add_zero, pow_zero, Matrix.zero_apply, one_ne_zero] at h0
  have hpos : 0 < (mod2SignedMatrix K k).rank :=
    Nat.pos_of_ne_zero fun hr => hne (rank_eq_zero_iff.mp hr)
  omega

/-- The `{0, 1}` inner-product matrix `IP_k` over `ZMod 2` has exact rank `k`. -/
theorem rank_ipMatrix (k : ℕ) : (ipMatrix k).rank = k := by
  let A : Matrix (Fin k → Bool) (Fin k) (ZMod 2) := of fun x i => if x i then 1 else 0
  have hmul : ipMatrix k = A * Aᵀ := by
    ext x y
    simp only [ipMatrix, of_apply, Matrix.mul_apply, transpose_apply, A]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i <;> cases y i <;> decide
  have hle : (ipMatrix k).rank ≤ k := by
    rw [hmul]
    exact (rank_mul_le_left A Aᵀ).trans
      (by simpa only [Fintype.card_fin] using rank_le_card_width A)
  let e : Fin k → (Fin k → Bool) := fun i j => decide (j = i)
  have hsub : (ipMatrix k).submatrix e e = (1 : Matrix (Fin k) (Fin k) (ZMod 2)) := by
    ext i j
    simp only [submatrix_apply, ipMatrix, of_apply, Matrix.one_apply, e]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, decide_true, Bool.and_self]
      · simp only [hij, ↓reduceIte, decide_true, Bool.true_and, decide_eq_true_eq]
    · intro l _ hli
      simp only [decide_eq_false hli, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have hge : k ≤ (ipMatrix k).rank :=
    calc k = (1 : Matrix (Fin k) (Fin k) (ZMod 2)).rank := by
          simp only [rank_one, Fintype.card_fin]
      _ = ((ipMatrix k).submatrix e e).rank := by rw [hsub]
      _ ≤ (ipMatrix k).rank := rank_submatrix_le_of_finite_width _ _ _
  exact le_antisymm hle hge

private def had1 (K : Type*) [Field K] : Matrix Bool Bool K :=
  of fun x y => if x && y then -1 else 1

private theorem ipSignedMatrix_eq_kroneckerPow (K : Type*) [Field K] (k : ℕ) :
    ipSignedMatrix K k = kroneckerPow (had1 K) k := by
  ext x y
  simp only [ipSignedMatrix, kroneckerPow_apply, had1, of_apply]
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases x i <;> cases y i <;> simp only [Bool.false_and, Bool.and_false, Bool.and_self,
    Bool.false_eq_true, ↓reduceIte, pow_zero, pow_one]

/-- Exact orthogonality `H_kᵀ * H_k = 2 ^ k • I` of the signed `{±1}` inner-product
(Sylvester–Hadamard) matrix over every field `K`. -/
theorem ipSignedMatrix_transpose_mul_self (K : Type*) [Field K] (k : ℕ) :
    (ipSignedMatrix K k)ᵀ * ipSignedMatrix K k =
      ((2 : K) ^ k) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) K) := by
  have h1 : (had1 K)ᵀ * had1 K = (2 : K) • (1 : Matrix Bool Bool K) := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, had1, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fintype.sum_bool]
    cases a <;> cases b <;> simp only [Bool.false_and, Bool.and_false, Bool.and_self,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_one, mul_neg, neg_neg,
      mul_zero] <;> ring
  rw [ipSignedMatrix_eq_kroneckerPow, transpose_kroneckerPow, ← kroneckerPow_mul, h1,
    kroneckerPow_smul, kroneckerPow_one_matrix]

/-- Over any field `K` with `2 ≠ 0` (such as `ℚ` or `ZMod 3`), `ipSignedMatrix K k` has full
rank `2 ^ k`. -/
theorem rank_ipSignedMatrix_of_two_ne_zero (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (k : ℕ) :
    (ipSignedMatrix K k).rank = 2 ^ k := by
  have hli : LinearIndependent K (had1 K).row :=
    Fintype.linearIndependent_iff.mpr fun g hg i => by
      have hF := congrFun hg false
      have hT := congrFun hg true
      simp only [Fintype.sum_bool, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        row_apply, had1, of_apply, Bool.and_false, Bool.false_and, Bool.and_self,
        Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg] at hF hT
      have hgF : (2 : K) * g false = 0 := by
        calc (2 : K) * g false = (g true + g false) + (-g true + g false) := by ring
          _ = 0 + 0 := by rw [hF, hT]
          _ = 0 := add_zero 0
      have h0 : g false = 0 := (mul_eq_zero.mp hgF).resolve_left h2
      cases i
      · exact h0
      · rw [h0, add_zero] at hF
        exact hF
  have hr1 : (had1 K).rank = 2 := by simpa only [Fintype.card_bool] using hli.rank_matrix
  rw [ipSignedMatrix_eq_kroneckerPow, rank_kroneckerPow, hr1]

/-- Over any field `K` of characteristic `2` (`(2 : K) = 0`, such as `ZMod 2`), `-1 = 1` so
`ipSignedMatrix K k` collapses to the all-ones matrix of rank `1`. -/
theorem rank_ipSignedMatrix_of_two_eq_zero (K : Type*) [Field K] (h2 : (2 : K) = 0) (k : ℕ) :
    (ipSignedMatrix K k).rank = 1 := by
  have hm1 : (-1 : K) = 1 := eq_of_sub_eq_zero <| by
    have h11 : (1 : K) + 1 = 0 := by simpa only [one_add_one_eq_two] using h2
    calc (-1 : K) - 1 = -((1 : K) + 1) := by ring
      _ = 0 := by rw [h11, neg_zero]
  have hall : ipSignedMatrix K k = vecMulVec (fun _ => (1 : K)) (fun _ => 1) := by
    ext x y
    simp only [ipSignedMatrix, of_apply, vecMulVec_apply, hm1, one_pow, mul_one]
  have hle : (ipSignedMatrix K k).rank ≤ 1 := hall ▸ rank_vecMulVec_le _ _
  have hne : ipSignedMatrix K k ≠ 0 := fun hz => by
    have h0 := congrFun (congrFun hz (fun _ => false)) (fun _ => false)
    rw [hall] at h0
    simp only [vecMulVec_apply, mul_one, Matrix.zero_apply, one_ne_zero] at h0
  have hpos : 0 < (ipSignedMatrix K k).rank :=
    Nat.pos_of_ne_zero fun hr => hne (rank_eq_zero_iff.mp hr)
  omega

/-! ### Strict `𝔽₂`-rank separation chain -/

/-- Strict `𝔽₂`-rank separation chain `2 < k < 2 ^ k` for `MOD_2`, `IP_k`, and `DISJ_k`
at every `k ≥ 3` (cf. [ChenHiraharaOliveiraPichRajgopalSanthanam2020]). -/
theorem rank_mod2_lt_ip_lt_disj {k : ℕ} (hk : 3 ≤ k) :
    (mod2Matrix k).rank < (ipMatrix k).rank ∧
      (ipMatrix k).rank < (disjPrefix (ZMod 2) k k).rank := by
  rw [rank_mod2Matrix_eq_two (by omega), rank_ipMatrix, rank_disjPrefix (ZMod 2) le_rfl]
  exact ⟨by omega, Nat.lt_two_pow_self⟩

end Cslib.ForMathlib.Matrix
