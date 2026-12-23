/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Model
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.Concentration
import CslibFrontier.Computability.Circuit.Arithmetic.SumROABPPit.MatrixRank
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# General-Width Adjugate Bounds, Block Normalization, and Schur Factorization

This module provides general-width (`w ≥ 1`), all-characteristic matrix-factorization foundations
over arbitrary fields `K` (including finite fields and imperfect positive-characteristic fields),
building on `MatrixRank`, `Matrix.exists_submatrix_det_ne_zero`, and
`rank_list_prod_eq_of_adjacent`:

1. **General-width adjugate, outer-product, and Markov lemmas**: `adjugate_ne_zero_and_rank_one`,
   `pred_le_rank_of_adjugate_ne_zero`, `exists_outer_of_rank_one`, and the trailing-factor
   extension `rank_list_prod_mul_eq_of_adjacent` of the equal-rank Markov lemma.
2. **Sequential block basis normalization** (`exists_sequential_block_normalization`): for any
   chain `B₀, …, B_{s-1} ∈ K^{w × w}` with every `B_j` and the full product of rank `r ≤ w`,
   there exist invertible `P₀, …, P_s ∈ GL_w(K)` with `P_j⁻¹ B_j P_{j+1} = diag(I_r, 0_{w-r})`.
3. **Division-free Schur-complement identity and chain telescoping** (`schur_poly_identity`,
   `schur_chain_prod`): proves `det(I_r + E) • H = G * adj(I_r + E) * F` directly over
   `MvPolynomial (Fin n) K`, and telescopes any Schur-factored matrix chain over any commutative
   ring into `U₀ * (∏ K_j) * V_{s-1}` with adjacent coupling `K_j = I_r + E_j + F_j A_{j+1}`.
4. **Greedy rank-`r` interval decomposition** (`exists_greedy_rank_decomp`): decomposes any
   interval of generic rank `r` into minimal rank-`r` blocks `L_j * M_{q_j}` plus a higher-rank
   tail `R`.

## Main results

* `exists_sequential_block_normalization`: sequential `GL_w(K)` basis normalization transforming
  an equal-rank chain into constant `diagBlock w r` at every factor.
* `schur_poly_identity`: division-free polynomial Schur-complement vanishing
  `det(I_r + E) • H = G * adjugate (I_r + E) * F` for rank-`r` normalized polynomial matrices.
* `schur_chain_prod`: ring-generic telescoping of a normalized rank-`r` chain into adjacent-coupled
  factors `I_r + E_j + F_j * A_{j+1}`.
* `exists_greedy_rank_decomp`: greedy decomposition of any rank-`r` interval into minimal rank-`r`
  blocks `L_j * M_{q_j}` with `genericRank L_j ≥ r + 1` and tail `genericRank R ≥ r + 1`.
-/

public section

open scoped BigOperators Matrix

namespace Cslib.Circuits.Arithmetic.SumROABPPit
open Finset MvPolynomial

/-! ### §1. Rank-1 Outer Product and Equal-Rank Markov Extension -/

/-- Every nonzero matrix of rank `1` factors as an outer product `p * qᵀ`. -/
theorem exists_outer_of_rank_one {K : Type*} [Field K] {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hr : A.rank = 1) :
    ∃ (p : Fin m → K) (q : Fin n → K), A = Matrix.of fun i j => p i * q j := by
  let b := Module.finBasisOfFinrankEq K (LinearMap.range A.mulVecLin)
    (A.finrank_range_mulVecLin.trans hr)
  have hcol (j : Fin n) : A.col j ∈ LinearMap.range A.mulVecLin :=
    ⟨Pi.single j 1, funext fun i => by simp [Matrix.mulVec_single]⟩
  refine ⟨fun i => (b 0).val i, fun j => b.repr ⟨A.col j, hcol j⟩ 0, Matrix.ext fun i j => ?_⟩
  have hi := congrFun (congrArg Subtype.val (b.sum_repr ⟨A.col j, hcol j⟩)) i
  simpa only [Fin.sum_univ_one, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
    Matrix.col_apply, Matrix.of_apply, mul_comm] using hi.symm

/-- Trailing-factor extension of the equal-rank Markov lemma (`rank_list_prod_eq_of_adjacent`):
if `L` is nonempty with every entry and adjacent pair of rank `r`, and `(L.getLast * R).rank = r`,
then `(L.prod * R).rank = r`. -/
theorem rank_list_prod_mul_eq_of_adjacent {K : Type*} [Field K] {w r : ℕ}
    (L : List (Matrix (Fin w) (Fin w) K)) (hne : L ≠ []) (R : Matrix (Fin w) (Fin w) K)
    (hsingle : ∀ A ∈ L, A.rank = r)
    (hadj : ∀ (j : ℕ) (hj : j + 1 < L.length), (L[j] * L[j + 1]).rank = r)
    (htail : (L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) * R).rank =
      r) :
    (L.prod * R).rank = r := by
  set Xm := L[L.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos)
  obtain ⟨_, _, hP_ker⟩ := rank_list_prod_eq_of_adjacent L hne hsingle hadj
  have hcalc (A : Matrix (Fin w) (Fin w) K) :
      (A * R).rank + Module.finrank K
        (LinearMap.ker (A.mulVecLin.domRestrict (LinearMap.range R.mulVecLin))) = R.rank := by
    have hrange : LinearMap.range (A.mulVecLin.domRestrict (LinearMap.range R.mulVecLin)) =
        LinearMap.range (A * R).mulVecLin := by
      ext v
      simp [Matrix.mulVecLin_mul]
    rw [← (A * R).finrank_range_mulVecLin, ← R.finrank_range_mulVecLin, ← hrange]
    exact LinearMap.finrank_range_add_finrank_ker _
  have hkd : LinearMap.ker (L.prod.mulVecLin.domRestrict (LinearMap.range R.mulVecLin)) =
      LinearMap.ker (Xm.mulVecLin.domRestrict (LinearMap.range R.mulVecLin)) :=
    Submodule.ext fun ⟨v, _⟩ => by
      change v ∈ LinearMap.ker L.prod.mulVecLin ↔ v ∈ LinearMap.ker Xm.mulVecLin
      rw [hP_ker]
  have h1 := hcalc L.prod
  have h2 := hcalc Xm
  rw [hkd] at h1
  omega

/-! ### §2. Block Matrix Slices and Sequential Basis Normalization (Lemma 5(1)) -/

/-- The `w × w` block-identity matrix `diag(I_r, 0_{w - r})`. -/
@[expose] def diagBlock {R : Type*} [Zero R] [One R] (w r : ℕ) : Matrix (Fin w) (Fin w) R :=
  Matrix.of fun i j => if i = j ∧ i.val < r then 1 else 0

/-- Top-left `r × r` block of a `w × w` matrix (`r ≤ w`). -/
@[expose] def topLeftBlock {R : Type*} {w r : ℕ} (hrw : r ≤ w) (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => A ⟨i.val, lt_of_lt_of_le i.isLt hrw⟩ ⟨j.val, lt_of_lt_of_le j.isLt hrw⟩

/-- Top-right `r × (w - r)` block of a `w × w` matrix (`r ≤ w`). -/
@[expose] def topRightBlock {R : Type*} {w r : ℕ} (hrw : r ≤ w) (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin r) (Fin (w - r)) R :=
  Matrix.of fun i j => A ⟨i.val, lt_of_lt_of_le i.isLt hrw⟩ ⟨r + j.val, by omega⟩

/-- Bottom-left `(w - r) × r` block of a `w × w` matrix (`r ≤ w`). -/
@[expose] def botLeftBlock {R : Type*} {w r : ℕ} (hrw : r ≤ w) (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin (w - r)) (Fin r) R :=
  Matrix.of fun i j => A ⟨r + i.val, by omega⟩ ⟨j.val, lt_of_lt_of_le j.isLt hrw⟩

/-- Bottom-right `(w - r) × (w - r)` block of a `w × w` matrix (`r ≤ w`). -/
@[expose] def botRightBlock {R : Type*} {w r : ℕ} (hrw : r ≤ w) (A : Matrix (Fin w) (Fin w) R) :
    Matrix (Fin (w - r)) (Fin (w - r)) R :=
  Matrix.of fun i j => A ⟨r + i.val, by omega⟩ ⟨r + j.val, by omega⟩

/-- Vertical block matrix stacking `U : r × k` over `L : (w - r) × k` into `w × k`. -/
@[expose] def colBlock {R : Type*} {w r k : ℕ} (U : Matrix (Fin r) (Fin k) R)
    (L : Matrix (Fin (w - r)) (Fin k) R) : Matrix (Fin w) (Fin k) R :=
  Matrix.of fun i j =>
    if hi : i.val < r then U ⟨i.val, hi⟩ j else L ⟨i.val - r, by omega⟩ j

/-- Horizontal block matrix placing `L : k × r` beside `R' : k × (w - r)` into `k × w`. -/
@[expose] def rowBlock {R : Type*} {w r k : ℕ} (L : Matrix (Fin k) (Fin r) R)
    (R' : Matrix (Fin k) (Fin (w - r)) R) : Matrix (Fin k) (Fin w) R :=
  Matrix.of fun i j =>
    if hj : j.val < r then L i ⟨j.val, hj⟩ else R' i ⟨j.val - r, by omega⟩

private theorem topLeftBlock_diagBlock {R : Type*} [Zero R] [One R] {w r : ℕ} (hrw : r ≤ w) :
    topLeftBlock hrw (diagBlock w r : Matrix (Fin w) (Fin w) R) = 1 := by
  ext a b
  simp [topLeftBlock, diagBlock, Matrix.one_apply, Fin.ext_iff]

private theorem topRightBlock_diagBlock {R : Type*} [Zero R] [One R] {w r : ℕ} (hrw : r ≤ w) :
    topRightBlock hrw (diagBlock w r : Matrix (Fin w) (Fin w) R) = 0 := by
  ext a b
  exact ite_eq_right fun ⟨h, _⟩ => absurd (congrArg Fin.val h) (by dsimp; omega)

private theorem botLeftBlock_diagBlock {R : Type*} [Zero R] [One R] {w r : ℕ} (hrw : r ≤ w) :
    botLeftBlock hrw (diagBlock w r : Matrix (Fin w) (Fin w) R) = 0 := by
  ext a b
  simp only [botLeftBlock, diagBlock, Matrix.of_apply, Matrix.zero_apply]
  exact ite_eq_right fun ⟨_, h⟩ => by omega

private theorem botRightBlock_diagBlock {R : Type*} [Zero R] [One R] {w r : ℕ} (hrw : r ≤ w) :
    botRightBlock hrw (diagBlock w r : Matrix (Fin w) (Fin w) R) = 0 := by
  ext a b
  simp only [botRightBlock, diagBlock, Matrix.of_apply, Matrix.zero_apply]
  exact ite_eq_right fun ⟨_, h⟩ => by omega

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {w r : ℕ} (hrw : r ≤ w)
    (f : Fin w → M) :
    ∑ i : Fin w, f i =
      ∑ t : Fin r, f ⟨t.val, lt_of_lt_of_le t.isLt hrw⟩ +
        ∑ t : Fin (w - r), f ⟨r + t.val, by omega⟩ := by
  let e : Fin r ⊕ Fin (w - r) ≃ Fin w :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hrw))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun t _ => congrArg f (Fin.ext (by simp [e])))
    (Finset.sum_congr rfl fun t _ => congrArg f (Fin.ext (by simp [e])))

private theorem rowBlock_mul_colBlock {R : Type*} [Semiring R] {w r k₁ k₂ : ℕ} (hrw : r ≤ w)
    (A : Matrix (Fin k₁) (Fin r) R) (B : Matrix (Fin k₁) (Fin (w - r)) R)
    (C : Matrix (Fin r) (Fin k₂) R) (D : Matrix (Fin (w - r)) (Fin k₂) R) :
    rowBlock A B * colBlock C D = A * C + B * D := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, rowBlock, colBlock, Matrix.of_apply]
  rw [sum_fin_split hrw]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by simp [t.isLt]
  · exact Finset.sum_congr rfl fun t _ => by simp [show ¬ r + t.val < r by omega]

private theorem colBlock_mul_rowBlock_eq {R : Type*} [Semiring R] {w r : ℕ} (hrw : r ≤ w)
    {M : Matrix (Fin w) (Fin w) R} {U : Matrix (Fin r) (Fin r) R}
    {L : Matrix (Fin (w - r)) (Fin r) R} {P : Matrix (Fin r) (Fin r) R}
    {Q : Matrix (Fin r) (Fin (w - r)) R}
    (h11 : U * P = topLeftBlock hrw M) (h12 : U * Q = topRightBlock hrw M)
    (h21 : L * P = botLeftBlock hrw M) (h22 : L * Q = botRightBlock hrw M) :
    colBlock U L * rowBlock P Q = M := by
  ext i j
  simp only [Matrix.mul_apply, colBlock, rowBlock, Matrix.of_apply]
  by_cases hi : i.val < r <;> by_cases hj : j.val < r
  · simpa only [dite_eq_left hi, dite_eq_left hj, Matrix.mul_apply, topLeftBlock,
      Matrix.of_apply] using congrFun (congrFun h11 ⟨i.val, hi⟩) ⟨j.val, hj⟩
  · simpa only [dite_eq_left hi, dite_eq_right hj, Matrix.mul_apply, topRightBlock,
      Matrix.of_apply, Nat.add_sub_cancel' (not_lt.mp hj)] using
        congrFun (congrFun h12 ⟨i.val, hi⟩) ⟨j.val - r, by omega⟩
  · simpa only [dite_eq_right hi, dite_eq_left hj, Matrix.mul_apply, botLeftBlock,
      Matrix.of_apply, Nat.add_sub_cancel' (not_lt.mp hi)] using
        congrFun (congrFun h21 ⟨i.val - r, by omega⟩) ⟨j.val, hj⟩
  · simpa only [dite_eq_right hi, dite_eq_right hj, Matrix.mul_apply, botRightBlock,
      Matrix.of_apply, Nat.add_sub_cancel' (not_lt.mp hi),
      Nat.add_sub_cancel' (not_lt.mp hj)] using
        congrFun (congrFun h22 ⟨i.val - r, by omega⟩) ⟨j.val - r, by omega⟩

private theorem exists_rank_factorization {K : Type*} [Field K] {w r : ℕ}
    (A : Matrix (Fin w) (Fin w) K) (hr : A.rank = r) :
    ∃ (U : Matrix (Fin w) (Fin r) K) (V : Matrix (Fin r) (Fin w) K),
      U * V = A ∧ U.rank = r ∧ V.rank = r := by
  subst hr
  obtain ⟨U, V, hA⟩ := A.exists_eq_mul_rank
  exact ⟨U, V, hA.symm,
    le_antisymm (Matrix.rank_le_width U)
      ((congrArg Matrix.rank hA).trans_le (Matrix.rank_mul_le_left U V)),
    le_antisymm (Matrix.rank_le_height V)
      ((congrArg Matrix.rank hA).trans_le (Matrix.rank_mul_le_right U V))⟩

private theorem exists_left_inv_of_rank_eq {K : Type*} [Field K] {w r : ℕ}
    (U : Matrix (Fin w) (Fin r) K) (hr : U.rank = r) :
    ∃ V : Matrix (Fin r) (Fin w) K, V * U = 1 := by
  obtain ⟨W, hW⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card
    (A := Uᵀ) (by rw [Matrix.rank_transpose, hr, Fintype.card_fin])
  exact ⟨Wᵀ, by simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_one] using congrArg Matrix.transpose hW⟩

private theorem exists_unit_of_left_inv {K : Type*} [Field K] {w r : ℕ} (hrw : r ≤ w)
    (U : Matrix (Fin w) (Fin r) K) (V : Matrix (Fin r) (Fin w) K) (hVU : V * U = 1) :
    ∃ P : (Matrix (Fin w) (Fin w) K)ˣ,
      P.val * colBlock (1 : Matrix (Fin r) (Fin r) K) 0 = U ∧
      V * P.val = rowBlock (1 : Matrix (Fin r) (Fin r) K) 0 := by
  have hVrk : V.rank = r := le_antisymm (Matrix.rank_le_height V) <|
    (Fintype.card_fin r ▸ Matrix.rank_one (n := Fin r) (R := K)).symm.trans_le
      (hVU ▸ Matrix.rank_mul_le_left V U)
  have hker_dim : Module.finrank K (LinearMap.ker V.mulVecLin) = w - r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker V.mulVecLin
    rw [V.finrank_range_mulVecLin, hVrk, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  let b := Module.finBasisOfFinrankEq K (LinearMap.ker V.mulVecLin) hker_dim
  let Q : Matrix (Fin w) (Fin (w - r)) K := Matrix.of fun i k => (b k).val i
  let Pmat : Matrix (Fin w) (Fin w) K := rowBlock U Q
  have hVQ : V * Q = 0 := Matrix.ext fun i k => congrFun (b k).property i
  have hVP : V * Pmat = rowBlock (1 : Matrix (Fin r) (Fin r) K) 0 := Matrix.ext fun i j => by
    simp only [Matrix.mul_apply, Pmat, rowBlock, Matrix.of_apply]
    split_ifs with hj
    · exact congrFun (congrFun hVU i) ⟨j.val, hj⟩
    · exact congrFun (b ⟨j.val - r, by omega⟩).property i
  have hPU : Pmat * colBlock (1 : Matrix (Fin r) (Fin r) K) 0 = U := by
    simp [Pmat, rowBlock_mul_colBlock hrw]
  have hPinj : Function.Injective Pmat.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let x₁ : Matrix (Fin r) (Fin 1) K := Matrix.of fun k _ => x ⟨k.val, lt_of_lt_of_le k.isLt hrw⟩
    let x₂ : Matrix (Fin (w - r)) (Fin 1) K := Matrix.of fun k _ => x ⟨r + k.val, by omega⟩
    have hPcol : U * x₁ + Q * x₂ = 0 := by
      rw [← rowBlock_mul_colBlock hrw]
      ext i _
      have hcol : colBlock x₁ x₂ = Matrix.of fun j (_ : Fin 1) => x j := Matrix.ext fun j _ => by
        simp only [colBlock, x₁, x₂, Matrix.of_apply]
        split_ifs with hj
        · rfl
        · exact congrArg x (Fin.ext (Nat.add_sub_cancel' (not_lt.mp hj)))
      simpa [hcol, Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hx i
    have hx₁ : x₁ = 0 := by
      have h := congrArg (V * ·) hPcol
      simpa [Matrix.mul_add, ← Matrix.mul_assoc, hVU, hVQ] using h
    have hx₂ : x₂ = 0 := by
      rw [hx₁, Matrix.mul_zero, zero_add] at hPcol
      have hlin : (∑ k : Fin (w - r), x₂ k 0 • b k) = 0 := Subtype.ext <| funext fun i => by
        simpa [Q, Matrix.mul_apply, mul_comm] using congrFun (congrFun hPcol i) 0
      ext k j
      fin_cases j
      exact Fintype.linearIndependent_iff.mp b.linearIndependent _ hlin k
    ext i
    by_cases hi : i.val < r
    · exact congrFun (congrFun hx₁ ⟨i.val, hi⟩) 0
    · simpa [x₂, Nat.add_sub_cancel' (not_lt.mp hi)] using
        congrFun (congrFun hx₂ ⟨i.val - r, by omega⟩) 0
  have hPrk : Pmat.rank = w := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Pmat.mulVecLin
    rw [Pmat.finrank_range_mulVecLin, LinearMap.ker_eq_bot.mpr hPinj, finrank_bot, add_zero,
      Module.finrank_pi, Fintype.card_fin] at hrn
    exact hrn
  obtain ⟨P, hP⟩ := (isUnit_iff_rank_eq Pmat).mpr hPrk
  exact ⟨P, hP.symm ▸ hPU, hP.symm ▸ hVP⟩

private theorem exists_coupled_rank_factorization {K : Type*} [Field K] {w r : ℕ} :
    ∀ (k : ℕ) (B : Fin (k + 1) → Matrix (Fin w) (Fin w) K),
      (∀ j, (B j).rank = r) → (∀ j : Fin k, (B j.castSucc * B j.succ).rank = r) →
      ∃ (U : Fin (k + 1) → Matrix (Fin w) (Fin r) K)
        (V : Fin (k + 1) → Matrix (Fin r) (Fin w) K),
        (∀ j, U j * V j = B j) ∧ (∀ j, (U j).rank = r) ∧ (∀ j, (V j).rank = r) ∧
        (∀ j : Fin k, V j.castSucc * U j.succ = 1)
  | 0, B, hsingle, _ => by
    obtain ⟨U₀, V₀, hUV, hUr, hVr⟩ := exists_rank_factorization (B 0) (hsingle 0)
    exact ⟨fun _ => U₀, fun _ => V₀, fun j => (Fin.eq_zero j).symm ▸ hUV,
      fun _ => hUr, fun _ => hVr, fun j => j.elim0⟩
  | k + 1, B, hsingle, hadj => by
    obtain ⟨U', V', hUV', hUr', hVr', hcouple'⟩ :=
      exists_coupled_rank_factorization k (fun j => B j.castSucc)
        (fun j => hsingle j.castSucc) (fun j => hadj j.castSucc)
    obtain ⟨U_last, V_last, hUV_l, _, _⟩ :=
      exists_rank_factorization (B (Fin.last (k + 1))) (hsingle _)
    let Cmat : Matrix (Fin r) (Fin r) K := V' (Fin.last k) * U_last
    have hCrk : Cmat.rank = r := le_antisymm (Matrix.rank_le_height Cmat) <| by
      have hlast := hadj (Fin.last k)
      have hfac : B (Fin.last k).castSucc * B (Fin.last k).succ =
          U' (Fin.last k) * Cmat * V_last := by
        rw [← hUV' (Fin.last k), show (Fin.last k).succ = Fin.last (k + 1) from rfl, ← hUV_l]
        simp only [Cmat, Matrix.mul_assoc]
      rw [hfac] at hlast
      exact hlast.symm.trans_le ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    obtain ⟨C, hC⟩ := (isUnit_iff_rank_eq Cmat).mpr hCrk
    let Un : Matrix (Fin w) (Fin r) K := U_last * (C⁻¹ : (Matrix (Fin r) (Fin r) K)ˣ).val
    let Vn : Matrix (Fin r) (Fin w) K := C.val * V_last
    have hUVn : Un * Vn = B (Fin.last (k + 1)) := by
      simp only [Un, Vn, Matrix.mul_assoc, ← Matrix.mul_assoc (C⁻¹).val, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, Matrix.one_mul, hUV_l]
    have hCn : V' (Fin.last k) * Un = 1 := by
      rw [← Matrix.mul_assoc, show V' (Fin.last k) * U_last = C.val from hC.symm,
        ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hUn_rk : Un.rank = r := le_antisymm (Matrix.rank_le_width Un) <| by
      simpa only [hUVn, hsingle (Fin.last (k + 1))] using Matrix.rank_mul_le_left Un Vn
    have hVn_rk : Vn.rank = r := le_antisymm (Matrix.rank_le_height Vn) <| by
      simpa only [hUVn, hsingle (Fin.last (k + 1))] using Matrix.rank_mul_le_right Un Vn
    refine ⟨Fin.snoc U' Un, Fin.snoc V' Vn,
      fun j => Fin.lastCases (by simpa using hUVn) (fun i => by simpa using hUV' i) j,
      fun j => Fin.lastCases (by simpa using hUn_rk) (fun i => by simpa using hUr' i) j,
      fun j => Fin.lastCases (by simpa using hVn_rk) (fun i => by simpa using hVr' i) j,
      fun j => Fin.lastCases ?_ (fun i => ?_) j⟩
    · simpa [show (Fin.last k).succ = Fin.last (k + 1) from rfl] using hCn
    · rw [Fin.succ_castSucc i, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hcouple' i

/-- **Lemma 5(1) (Sequential block basis normalization):** Given `B₀, …, B_{s-1} ∈ K^{w × w}` over
any field `K` and `r ≤ w` such that every `B_j` and the product `B₀ ⋯ B_{s-1}` have rank `r`,
there exist invertible matrices `P₀, …, P_s ∈ GL_w(K)` with `P_j⁻¹ B_j P_{j+1} = diagBlock w r`. -/
theorem exists_sequential_block_normalization {K : Type*} [Field K] {w r s : ℕ} (hrw : r ≤ w)
    (B : Fin s → Matrix (Fin w) (Fin w) K) (hsingle : ∀ j, (B j).rank = r)
    (hprod : (List.ofFn B).prod.rank = r) :
    ∃ P : Fin (s + 1) → (Matrix (Fin w) (Fin w) K)ˣ,
      ∀ j : Fin s, (P j.castSucc)⁻¹.val * B j * (P j.succ).val = diagBlock w r := by
  cases s with
  | zero => exact ⟨fun _ => 1, fun j => j.elim0⟩
  | succ k =>
    have hch := (rank_list_prod_eq_iff_isChain (List.ofFn B)
      (List.ofFn_succ (f := B) ▸ List.cons_ne_nil _ _)
      fun _ hA => Exists.elim (List.mem_ofFn.mp hA) fun i hi => hi ▸ hsingle i).mp hprod
    have hadj : ∀ j : Fin k, (B j.castSucc * B j.succ).rank = r := fun j => by
      have h := List.isChain_iff_getElem.mp hch j.val
        (List.length_ofFn.symm ▸ Nat.succ_lt_succ j.isLt)
      rwa [List.getElem_ofFn, List.getElem_ofFn] at h
    obtain ⟨U, V, hUV, hUr, hVr, hcouple⟩ := exists_coupled_rank_factorization k B hsingle hadj
    obtain ⟨V₀, hV₀⟩ := exists_left_inv_of_rank_eq (U 0) (hUr 0)
    obtain ⟨U_end, hU_end⟩ := Matrix.exists_mul_eq_one_of_rank_eq_card
      ((hVr (Fin.last k)).trans (Fintype.card_fin r).symm)
    let Uext : Fin (k + 2) → Matrix (Fin w) (Fin r) K := Fin.snoc U U_end
    let Vext : Fin (k + 2) → Matrix (Fin r) (Fin w) K := Fin.cons V₀ V
    have hVU_ext : ∀ t : Fin (k + 2), Vext t * Uext t = 1 := fun t => by
      refine Fin.cases ?_ (fun t' => ?_) t
      · simp only [Uext, Vext,
          show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl, Fin.snoc_castSucc]
        exact hV₀
      · refine Fin.lastCases ?_ (fun i => ?_) t'
        · simp only [Uext, Vext,
            show (Fin.last k).succ = Fin.last (k + 1) from rfl, Fin.snoc_last]
          exact hU_end
        · rw [show Vext i.castSucc.succ = V i.castSucc from Fin.cons_succ ..,
            show Uext i.castSucc.succ = U i.succ from by
              dsimp only [Uext]
              rw [Fin.succ_castSucc, Fin.snoc_castSucc]]
          exact hcouple i
    choose P hPU hVP using fun t => exists_unit_of_left_inv hrw (Uext t) (Vext t) (hVU_ext t)
    refine ⟨P, fun j => ?_⟩
    have hleft : (P j.castSucc)⁻¹.val * U j = colBlock (1 : Matrix (Fin r) (Fin r) K) 0 := by
      rw [← show (P j.castSucc).val * colBlock (1 : Matrix (Fin r) (Fin r) K) 0 = U j by
        simpa [Uext] using hPU j.castSucc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mul]
    have hright : V j * (P j.succ).val = rowBlock (1 : Matrix (Fin r) (Fin r) K) 0 := by
      simpa [Vext] using hVP j.succ
    rw [← hUV j, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (P j.castSucc)⁻¹.val,
      hleft, hright]
    exact colBlock_mul_rowBlock_eq hrw
      (by rw [Matrix.one_mul, topLeftBlock_diagBlock])
      (by rw [Matrix.mul_zero, topRightBlock_diagBlock])
      (by rw [Matrix.zero_mul, botLeftBlock_diagBlock])
      (by rw [Matrix.zero_mul, botRightBlock_diagBlock])

/-! ### §2b. General-Width Adjugate Rank Bounds via Block Normalization -/

private theorem exists_adjugate_eq_units_mul_diagBlock {K : Type*} [Field K] {w : ℕ}
    (A : Matrix (Fin w) (Fin w) K) :
    ∃ P Q : (Matrix (Fin w) (Fin w) K)ˣ,
      A.adjugate = P.val * (diagBlock w A.rank).adjugate * Q.val := by
  obtain ⟨U, hU⟩ := exists_sequential_block_normalization (Matrix.rank_le_height A)
    (fun _ : Fin 1 => A) (fun _ => rfl) (by simp)
  have hA : A = (U 0).val * diagBlock w A.rank * (U 1)⁻¹.val := by
    have h0 : (U 0)⁻¹.val * A * (U 1).val = diagBlock w A.rank := hU 0
    calc
      A = (U 0).val * ((U 0)⁻¹.val * A * (U 1).val) * (U 1)⁻¹.val := by
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U 0).val, ← Units.val_mul,
              mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      _ = (U 0).val * diagBlock w A.rank * (U 1)⁻¹.val := by rw [h0]
  have hadjU (V : (Matrix (Fin w) (Fin w) K)ˣ) : IsUnit V.val.adjugate :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| by
      rw [Matrix.det_adjugate]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit).pow _
  obtain ⟨P, hP⟩ := hadjU (U 1)⁻¹
  obtain ⟨Q, hQ⟩ := hadjU (U 0)
  refine ⟨P, Q, ?_⟩
  conv_lhs => rw [hA]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hP, hQ, Matrix.mul_assoc]

/-- Any matrix with nonzero adjugate has rank at least `w - 1`. -/
theorem pred_le_rank_of_adjugate_ne_zero {K : Type*} [Field K] {w : ℕ}
    {A : Matrix (Fin w) (Fin w) K} (hadj : A.adjugate ≠ 0) : w - 1 ≤ A.rank := by
  by_contra hlt
  obtain ⟨P, Q, hPQ⟩ := exists_adjugate_eq_units_mul_diagBlock A
  have hdiag : (diagBlock w A.rank : Matrix (Fin w) (Fin w) K) =
      Matrix.diagonal fun i => if i.val < A.rank then 1 else 0 := Matrix.ext fun i j => by
    simp only [diagBlock, Matrix.of_apply, Matrix.diagonal_apply]
    split_ifs <;> first | rfl | omega
  have hzero : (diagBlock w A.rank : Matrix (Fin w) (Fin w) K).adjugate = 0 := by
    rw [hdiag, Matrix.adjugate_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hij
    · let k : Fin w := if i.val = w - 1 then ⟨w - 2, by omega⟩ else ⟨w - 1, by omega⟩
      have hk : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨fun h => by
        have hv := congrArg Fin.val h
        simp only [k] at hv
        split_ifs at hv <;> simp at hv <;> omega, Finset.mem_univ _⟩
      exact Finset.prod_eq_zero hk (ite_eq_right fun h => by
        simp only [k] at h
        split_ifs at h <;> simp at h <;> omega)
    · rfl
  exact hadj (by rw [hPQ, hzero, Matrix.mul_zero, Matrix.zero_mul])

/-- If `A ∈ K^{w × w}` has rank `w - 1` (`1 ≤ w`), then `A.adjugate ≠ 0` and
`A.adjugate.rank = 1`. -/
theorem adjugate_ne_zero_and_rank_one {K : Type*} [Field K] {w : ℕ} (hw : 1 ≤ w)
    {A : Matrix (Fin w) (Fin w) K} (hr : A.rank = w - 1) :
    A.adjugate ≠ 0 ∧ A.adjugate.rank = 1 := by
  classical
  obtain ⟨P, Q, hPQ⟩ := exists_adjugate_eq_units_mul_diagBlock A
  have hdiag : (diagBlock w (w - 1) : Matrix (Fin w) (Fin w) K).adjugate =
      Matrix.diagonal fun i => if i.val = w - 1 then 1 else 0 := by
    have hd : (diagBlock w (w - 1) : Matrix (Fin w) (Fin w) K) =
        Matrix.diagonal fun i => if i.val < w - 1 then 1 else 0 := Matrix.ext fun i j => by
      simp only [diagBlock, Matrix.of_apply, Matrix.diagonal_apply]
      split_ifs <;> first | rfl | omega
    rw [hd, Matrix.adjugate_diagonal]
    congr 1
    ext i
    split_ifs with hi
    · exact Finset.prod_eq_one fun j hj => ite_eq_left <| by
        have := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
        omega
    · exact Finset.prod_eq_zero
        (Finset.mem_erase.mpr ⟨fun h => hi (congrArg Fin.val h).symm,
          Finset.mem_univ ⟨w - 1, by omega⟩⟩)
        (ite_eq_right (by simp))
  have hrk : A.adjugate.rank = 1 := by
    rw [hPQ, hr,
      Matrix.rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit),
      hdiag, Matrix.rank_diagonal]
    exact Fintype.card_eq_one_iff.mpr ⟨⟨⟨w - 1, by omega⟩, by simp⟩, fun ⟨j, hj⟩ => by
      have : j.val = w - 1 := by_contra fun h => hj (ite_eq_right h)
      exact Subtype.ext (Fin.ext this)⟩
  exact ⟨fun h => by simp [h] at hrk, hrk⟩

/-! ### §3. Division-Free Schur-Complement Identity and Chain Telescoping (Lemma 5(2)) -/

/-- Any `k × k` minor of a matrix of rank `< k` has determinant zero. -/
private theorem det_submatrix_eq_zero_of_rank_lt {K : Type*} [Field K] {m n k : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hlt : A.rank < k)
    (r : Fin k → Fin m) (c : Fin k → Fin n) :
    (A.submatrix r c).det = 0 := by
  by_contra hdet
  have hk : (A.submatrix r c).rank = k := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hle : (A.submatrix r c).rank ≤ A.rank := Matrix.rank_submatrix_le_of_finite_width A r c
  omega

/-- **Lemma 5(2a) (Polynomial Schur-complement vanishing):** If a polynomial matrix
`Bhat : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K)` has `genericRank Bhat = r ≤ w` and
evaluates at `0` to `diagBlock w r`, then writing `1 + E, F, G, H` for its four blocks, we have
`det (1 + E) (0) = 1` and `(1 + E).det • H = G * (1 + E).adjugate * F` identically in
`MvPolynomial (Fin n) K`. -/
theorem schur_poly_identity {K : Type*} [Field K] {n w r : ℕ} (hrw : r ≤ w)
    (Bhat : Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) K))
    (hrk : genericRank Bhat = r)
    (heval0 : Bhat.map (MvPolynomial.eval 0) = diagBlock w r) :
    let E := topLeftBlock hrw Bhat - 1
    let F := topRightBlock hrw Bhat
    let G := botLeftBlock hrw Bhat
    let H := botRightBlock hrw Bhat
    E.map (MvPolynomial.eval 0) = 0 ∧ F.map (MvPolynomial.eval 0) = 0 ∧
    G.map (MvPolynomial.eval 0) = 0 ∧ H.map (MvPolynomial.eval 0) = 0 ∧
    MvPolynomial.eval 0 (1 + E).det = 1 ∧
    (1 + E).det • H = G * (1 + E).adjugate * F := by
  intro E F G H
  have h1E : 1 + E = topLeftBlock hrw Bhat := add_sub_cancel 1 _
  have h1E0 : (1 + E).map (MvPolynomial.eval 0) = 1 :=
    h1E ▸ (congrArg (topLeftBlock hrw) heval0).trans (topLeftBlock_diagBlock hrw)
  have hdet0 : MvPolynomial.eval 0 (1 + E).det = 1 :=
    (RingHom.map_det (MvPolynomial.eval (0 : Fin n → K)) (1 + E)).trans
      ((congrArg Matrix.det h1E0).trans Matrix.det_one)
  refine ⟨by simpa [E, Matrix.map_sub, Matrix.map_one] using
      (congrArg (· - 1) h1E0).trans (sub_self 1),
    (congrArg (topRightBlock hrw) heval0).trans (topRightBlock_diagBlock hrw),
    (congrArg (botLeftBlock hrw) heval0).trans (botLeftBlock_diagBlock hrw),
    (congrArg (botRightBlock hrw) heval0).trans (botRightBlock_diagBlock hrw),
    hdet0, Matrix.ext fun a b => ?_⟩
  let ι := algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hinj := IsFractionRing.injective (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K))
  apply hinj
  let rowIdx : Fin r ⊕ Fin 1 → Fin w :=
    Sum.elim (fun i => ⟨i.val, lt_of_lt_of_le i.isLt hrw⟩) (fun _ => ⟨r + a.val, by omega⟩)
  let colIdx : Fin r ⊕ Fin 1 → Fin w :=
    Sum.elim (fun j => ⟨j.val, lt_of_lt_of_le j.isLt hrw⟩) (fun _ => ⟨r + b.val, by omega⟩)
  let A11 := (1 + E).map ι
  let B12 : Matrix (Fin r) (Fin 1) _ := Matrix.of fun i _ => ι (F i b)
  let C21 : Matrix (Fin 1) (Fin r) _ := Matrix.of fun _ j => ι (G a j)
  let D22 : Matrix (Fin 1) (Fin 1) _ := Matrix.of fun _ _ => ι (H a b)
  have hSdet : (Matrix.fromBlocks A11 B12 C21 D22).det = 0 := by
    have hSblk : Matrix.fromBlocks A11 B12 C21 D22 = (Bhat.map ι).submatrix rowIdx colIdx :=
      Matrix.ext fun i j => by
        cases i <;> cases j <;>
          simp [A11, B12, C21, D22, h1E, topLeftBlock, F, topRightBlock, G, botLeftBlock,
            H, botRightBlock, rowIdx, colIdx]
    have hz : (((Bhat.map ι).submatrix rowIdx colIdx).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm).det = 0 :=
      det_submatrix_eq_zero_of_rank_lt
        (show genericRank Bhat < r + 1 from hrk ▸ Nat.lt_succ_self r) _ _
    rw [hSblk]
    simpa only [Matrix.det_submatrix_equiv_self] using hz
  have hdne : A11.det ≠ 0 := fun hz => one_ne_zero <| by
    have hpoly : (1 + E).det = 0 := hinj (((ι.map_det (1 + E)).trans hz).trans (map_zero ι).symm)
    rw [← hdet0, hpoly, map_zero]
  let _ : Invertible A11 := ((Matrix.isUnit_iff_isUnit_det A11).mpr
    (isUnit_iff_ne_zero.mpr hdne)).invertible
  have hschur0 : (D22 - C21 * ⅟A11 * B12).det = 0 :=
    (mul_eq_zero.mp (hSdet.symm.trans (Matrix.det_fromBlocks₁₁ A11 B12 C21 D22)).symm).resolve_left
      hdne
  have hinv_eq : A11.det • (⅟A11) = A11.adjugate := by
    simpa only [← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul] using
      congrArg (⅟A11 * ·) (by rw [Matrix.mul_smul, mul_invOf_self, Matrix.mul_adjugate] :
        A11 * (A11.det • (⅟A11)) = A11 * A11.adjugate)
  have h00 : A11.det * D22 0 0 = (C21 * A11.adjugate * B12) 0 0 := by
    rw [sub_eq_zero.mp (by simpa using hschur0 : D22 0 0 - (C21 * ⅟A11 * B12) 0 0 = 0),
      ← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.smul_mul, ← Matrix.mul_smul, hinv_eq]
  rw [Matrix.smul_apply, smul_eq_mul, map_mul,
    ← show A11.det = ι (1 + E).det from (ι.map_det (1 + E)).symm]
  change A11.det * D22 0 0 = ι ((G * (1 + E).adjugate * F) a b)
  rw [h00, show A11.adjugate = (1 + E).adjugate.map ι from (ι.map_adjugate (1 + E)).symm]
  simp only [Matrix.mul_apply, C21, B12, Matrix.of_apply, Matrix.map_apply, map_sum, map_mul,
    Finset.sum_mul]

/-- Abstract telescoping identity `∏ (U_j * V_j) = U_0 * (∏ (V_j * U_{j+1})) * V_k`. -/
private theorem prod_mul_telescope {R : Type*} [Semiring R] {w r : ℕ} :
    ∀ (k : ℕ) (U : Fin (k + 1) → Matrix (Fin w) (Fin r) R)
      (V : Fin (k + 1) → Matrix (Fin r) (Fin w) R),
      (List.ofFn fun j : Fin (k + 1) => U j * V j).prod =
        U 0 * (List.ofFn fun j : Fin k => V j.castSucc * U j.succ).prod * V (Fin.last k)
  | 0, U, V => by
    simp [List.ofFn_succ, Matrix.mul_one]
  | k + 1, U, V => by
    rw [List.ofFn_succ, List.prod_cons,
      prod_mul_telescope k (fun j => U j.succ) (fun j => V j.succ),
      List.ofFn_succ, List.prod_cons]
    have hstep : (fun j : Fin k => V j.succ.castSucc * U j.succ.succ) =
        (fun j : Fin k => V j.castSucc.succ * U j.succ.succ) :=
      funext fun j => by rw [Fin.succ_castSucc]
    rw [show (0 : Fin (k + 1)).castSucc = 0 from rfl,
      show (Fin.last k).succ = Fin.last (k + 1) from rfl, hstep]
    simp only [Matrix.mul_assoc]

/-- **Lemma 5(2b) (Ring-generic Schur chain telescoping):** Over any commutative ring `R`, any
nonempty sequence `Bhat : Fin (k + 1) → Matrix (Fin w) (Fin w) R` whose blocks
`(1 + E_j, F_j, G_j, H_j)` satisfy `A_j * (1 + E_j) = G_j` and `A_j * F_j = H_j` telescopes into
`U₀ * (∏_{j=0}^{k-1} (1 + E_j + F_j * A_{j+1})) * V_k`. -/
theorem schur_chain_prod {R : Type*} [CommRing R] {w r k : ℕ} (hrw : r ≤ w)
    (Bhat : Fin (k + 1) → Matrix (Fin w) (Fin w) R)
    (A : Fin (k + 1) → Matrix (Fin (w - r)) (Fin r) R)
    (hG : ∀ j, A j * topLeftBlock hrw (Bhat j) = botLeftBlock hrw (Bhat j))
    (hH : ∀ j, A j * topRightBlock hrw (Bhat j) = botRightBlock hrw (Bhat j)) :
    (List.ofFn Bhat).prod =
      colBlock (1 : Matrix (Fin r) (Fin r) R) (A 0) *
        (List.ofFn fun j : Fin k =>
          topLeftBlock hrw (Bhat j.castSucc) +
            topRightBlock hrw (Bhat j.castSucc) * A j.succ).prod *
        rowBlock (topLeftBlock hrw (Bhat (Fin.last k)))
          (topRightBlock hrw (Bhat (Fin.last k))) := by
  let U : Fin (k + 1) → Matrix (Fin w) (Fin r) R := fun j => colBlock 1 (A j)
  let V : Fin (k + 1) → Matrix (Fin r) (Fin w) R := fun j =>
    rowBlock (topLeftBlock hrw (Bhat j)) (topRightBlock hrw (Bhat j))
  have hfac : Bhat = fun j => U j * V j := funext fun j =>
    (colBlock_mul_rowBlock_eq hrw (Matrix.one_mul _) (Matrix.one_mul _) (hG j) (hH j)).symm
  have hmid : (fun j : Fin k => V j.castSucc * U j.succ) =
      fun j : Fin k =>
        topLeftBlock hrw (Bhat j.castSucc) + topRightBlock hrw (Bhat j.castSucc) * A j.succ :=
    funext fun j => by
      dsimp only [U, V]
      rw [rowBlock_mul_colBlock hrw, Matrix.mul_one]
  conv_lhs => rw [hfac]
  rw [prod_mul_telescope k U V, hmid]

/-! ### §4. Greedy Rank-`r` Interval Decomposition -/

/-- A single minimal rank-`r` block `[start, stop]` inside an interval: the strict prefix
`[start, stop)` has generic rank `≥ r + 1` (whenever nonempty), while `[start, stop]` has exact
generic rank `r`. -/
structure GreedyBlock where
  /-- Inclusive left layer index of the block. -/
  start : ℕ
  /-- Inclusive right (final) layer index `q_j` achieving rank `r`. -/
  stop : ℕ
  /-- Ordering `start ≤ stop`. -/
  start_le_stop : start ≤ stop

/-- **Greedy rank-`r` interval decomposition:** Given any half-open interval product function
`prod : ℕ → ℕ → Matrix (Fin w) (Fin w) (MvPolynomial σ F)` satisfying `prod a a = 1` and
`prod a b * prod b c = prod a c` for `a ≤ b ≤ c`, and an interval `[a, b)` with
`genericRank (prod a b) = r` and `r < w`, decomposes `[a, b)` into a nonempty list of contiguous
`GreedyBlock`s `B₀, …, B_{s-1}` with `genericRank (prod B_j.start (B_j.stop + 1)) = r`, strict
prefixes `r + 1 ≤ genericRank (prod B_j.start B_j.stop)`, and trailing remainder
`r + 1 ≤ genericRank (prod tailStart b)`. -/
theorem exists_greedy_rank_decomp {σ F : Type*} [Field F] {w r : ℕ} (hrw : r < w)
    (prod : ℕ → ℕ → Matrix (Fin w) (Fin w) (MvPolynomial σ F))
    (hempty : ∀ a, prod a a = 1)
    (hmul : ∀ {a b c : ℕ}, a ≤ b → b ≤ c → prod a b * prod b c = prod a c)
    {a b : ℕ} (hab : a ≤ b) (hrk : genericRank (prod a b) = r) :
    ∃ (blocks : List GreedyBlock) (tailStart : ℕ),
      blocks ≠ [] ∧
      (∀ (h : 0 < blocks.length), blocks[0].start = a) ∧
      (∀ (j : ℕ) (hj : j + 1 < blocks.length), blocks[j].stop + 1 = blocks[j + 1].start) ∧
      (∀ (h : 0 < blocks.length),
        (blocks[blocks.length - 1]'(Nat.sub_lt h Nat.one_pos)).stop + 1 = tailStart) ∧
      tailStart ≤ b ∧
      (∀ blk ∈ blocks, a ≤ blk.start ∧ blk.stop < b ∧
        genericRank (prod blk.start (blk.stop + 1)) = r ∧
        r + 1 ≤ genericRank (prod blk.start blk.stop)) ∧
      r + 1 ≤ genericRank (prod tailStart b) := by
  classical
  induction hd : b - a using Nat.strong_induction_on generalizing a with
  | ind d ih =>
    obtain ⟨q, haq, hq_lt, hq_gt, hq1_le⟩ := Nat.exists_not_and_succ
      (P := fun k => genericRank (prod a k) ≤ r) hab
      (fun h => not_le_of_gt hrw ((genericRank_one (σ := σ) (F := F) (w := w)).symm.trans_le
        (hempty a ▸ h))) hrk.le
    have hblk_rk : genericRank (prod a (q + 1)) = r :=
      le_antisymm hq1_le <| by
        rw [← hrk, ← hmul (a := a) (b := q + 1) (c := b) (by omega) (by omega)]
        exact genericRank_le_of_mul_left _ _
    have hpref_rk : r + 1 ≤ genericRank (prod a q) := by omega
    have hrem_ge : r ≤ genericRank (prod (q + 1) b) := by
      rw [← hrk, ← hmul (a := a) (b := q + 1) (c := b) (by omega) (by omega)]
      exact genericRank_le_of_mul_right _ _
    let blk₀ : GreedyBlock := ⟨a, q, haq⟩
    by_cases hrem : genericRank (prod (q + 1) b) = r
    · obtain ⟨rest, tail, hne, hhead, hchain, hlast, htb, hmem, htail_rk⟩ :=
        ih (b - (q + 1)) (by omega) (by omega) hrem rfl
      refine ⟨blk₀ :: rest, tail, List.cons_ne_nil _ _, fun _ => rfl, ?_, ?_, htb, ?_, htail_rk⟩
      · intro j hj
        cases j with
        | zero => exact (hhead (List.length_pos_of_ne_nil hne)).symm
        | succ j' => exact hchain j' (Nat.lt_of_succ_lt_succ hj)
      · intro _
        cases rest with
        | nil => exact absurd rfl hne
        | cons x xs => exact hlast (List.length_pos_of_ne_nil hne)
      · intro blk hblk
        rcases List.mem_cons.mp hblk with rfl | hrest
        · exact ⟨le_rfl, hq_lt, hblk_rk, hpref_rk⟩
        · obtain ⟨hs, hst, h1, h2⟩ := hmem blk hrest
          exact ⟨by omega, hst, h1, h2⟩
    · refine ⟨[blk₀], q + 1, List.cons_ne_nil _ _, fun _ => rfl,
        fun j hj => by simp at hj, fun _ => rfl, by omega, ?_, by omega⟩
      rintro blk hblk
      rw [List.mem_singleton.mp hblk]
      exact ⟨le_rfl, hq_lt, hblk_rk, hpref_rk⟩

end Cslib.Circuits.Arithmetic.SumROABPPit
