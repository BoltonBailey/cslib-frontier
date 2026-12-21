/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.States
public import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.StateWords
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.AtOne
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The identity for two crossing wires

Proposition B.2 of *VP ≠ VNP over every field* [AnthropicVPVNP2026]. For sizes
`μ, ν` and energies `e₁, e₂`, with `Θ = 2 (e₁ + e₂)`, there are integer tensors `Ψ_0, …, Ψ_Θ` on
four copies of the states (`states μ e₁`, `states ν e₂`) such that their sum is the product of the
two diagonal tensors, `Ψ_N` is a sum of at most `(N + 1) P(N)` products of a function of
`(s_a, s_d)` and one of `(s_b, s_c)`, and of at most `(N' + 1) P(N')` products of a function of
`(s_a, s_b)` and one of `(s_c, s_d)`, `N' = Θ - N` (`exists_crossing_identity`). Here `Ψ_N` is the
coefficient of `X^N` in the determinant `psi` of the matrix `matM`, built from the coefficient
families `Cslib.ForMathlib.PowerSeries.meixnerB` and `Cslib.ForMathlib.PowerSeries.meixnerC`; a
state enters as the pair of the
increasing enumerations of its two sets (`word`).

The proof follows the paper. A Schur complement and multilinear expansion write the coefficients of
low degree as sums of products (`Cslib.ForMathlib.Matrix.det_sumElim_smul_add`,
`Cslib.ForMathlib.Matrix.exists_det_glue_eq_mul`),
the orthogonality of the coefficient families
(`Cslib.ForMathlib.PowerSeries.pow_dvd_meixnerB_orthogonality`) makes
the blocks congruent to low-rank products, and the substitution `X ↦ 1/X` exchanges the sites `b`
and `d` and gives the high coefficients.

## Main results

* `exists_crossing_identity`.

## References

* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Proposition B.2 of the paper; module `Paper.Identity` (`prop_identity`)
-/

public section

namespace Cslib.Circuits.Arithmetic.Separation.Curvature

open Finset Matrix
open Cslib.ForMathlib.Matrix
    (det_glue_eq_zero_of_card_ne det_sumElim_smul_add dvd_det_sub exists_det_glue_eq_mul)
open Cslib.ForMathlib.PowerSeries
    (meixnerB meixnerC pow_dvd_meixnerB_orthogonality pow_mul_meixnerB_of_mul_eq_one
        pow_mul_meixnerC_of_mul_eq_one)

/-- The paper's `E(T)`, for `T = (T₁, T₂)`. -/
private def enT {K : ℕ} (T : Finset (Fin K ⊕ Fin K)) : ℕ :=
  ∑ r ∈ T, Sum.elim (fun r : Fin K => 2 * (r : ℕ) + 1) (fun r : Fin K => 2 * (r : ℕ) + 1) r

/-- The `T` with `|T₁| = |T₂|` and `E(T) ≤ N`: the terms that contribute to the coefficient of
`x^N`. -/
private def goodT (K N : ℕ) : Finset (Finset (Fin K ⊕ Fin K)) :=
  univ.filter fun T => T.toLeft.card = T.toRight.card ∧ enT T ≤ N

section Blocks

variable {R : Type*} [CommRing R] {μ ν : ℕ}

/-- The paper's `F`: the rows `([r = i])_{r<K}` for `i ∈ I_a` and `(B(r,i))_{r<K}` for `i ∈ I_d`. -/
private def facA (K : ℕ) (x : R) (sa : Word μ) (sd : Word ν) : Matrix (Fin μ ⊕ Fin ν) (Fin K) R :=
  of (Sum.elim (fun i r => if sa.row i = (r : ℕ) then 1 else 0) fun i r =>
      meixnerB (x ^ 2) r (sd.row i))

/-- The paper's `G`: the columns `([r = j])_{r<K}` for `j ∈ J_c` and `((y−1)B(r,j))_{r<K}` for `j ∈
J_b`. -/
private def facB (K : ℕ) (x : R) (sc : Word μ) (sb : Word ν) : Matrix (Fin K) (Fin μ ⊕ Fin ν) R :=
  of fun r => Sum.elim (fun j => if (r : ℕ) = sc.col j then 1 else 0)
    fun j => (x ^ 2 - 1) * meixnerB (x ^ 2) r (sb.col j)

private theorem sum_ite_val (K n : ℕ) (f : ℕ → R) :
    ∑ r : Fin K, (if n = (r : ℕ) then f r else 0) = if n < K then f n else 0 := by
  simp [Fin.sum_univ_eq_sum_range (fun r => if n = r then f r else 0) K]

/-- Proof of Proposition B.2, the coefficients: the block `blU` is congruent modulo `X^(2K)` to
`facA D facB`. -/
private theorem prop_identity_blocks (K : ℕ) (x : R) (sa : Word μ) (sd : Word ν) (sc : Word μ)
    (sb : Word ν) (i j : Fin μ ⊕ Fin ν) :
    x ^ (2 * K) ∣ blU x sa sd sc sb i j -
      (facA K x sa sd * diagonal (fun r : Fin K => x ^ (2 * (r : ℕ) + 1)) * facB K x sc sb) i j :=
  by
  have hdvd : ∀ n, ¬ n < K → x ^ (2 * K) ∣ x ^ (2 * n + 1) := fun n hn => pow_dvd_pow x (by omega)
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul]
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [facA, facB, blU, of_apply, Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero]
  · simp only [@eq_comm ℕ _ (sc.col j)]
    rw [sum_ite_val _ _ (fun r => if sa.row i = r then x ^ (2 * r + 1) else 0)]
    split_ifs <;> simp_all
  · rw [sum_ite_val _ _ (fun r => x ^ (2 * r + 1) * ((x ^ 2 - 1) * meixnerB (x ^ 2) r (sb.col j)))]
    split_ifs with h1
    · exact ⟨0, by ring⟩
    · simpa only [sub_zero] using ((hdvd _ h1).mul_right _).mul_left _
  · simp only [@eq_comm ℕ _ (sc.col j)]
    rw [sum_ite_val _ _ (fun r => meixnerB (x ^ 2) r (sd.row i) * x ^ (2 * r + 1))]
    split_ifs with h1
    · exact ⟨0, by ring⟩
    · simpa only [sub_zero] using (hdvd _ h1).mul_right _
  · rw [pow_mul]
    convert dvd_mul_of_dvd_right
      (pow_dvd_meixnerB_orthogonality (x ^ 2) K (sd.row i) (sb.col j)) x using 1
    rw [Finset.sum_range, mul_sub, mul_ite, mul_zero, ← mul_assoc, Finset.mul_sum]
    conv_lhs => rw [sub_eq_add_neg, add_comm, ← sub_eq_add_neg]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [← pow_mul, pow_succ]; ring
    · split_ifs <;> simp [pow_succ', pow_mul]

/-- Unfolds an entry of the matrices `M` and of the multipliers. -/
local macro "entries" : tactic => `(tactic| simp only [matM, blX, blY, blU, multiplier,
      Word.row_swap, Word.col_swap,
      multiplier', exchangeBD, Equiv.coe_fn_mk, submatrix_apply, Sum.elim_inl,
      Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      of_apply, Matrix.neg_apply, transpose_apply, Matrix.zero_apply, mul_zero])

/-- Proof of Proposition B.2, reflection: entrywise identity under `x ↦ 1/x` and `b ↔ d`. -/
private theorem prop_identity_exchange {x z : R} (h : x * z = 1) (sa : Word μ) (sb : Word ν)
    (sc : Word μ) (sd : Word ν) (i j : (Fin μ ⊕ Fin ν) ⊕ (Fin μ ⊕ Fin ν)) :
    multiplier x sa.row sb.row sc.row sd.row i *
        (multiplier x sa.col sb.col sc.col sd.col j * matM z sa sb sc sd i j) =
      multiplier' x i *
        (multiplier' x j * (matM x sa sd sc sb).submatrix (exchangeBD μ ν) (exchangeBD μ ν) i j) :=
  by
  let idx : (Fin μ ⊕ Fin ν) ⊕ (Fin μ ⊕ Fin ν) → ℕ :=
    Sum.elim (Sum.elim (fun _ => 0) (fun _ => 1)) (Sum.elim (fun _ => 2) (fun _ => 3))
  wlog hij : idx i ≤ idx j generalizing sa sb sc sd i j
  · have h0 := this sa.swap sb.swap sc.swap sd.swap j i (by omega)
    have hskew (y : R) (a c : Word μ) (b d : Word ν) (p q) :
        matM y a.swap b.swap c.swap d.swap q p = -matM y a b c d p q := by
      rcases p with (p | p) | (p | p) <;> rcases q with (q | q) | (q | q) <;>
        simp [matM, blX, blY, blU]
    simp only [Word.row_swap, Word.col_swap, submatrix_apply, hskew] at h0 ⊢
    linear_combination -h0
  have h2 : x ^ 2 * z ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
  have hB := pow_mul_meixnerB_of_mul_eq_one h2
  have hC := pow_mul_meixnerC_of_mul_eq_one h2
  have hz (m : ℕ) : x ^ (2 * m + 1) * z ^ (2 * m + 1) = 1 := by rw [← mul_pow, h, one_pow]
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    first | (simp only [idx, Sum.elim_inl, Sum.elim_inr] at hij; omega) | entries
  · linear_combination (x ^ (2 * sa.row i + 1) * (x ^ 2 - 1)) * hC (sa.row i) (sd.col j)
  · split_ifs with h1
    · rw [← h1]
      linear_combination x ^ (2 * sa.row i + 1) * hz (sa.row i)
    · simp
  · linear_combination (x ^ 2 * (z ^ 2 - 1) * ((x ^ 2) ^ sb.col j *
        meixnerB (z ^ 2) (sa.row i) (sb.col j))) * hz (sa.row i) +
      (x ^ 2 * (z ^ 2 - 1)) * hB (sa.row i) (sb.col j) + meixnerC (x ^ 2) (sa.row i) (sb.col j) * h2
  · linear_combination ((x ^ 2 - 1) * ((x ^ 2) ^ sd.row i *
        meixnerB (z ^ 2) (sc.col j) (sd.row i))) * hz (sc.col j) +
      (x ^ 2 - 1) * hB (sc.col j) (sd.row i)
  · simp only [@eq_comm ℕ (sb.col j)]
    split_ifs with h1
    · rw [← h1]
      linear_combination (x ^ (2 * sd.row i + 1) * (1 - x ^ 2)) * hz (sd.row i)
    · simp
  · linear_combination (-(x ^ (2 * sc.row i + 1) * (1 - x ^ 2))) * hC (sc.row i) (sb.col j) -
      (x ^ (2 * sc.row i + 1) * (x ^ 2) ^ sb.col j * meixnerC (z ^ 2) (sc.row i) (sb.col j)) * h2

/-- Proof of Proposition B.2, reflection:
`X^Θ Ψ(1/X; s_a, s_b, s_c, s_d) = Ψ(X; s_a, s_d, s_c, s_b)` for `Θ = 2 (e₁ + e₂)`. -/
private theorem prop_identity_reflection [IsDomain R] {x z : R} (h : x * z = 1) (h1 : x ^ 2 ≠ 1)
    (sa : Word μ) (sb : Word ν) (sc : Word μ) (sd : Word ν) {e₁ e₂ : ℕ}
    (ha : wordEnergy sa = e₁) (hb : wordEnergy sb = e₂) (hc : wordEnergy sc = e₁)
    (hd : wordEnergy sd = e₂) :
    x ^ (2 * (e₁ + e₂)) * psi z sa sb sc sd = psi x sa sd sc sb := by
  have key : (of fun i j => multiplier x sa.row sb.row sc.row sd.row i *
      (of fun i j => multiplier x sa.col sb.col sc.col sd.col j * matM z sa sb sc sd i j) i j).det =
      (of fun i j => multiplier' x i * (of fun i j => multiplier' x j *
        (matM x sa sd sc sb).submatrix (exchangeBD μ ν) (exchangeBD μ ν) i j) i j).det :=
    congrArg det (Matrix.ext (prop_identity_exchange h sa sb sc sd))
  rw [det_mul_column, det_mul_row, det_mul_column, det_mul_row, det_submatrix_equiv_self,
    prod_multiplier, prod_multiplier, prod_multiplier'] at key
  have hexp : ((∑ i, (2 * sa.row i + 1)) + (∑ i, (2 * sc.row i + 1)) + (∑ i, 2 * sd.row i) +
      ∑ i, (2 * sb.row i + 2)) + ((∑ i, (2 * sa.col i + 1)) + (∑ i, (2 * sc.col i + 1)) +
      (∑ i, 2 * sd.col i) + ∑ i, (2 * sb.col i + 2)) = 2 * (e₁ + e₂) := by
    simp only [wordEnergy, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at ha hb hc hd ⊢
    omega
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero ν (sub_ne_zero.2 h1.symm))
    (pow_ne_zero ν (sub_ne_zero.2 h1.symm))) ?_
  have hs : (1 - x ^ 2) ^ ν * (1 - x ^ 2) ^ ν = (x ^ 2 - 1) ^ ν * (x ^ 2 - 1) ^ ν := by
    rw [← mul_pow, ← mul_pow, show (1 - x ^ 2) * (1 - x ^ 2) = (x ^ 2 - 1) * (x ^ 2 - 1) by ring]
  rw [← hexp, pow_add, psi, psi]
  conv_lhs => rw [hs]
  linear_combination key

end Blocks

/-- Proof of Proposition B.2 at `X = 1`. -/
private theorem prop_identity_one (μ ν : ℕ) : ∃ ε : ℤˣ,
    ∀ (sa : Word μ) (sb : Word ν) (sc : Word μ) (sd : Word ν),
    StrictMono sa.row → StrictMono sa.col → StrictMono sb.row → StrictMono sb.col →
    StrictMono sc.row → StrictMono sc.col → StrictMono sd.row → StrictMono sd.col →
    psi (1 : ℤ) sa sb sc sd = ε * if sa = sc.swap ∧ sb = sd.swap then 1 else 0 := by
  let e : Equiv.Perm ((Fin μ ⊕ Fin ν) ⊕ (Fin μ ⊕ Fin ν)) := Equiv.sumComm _ _
  refine ⟨Equiv.Perm.sign e * (-1) ^ (μ + ν), fun sa sb sc sd ha1 ha2 hb1 hb2 hc1 hc2 hd1 hd2 => ?_⟩
  have h1 := congrArg ((Equiv.Perm.sign e : ℤ) * ·) (det_permute' e (matM (1 : ℤ) sa sb sc sd))
  have hU (sa sc : Word μ) (sd sb : Word ν) (k1 : StrictMono sa.row) (k2 : StrictMono sd.row)
      (k3 : StrictMono sc.col) (k4 : StrictMono sb.col) :
      (blU (1 : ℤ) sa sd sc sb).det = (-1) ^ ν * ((if sa.row = sc.col then 1 else 0) *
        (if sd.row = sb.col then 1 else 0)) := by
    rw [show blU (1 : ℤ) sa sd sc sb =
          fromBlocks (of fun i j => if sa.row i = sc.col j then 1 else 0) 0
            (of fun i j => meixnerB 1 (sc.col j) (sd.row i))
            (-(of fun i j => if sd.row i = sb.col j then 1 else 0)) from
        Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> simp [blU],
      det_fromBlocks_zero₁₂, det_neg, Fintype.card_fin, det_coinc _ _ k1 k3, det_coinc _ _ k2 k4]
    ring
  rw [show (matM (1 : ℤ) sa sb sc sd).submatrix id e =
        fromBlocks (blU (1 : ℤ) sa sd sc sb) (blX (1 : ℤ) sa sd) 0
          (-(blU (1 : ℤ) sa.swap sd.swap sc.swap sb.swap)ᵀ) from
      Matrix.ext fun i j => by
        rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
          simp [matM, blY, e],
    det_fromBlocks_zero₂₁, det_neg, det_transpose, hU _ _ _ _ ha1 hd1 hc2 hb2,
    hU _ _ _ _ ha2 hd2 hc1 hb1] at h1
  simp only [← mul_assoc, Int.units_coe_mul_self, one_mul, Int.cast_id, Word.row_swap,
    Word.col_swap, Fintype.card_sum, Fintype.card_fin] at h1
  have hν : (-1 : ℤ) ^ ν * (-1) ^ ν = 1 :=
    (mul_pow (-1 : ℤ) (-1) ν).symm.trans (by norm_num)
  rw [psi, ← h1]
  simp only [Word.ext_iff, Word.row_swap, Word.col_swap, @eq_comm _ sb.row, @eq_comm _ sb.col]
  by_cases h : (sa.row = sc.col ∧ sa.col = sc.row) ∧ (sd.col = sb.row ∧ sd.row = sb.col)
  · push_cast
    simp only [h, and_self, ite_true, mul_one]
    linear_combination (Equiv.Perm.sign e : ℤ) * (-1) ^ (μ + ν) * hν
  · simp only [h, ite_false, mul_zero]
    simp only [not_and_or] at h
    rcases h with (h | h) | (h | h) <;> simp [h]

section Expansion

variable {p q ρ : Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype ρ]
    [DecidableEq ρ]
variable {R : Type*} [CommRing R]

/-- Proof of Proposition B.2, the coefficients: Schur complement followed by multilinear expansion
over `T : Finset (ρ ⊕ ρ)`. -/
private theorem prop_identity_expand (l : ρ → R) (X : Matrix p p R) (A : Matrix p ρ R)
    (A' : Matrix ρ p R) (Y : Matrix q q R) (B : Matrix ρ q R) (B' : Matrix q ρ R) :
    (fromBlocks X (A * diagonal l * B) (B' * diagonal l * A') Y).det =
      ∑ T : Finset (ρ ⊕ ρ), (∏ r ∈ T, Sum.elim l l r) * (termMat T X A A' Y B B').det := by
  simp only [termMat]
  rw [← det_sumElim_smul_add]
  convert (det_fromBlocks_one₂₂ (fromBlocks X 0 0 Y) (fromBlocks A 0 0 B')
    (-(fromBlocks 0 (diagonal l * B) (diagonal l * A') 0))).symm using 2
  · rw [Matrix.mul_neg, sub_neg_eq_add, fromBlocks_multiply, fromBlocks_add]
    simp [Matrix.mul_assoc]
  · ext (i | i) (j | j) <;> rcases i with i | i <;> rcases j with j | j <;>
      simp [topRows, lowRows, unitRows, Matrix.diagonal_mul]

/-- Proof of Proposition B.2, the coefficients: `(goodT K N).card ≤ P(N)`. -/
private theorem prop_identity_term_count (K N : ℕ) : (goodT K N).card ≤ stateCount N := by
  refine Finset.card_le_card_of_injOn
    (fun T => (T.toLeft.map Fin.valEmbedding, T.toRight.map Fin.valEmbedding)) (fun T hT => ?_)
    fun T _ T' _ h => by
      rw [← T.toLeft_disjSum_toRight, ← T'.toLeft_disjSum_toRight,
        Finset.map_injective _ (Prod.ext_iff.1 h).1, Finset.map_injective _ (Prod.ext_iff.1 h).2]
  have hT' := (mem_filter.1 hT).2
  have e1 : enT T = energy (T.toLeft.map Fin.valEmbedding) +
      energy (T.toRight.map Fin.valEmbedding) := by
    rw [← T.toLeft_disjSum_toRight, enT, Finset.sum_disjSum]
    simp [energy]
  exact mem_coe.2 (mem_lowStates.2 ⟨by simpa using hT'.1, e1 ▸ hT'.2⟩)

open Polynomial in
/-- Proof of Proposition B.2, the coefficients: the `X^N` coefficient splits over `goodT K N ×
Fin (N + 1)` as a sum of products. -/
private theorem prop_identity_near (K N : ℕ) {S T : Type*}
    (X : S → Matrix p p ℤ[X]) (A : S → Matrix p (Fin K) ℤ[X]) (A' : S → Matrix (Fin K) p ℤ[X])
    (Y : T → Matrix q q ℤ[X]) (B : T → Matrix (Fin K) q ℤ[X]) (B' : T → Matrix q (Fin K) ℤ[X]) :
    ∃ (g : ↥(goodT K N) × Fin (N + 1) → S → ℤ) (h : ↥(goodT K N) × Fin (N + 1) → T → ℤ), ∀ s t,
      (fromBlocks (X s)
          (A s * diagonal (fun r : Fin K => (Polynomial.X : ℤ[X]) ^ (2 * (r : ℕ) + 1)) * B t)
        (B' t * diagonal (fun r : Fin K => (Polynomial.X : ℤ[X]) ^ (2 * (r : ℕ) + 1)) * A' s)
            (Y t)).det.coeff N =
      ∑ k, g k s * h k t := by
  choose a b hab using fun T : Finset (Fin K ⊕ Fin K) =>
    exists_det_glue_eq_mul (R := ℤ[X]) (rowGroup T : (p ⊕ q) ⊕ (Fin K ⊕ Fin K) → Prop) colGroup
  refine ⟨fun k s => (a k.1 (termMat k.1 (X s) (A s) (A' s) 0 0 0)).coeff k.2,
    fun k t => ((Polynomial.X : ℤ[X]) ^ enT k.1.val *
      b k.1 (termMat k.1 0 0 0 (Y t) (B t) (B' t))).coeff (N - k.2), fun s t => ?_⟩
  rw [prop_identity_expand, finsetSum_coeff, Fintype.sum_prod_type]
  have hw (T : Finset (Fin K ⊕ Fin K)) :
      ∏ r ∈ T, Sum.elim (fun r : Fin K => (Polynomial.X : ℤ[X]) ^ (2 * (r : ℕ) + 1))
        (fun r : Fin K => Polynomial.X ^ (2 * (r : ℕ) + 1)) r = Polynomial.X ^ enT T :=
    (Finset.prod_congr rfl fun r _ => by rcases r with r | r <;> rfl).trans
      (Finset.prod_pow_eq_pow_sum ..)
  rw [← Finset.sum_subset (Finset.subset_univ (goodT K N)), ← Finset.sum_coe_sort]
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [hw, termMat_eq_glue, hab, mul_left_comm, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
  · intro T _ hT
    rw [hw]
    by_cases hb : T.toLeft.card = T.toRight.card
    · rw [coeff_X_pow_mul', ite_eq_right fun hle => hT (mem_filter.2 ⟨mem_univ _, hb, hle⟩)]
    · rw [termMat_eq_glue, det_glue_eq_zero_of_card_ne _ _ _ _ fun h => ?_,
        mul_zero, coeff_zero]
      have := card_rowGroup (p := p) (q := q) T
      have := card_colGroup (p := p) (q := q) (ρ := Fin K)
      exact hb (by omega)

end Expansion

open Polynomial in
/-- Proof of Proposition B.2, part (b): the coefficient of `X^N` in `Ψ` is a sum of at most
`(N + 1) P(N)` products of a function of `(s_a, s_d)` and one of `(s_b, s_c)`. -/
private theorem prop_identity_coefficients (μ ν N : ℕ) :
    ∃ (g : Fin ((N + 1) * stateCount N) → Word μ × Word ν → ℤ)
        (h : Fin ((N + 1) * stateCount N) → Word ν × Word μ → ℤ),
      ∀ (sa : Word μ) (sb : Word ν) (sc : Word μ) (sd : Word ν),
        (psi (Polynomial.X : ℤ[X]) sa sb sc sd).coeff N = ∑ k, g k (sa, sd) * h k (sb, sc) := by
  classical
  obtain ⟨g, h, hgh⟩ := prop_identity_near (p := Fin μ ⊕ Fin ν) (q := Fin μ ⊕ Fin ν) (N + 1) N
    (S := Word μ × Word ν) (T := Word ν × Word μ)
    (fun s => blX X s.1 s.2) (fun s => facA (N + 1) X s.1 s.2)
    (fun s => (facA (N + 1) X s.1.swap s.2.swap)ᵀ)
    (fun t => blY X t.2 t.1) (fun t => facB (N + 1) X t.2 t.1)
    (fun t => -(facB (N + 1) X t.2.swap t.1.swap)ᵀ)
  have hcard : Fintype.card (↥(goodT (N + 1) N) × Fin (N + 1)) ≤ (N + 1) * stateCount N := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (N + 1) (prop_identity_term_count (N + 1) N)
  let f : ↥(goodT (N + 1) N) × Fin (N + 1) ↪ Fin ((N + 1) * stateCount N) :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨Function.extend f g 0, Function.extend f h 0, fun sa sb sc sd => ?_⟩
  refine (?_ : (psi (X : ℤ[X]) sa sb sc sd).coeff N = ∑ k, g k (sa, sd) * h k (sb, sc)).trans
    (Finset.sum_of_injOn f f.injective.injOn (fun _ _ => mem_univ _)
      (fun t _ ht => by
        simp [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => ht ⟨a, mem_univ _, ha⟩])
      fun t _ => by simp [f.injective.extend_apply])
  rw [← hgh, ← sub_eq_zero, ← coeff_sub]
  refine (X_pow_dvd_iff (n := 2 * (N + 1))).1 (dvd_det_sub _ _ _ fun i j => ?_) N (by omega)
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [matM, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      sub_self, dvd_zero]
  · exact prop_identity_blocks (N + 1) X sa sd sc sb i j
  · rw [Matrix.neg_mul, Matrix.neg_mul, ← Matrix.diagonal_transpose, ← Matrix.transpose_mul,
      ← Matrix.transpose_mul, ← Matrix.mul_assoc]
    convert (prop_identity_blocks (N + 1) (X : ℤ[X]) sa.swap sd.swap sc.swap sb.swap j i).neg_right
      using 1
    simp only [Matrix.neg_apply, Matrix.transpose_apply]
    ring

section reflect

open Polynomial

variable {μ ν : ℕ}

/-- Proof of Proposition B.2, reflection: `deg Ψ ≤ Θ`, and the coefficient of `X^N` at
`(s_a, s_b, s_c, s_d)` is that of `X^(Θ - N)` at `(s_a, s_d, s_c, s_b)`. -/
private theorem prop_identity_reflection_coeff (sa : Word μ) (sb : Word ν) (sc : Word μ)
    (sd : Word ν) {e₁ e₂ : ℕ} (ha : wordEnergy sa = e₁) (hb : wordEnergy sb = e₂)
    (hc : wordEnergy sc = e₁) (hd : wordEnergy sd = e₂) :
    (psi (X : ℤ[X]) sa sb sc sd).natDegree ≤ 2 * (e₁ + e₂) ∧
    ∀ N M, N + M = 2 * (e₁ + e₂) →
      (psi (X : ℤ[X]) sa sb sc sd).coeff N = (psi (X : ℤ[X]) sa sd sc sb).coeff M := by
  set P := psi (X : ℤ[X]) sa sb sc sd with hP
  set Q := psi (X : ℤ[X]) sa sd sc sb with hQ
  set H := 2 * (e₁ + e₂)
  have key : P.reverse * X ^ H = Q * X ^ P.natDegree := by
    let F := FractionRing ℤ[X]
    let ι : ℤ[X] →+* F := algebraMap ℤ[X] F
    have hι : Function.Injective ι := IsFractionRing.injective ℤ[X] F
    let x : F := ι X
    have hx : x ≠ 0 := fun h => X_ne_zero (hι (h.trans (map_zero ι).symm))
    have hx1 : x ^ 2 ≠ 1 := fun h => by
      simpa [coeff_one] using congrArg (·.coeff 2) (hι (by simpa [x] using h : ι (X ^ 2) = ι 1))
    let _ : Invertible (x⁻¹ : F) := ⟨x, mul_inv_cancel₀ hx, inv_mul_cancel₀ hx⟩
    have hrev : ι P.reverse * (x⁻¹) ^ P.natDegree = eval₂RingHom (Int.castRingHom F) x⁻¹ P :=
      (Polynomial.ringHom_ext (f := ι) (g := eval₂RingHom (Int.castRingHom F) x)
        (fun _ => by simp) (by simp [x])) ▸ eval₂_reverse_mul_pow (Int.castRingHom F) (x⁻¹ : F) P
    apply hι
    rw [map_mul, map_mul, map_pow, map_pow, hQ, map_psi,
      ← prop_identity_reflection (mul_inv_cancel₀ hx) hx1 sa sb sc sd ha hb hc hd,
      show psi (x⁻¹ : F) sa sb sc sd = eval₂RingHom (Int.castRingHom F) x⁻¹ P by
        simp [hP, map_psi],
      ← hrev, mul_left_comm (x ^ _), mul_assoc, mul_assoc, ← mul_pow, inv_mul_cancel₀ hx, one_pow,
      mul_one]
  have hdeg : P.natDegree ≤ H := by_contra fun hcon => hcon <| by
    have h1 := congrArg (·.coeff H) key
    simp only [coeff_mul_X_pow', le_refl, ite_true, Nat.sub_self, hcon, ite_false,
      coeff_zero_reverse, leadingCoeff_eq_zero] at h1
    simp [h1]
  refine ⟨hdeg, fun N M hNM => ?_⟩
  rcases le_or_gt N P.natDegree with hN | hN
  · have h1 := congrArg (·.coeff (H + (P.natDegree - N))) key
    simp (disch := omega) only [coeff_mul_X_pow', Nat.le_add_right, ite_true,
      Nat.add_sub_cancel_left, ite_eq_left, coeff_reverse, revAt_le (Nat.sub_le _ _),
      Nat.sub_sub_self hN] at h1
    exact h1.trans (congrArg _ (by omega))
  · have h1 := congrArg (·.coeff (M + P.natDegree)) key
    simp (disch := omega) only [coeff_mul_X_pow', Nat.le_add_left, ite_true, Nat.add_sub_cancel,
      ite_eq_right] at h1
    rw [coeff_eq_zero_of_natDegree_lt hN, h1]

end reflect

open Polynomial in
/-- **Paper: Proposition B.2.** Let `Θ = 2 (e₁ + e₂)`. There are integer tensors
`Ψ_0, …, Ψ_Θ` such that (a) `∑_N Ψ_N` is the product of the diagonal tensors of the states of size
`μ` and energy `e₁` (at `a, c`) and of size `ν` and energy `e₂` (at `b, d`); (b) `Ψ_N` is a sum of
at most `(N + 1) P(N)` products of a function of `(s_a, s_d)` and one of `(s_b, s_c)`; (c) `Ψ_N`
is a sum of at most `(N' + 1) P(N')` products of a function of `(s_a, s_b)` and one of
`(s_c, s_d)`, where `N' = Θ - N`. -/
theorem exists_crossing_identity (μ ν e₁ e₂ : ℕ) :
    ∃ Ψ : Fin (2 * (e₁ + e₂) + 1) → ↥(states μ e₁) → ↥(states ν e₂) → ↥(states μ e₁) →
        ↥(states ν e₂) → ℤ,
      (∀ a b c d, ∑ N, Ψ N a b c d = (if a = c then 1 else 0) * (if b = d then 1 else 0)) ∧
      (∀ N : Fin (2 * (e₁ + e₂) + 1),
          ∃ (g : Fin ((N.val + 1) * stateCount N) → ↥(states μ e₁) × ↥(states ν e₂) → ℤ)
        (h : Fin ((N.val + 1) * stateCount N) → ↥(states ν e₂) × ↥(states μ e₁) → ℤ),
        ∀ a b c d, Ψ N a b c d = ∑ k, g k (a, d) * h k (b, c)) ∧
      (∀ N : Fin (2 * (e₁ + e₂) + 1), ∀ N', N' = 2 * (e₁ + e₂) - N.val →
        ∃ (g : Fin ((N' + 1) * stateCount N') → ↥(states μ e₁) × ↥(states ν e₂) → ℤ)
        (h : Fin ((N' + 1) * stateCount N') → ↥(states μ e₁) × ↥(states ν e₂) → ℤ),
        ∀ a b c d, Ψ N a b c d = ∑ k, g k (a, b) * h k (c, d)) := by
  obtain ⟨ε, hε⟩ := prop_identity_one μ ν
  have hrefl (a : ↥(states μ e₁)) (b : ↥(states ν e₂)) (c : ↥(states μ e₁)) (d : ↥(states ν e₂)) :=
    prop_identity_reflection_coeff (word a) (word b) (word c).swap (word d).swap
      (wordEnergy_word a) (wordEnergy_word b)
      ((wordEnergy_swap _).trans (wordEnergy_word c))
      ((wordEnergy_swap _).trans (wordEnergy_word d))
  refine ⟨fun N a b c d => ε * (psi (X : ℤ[X]) (word a) (word b) (word c).swap (word d).swap).coeff
    N, fun a b c d => ?_, fun N => ?_, fun N _ hN' => ?_⟩
  · rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
      show (∑ N ∈ range (2 * (e₁ + e₂) + 1), (psi (X : ℤ[X]) (word a) (word b) (word c).swap
          (word d).swap).coeff N) = psi (1 : ℤ) (word a) (word b) (word c).swap (word d).swap by
        simpa [← coe_evalRingHom, map_psi, show evalRingHom (1 : ℤ) X = 1 from eval_X] using
          (eval_eq_sum_range' (x := (1 : ℤ)) (Nat.lt_succ_of_le (hrefl a b c d).1)).symm,
      hε _ _ _ _ (word_strictMono a).1 (word_strictMono a).2 (word_strictMono b).1
        (word_strictMono b).2 (word_strictMono c).2 (word_strictMono c).1 (word_strictMono d).2
        (word_strictMono d).1, ← mul_assoc, Int.units_coe_mul_self ε, one_mul, Word.swap_swap,
      Word.swap_swap, ite_and]
    simp only [word_injective.eq_iff]
    split_ifs <;> simp
  · obtain ⟨g, h, hgh⟩ := prop_identity_coefficients μ ν N
    exact ⟨fun k p => ε * g k (word p.1, (word p.2).swap),
      fun k p => h k (word p.1, (word p.2).swap), fun a b c d => by
        simp only [hgh, Finset.mul_sum, mul_assoc]⟩
  · subst hN'
    obtain ⟨g, h, hgh⟩ := prop_identity_coefficients μ ν (2 * (e₁ + e₂) - N)
    exact ⟨fun k p => ε * g k (word p.1, word p.2),
      fun k p => h k ((word p.2).swap, (word p.1).swap), fun a b c d => by
        simp only [(hrefl a b c d).2 N (2 * (e₁ + e₂) - N) (by omega), hgh, Finset.mul_sum,
          mul_assoc]⟩

end Cslib.Circuits.Arithmetic.Separation.Curvature
