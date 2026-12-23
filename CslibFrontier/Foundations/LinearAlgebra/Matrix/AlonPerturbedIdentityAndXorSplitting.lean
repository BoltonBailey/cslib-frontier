/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HadamardRank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Char-`p` Lucas Hadamard-power rank, Alon perturbed-identity, and `I_N = A ⊕ B` splitting

Matrix rank bounds via Hadamard powers, Frobenius digit factorization, trace–Frobenius geometry,
and Boolean XOR-splittings of the identity matrix:

* Over any field `K`, entrywise `k`-th powers satisfy the symmetric-power rank bound
  `(M.map (· ^ k)).rank ≤ (M.rank + k - 1).choose k`, and in characteristic `p` this factors
  multiplicatively across the base-`p` digits of `k`.
* Applying the char-`p` digit-product bound at `k = p ^ f - 1` yields finite-field zero-diagonal,
  off-diagonal-nonzero dimension bounds `N ≤ C(r + p - 2, p - 1) ^ f + 1` (and `N ≤ r ^ f + 1`
  over `𝔽_{2^f}`), attained with equality at rank `2` and `N = |K| + 1` by the alternating
  bilinear form on `ℙ¹(K)`.
* Over `ℝ`, combining the trace–Frobenius inequality
  (`Cslib.Matrix.PartialTransposeCrossing.norm_trace_sq_le_rank_mul_frobSq`) with the
  Hadamard-power rank bound formalizes the perturbed-identity rank lower bound of N. Alon
  (*Perturbed identity matrices have high rank: proof and applications*, Combin. Probab. Comput.
  18 (2009), 3–15; exact paper locators unverified offline) on the explicit non-vacuous regime
  `64 ≤ N` and `1 / √N ≤ ε ≤ 1 / 8`, with explicit constant `1 / 384` (versus Alon's `ε ≤ 1 / 4`
  upper endpoint).
* For Boolean XOR-splittings `I_N = A ⊕ B` with at most `b₀` diagonal ones in `B` and row
  codegree at most `d`, every field `F` satisfies the sharp rank bound `N ≤ b₀ + (d + 2) * r ^ 2`
  without assuming symmetry, complemented by symmetric symplectic polar-space `W(2d - 1, 2 ^ m)`
  constructions with sublinear `ZMod 2`-rank at most `1 + (2 * d) ^ m`.

## Main results

* `Cslib.ForMathlib.Matrix.rank_hadamardPow_le_choose`: over any field `K`,
  `(M.map (· ^ k)).rank ≤ (M.rank + k - 1).choose k` for all `k : ℕ`.
* `Cslib.ForMathlib.Matrix.rank_hadamardPow_charP_le_prod_digits`: in characteristic `p`, the
  Hadamard-power rank factors across base-`p` digits of `k` for all `k : ℕ`.
* `Cslib.ForMathlib.Matrix.card_le_choose_pow_succ_of_zeroDiag_offDiag_ne_zero` and
  `Cslib.ForMathlib.Matrix.card_le_rank_pow_succ_of_zeroDiag_offDiag_ne_zero_charTwo`: sharp
  finite-field zero-diagonal, off-diagonal-nonzero dimension bounds
  `N ≤ C(r + p - 2, p - 1) ^ f + 1` and `N ≤ r ^ f + 1` over `𝔽_{2^f}`.
* `Cslib.ForMathlib.Matrix.exists_zeroDiag_offDiag_ne_zero_rank_two_card_succ`: exact `ℙ¹(K)`
  rank-`2` attainment of `N = |K| + 1` over every finite field `K`.
* `Cslib.ForMathlib.Matrix.alon_perturbed_identity_choose_ge` and
  `Cslib.ForMathlib.Matrix.alon_perturbed_identity_rank_gt`: Alon's perturbed-identity binomial and
  asymptotic rank lower bounds for `64 ≤ N`.
* `Cslib.ForMathlib.Matrix.identity_xor_codegree_card_le`: sharp all-field `I_N = A ⊕ B` codegree
  rank lower bound `N ≤ b₀ + (d + 2) * r ^ 2`.
* `Cslib.ForMathlib.Matrix.exists_symplectic_identity_xor_zmodTwo_rank_le`: symplectic
  `W(2d - 1, 2 ^ m)` Boolean XOR-splitting of `I_N` with `ZMod 2` rank at most `1 + (2 * d) ^ m`.
-/

public section

open Finset Matrix
open scoped BigOperators Matrix

namespace Cslib.ForMathlib.Matrix

/-! ### Section 1: Hadamard-power rank bounds and finite-field zero-diagonal laws -/

/-- Over any field, entrywise `k`-th powers satisfy
`(M.map (· ^ k)).rank ≤ (M.rank + k - 1).choose k`. -/
theorem rank_hadamardPow_le_choose {K α β : Type*} [Field K] [Finite β]
    (M : Matrix α β K) {k : ℕ} :
    (M.map fun x => x ^ k).rank ≤ (M.rank + k - 1).choose k := by
  classical
  obtain ⟨C, D, hM⟩ := Matrix.exists_eq_mul_rank M
  let r := M.rank
  let φ : (Fin k → Fin r) → Sym (Fin r) k := fun f =>
    ⟨Finset.univ.val.map f, by
      simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]⟩
  let A : Matrix α (Sym (Fin r) k) K := Matrix.of fun i s =>
    (#(univ.filter fun f : Fin k → Fin r => φ f = s) : K) * (s.val.map fun t => C i t).prod
  let B : Matrix (Sym (Fin r) k) β K := Matrix.of fun s j => (s.val.map fun t => D t j).prod
  have hdecomp : M.map (fun x => x ^ k) = A * B := by
    ext i j
    simp only [Matrix.map_apply, hM, Matrix.mul_apply, A, B, Matrix.of_apply]
    rw [Fintype.sum_pow]
    simp_rw [Finset.prod_mul_distrib]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (univ : Finset (Sym (Fin r) k)))
      (g := φ) fun _ _ => mem_univ _]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hconst : ∀ f ∈ univ.filter (fun f : Fin k → Fin r => φ f = s),
        (∏ a : Fin k, C i (f a)) * (∏ a : Fin k, D (f a) j) =
          (s.val.map fun t => C i t).prod * (s.val.map fun t => D t j).prod := fun f hf => by
      rw [← (Finset.mem_filter.mp hf).2]
      simp only [φ, Multiset.map_map, Finset.prod_eq_multiset_prod, Function.comp_def]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  rw [hdecomp]
  exact (Matrix.rank_mul_le_left A B).trans <| (Matrix.rank_le_card_width A).trans_eq <| by
    rw [Sym.card_sym_eq_choose, Fintype.card_fin]

private theorem digits_pow_sub_one {p : ℕ} (hp : 2 ≤ p) :
    ∀ f : ℕ, Nat.digits p (p ^ f - 1) = List.replicate f (p - 1)
  | 0 => by simp only [pow_zero, Nat.sub_self, Nat.digits_zero, List.replicate_zero]
  | f + 1 => by
    have hpf : 1 ≤ p ^ f := Nat.one_le_pow f p (by omega)
    have hle : p ≤ p * p ^ f := Nat.le_mul_of_pos_right p (by omega)
    have heq : p ^ (f + 1) - 1 = (p - 1) + p * (p ^ f - 1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      omega
    rw [Nat.digits_def' (by omega) (by omega), heq, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega), Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt (by omega), zero_add, digits_pow_sub_one hp f, List.replicate_succ]

/-- In characteristic `p`, the rank of the `k`-th Hadamard power is bounded by the product of
`(M.rank + d - 1).choose d` over the base-`p` digits `d` of `k` (for all `k : ℕ`). -/
theorem rank_hadamardPow_charP_le_prod_digits {K α β : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [Finite α] [Finite β] (M : Matrix α β K) {k : ℕ} :
    (M.map fun x => x ^ k).rank ≤
      ((Nat.digits p k).map fun d => (M.rank + d - 1).choose d).prod := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  induction k using Nat.strong_induction_on generalizing M with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa only [Nat.digits_zero, List.map_nil, List.prod_nil, Nat.choose_zero_right] using
        rank_hadamardPow_le_choose (k := 0) M
    · rw [Nat.digits_def' hp hk, List.map_cons, List.prod_cons]
      let Af : Matrix α β K := M.map (frobenius K p)
      have hhad : M.map (fun x => x ^ k) =
          Matrix.of fun i j =>
            (M.map fun x => x ^ (k % p)) i j * (Af.map fun x => x ^ (k / p)) i j := by
        ext i j
        simp only [Af, Matrix.map_apply, Matrix.of_apply, frobenius_def, ← pow_mul, ← pow_add,
          Nat.mod_add_div]
      rw [hhad]
      refine (Cslib.ForMathlib.Matrix.rank_hadamard_le _ _).trans
        (Nat.mul_le_mul (rank_hadamardPow_le_choose M) ?_)
      simpa only [Af, Matrix.rank_map_of_field] using ih (k / p) (Nat.div_lt_self hk hp) Af

private theorem rank_allOnes_le_one (K : Type*) [Field K] (N : ℕ) :
    (Matrix.of fun (_ _ : Fin N) => (1 : K)).rank ≤ 1 := by
  simpa only [mul_one] using Matrix.rank_outer_le_one (fun _ : Fin N => (1 : K)) (fun _ => 1)

/-- Any `N × N` matrix over a finite field `K` of cardinality `p ^ f` with zero diagonal and
nonzero off-diagonal entries satisfies `N ≤ ((M.rank + p - 2).choose (p - 1)) ^ f + 1`. -/
theorem card_le_choose_pow_succ_of_zeroDiag_offDiag_ne_zero {K : Type*} [Field K] [Fintype K]
    {p f N : ℕ} [Fact p.Prime] [CharP K p] (hcard : Fintype.card K = p ^ f)
    (M : Matrix (Fin N) (Fin N) K) (hdiag : ∀ i, M i i = 0) (hoff : ∀ i j, i ≠ j → M i j ≠ 0) :
    N ≤ ((M.rank + p - 2).choose (p - 1)) ^ f + 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hk0 : p ^ f - 1 ≠ 0 := by
    have := Fintype.one_lt_card (α := K)
    omega
  let J : Matrix (Fin N) (Fin N) K := Matrix.of fun _ _ => (1 : K)
  have hJI : J - 1 = M.map (fun x => x ^ (p ^ f - 1)) := by
    ext i j
    simp only [J, Matrix.sub_apply, Matrix.of_apply, Matrix.map_apply]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, sub_self, hdiag i, zero_pow hk0]
    · simp only [Matrix.one_apply_ne hij, sub_zero, ← hcard,
        FiniteField.pow_card_sub_one_eq_one (M i j) (hoff i j hij)]
  have hsub := Matrix.rank_sub_le J (J - 1)
  rw [sub_sub_cancel, Matrix.rank_one, Fintype.card_fin, hJI] at hsub
  have hJ : J.rank ≤ 1 := rank_allOnes_le_one K N
  have hdig := rank_hadamardPow_charP_le_prod_digits (k := p ^ f - 1) M
  rw [digits_pow_sub_one hp2 f, List.map_replicate, List.prod_replicate,
    show M.rank + (p - 1) - 1 = M.rank + p - 2 by omega] at hdig
  omega

/-- Over a finite field `K` of cardinality `2 ^ f`, any `N × N` zero-diagonal, off-diagonal-nonzero
matrix satisfies `N ≤ M.rank ^ f + 1`. -/
theorem card_le_rank_pow_succ_of_zeroDiag_offDiag_ne_zero_charTwo {K : Type*} [Field K]
    [Fintype K] {f N : ℕ} (hcard : Fintype.card K = 2 ^ f)
    (M : Matrix (Fin N) (Fin N) K) (hdiag : ∀ i, M i i = 0) (hoff : ∀ i j, i ≠ j → M i j ≠ 0) :
    N ≤ M.rank ^ f + 1 := by
  have hf1 : f ≠ 0 := fun h => by
    have := Fintype.one_lt_card (α := K)
    rw [h, pow_zero] at hcard
    omega
  have : CharP K 2 :=
    FiniteField.even_card_iff_char_two.mpr (hcard ▸ Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hf1)) ▸
      ringChar.charP K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [Nat.add_sub_cancel, show 2 - 1 = 1 from rfl, Nat.choose_one_right] using
    card_le_choose_pow_succ_of_zeroDiag_offDiag_ne_zero (p := 2) hcard M hdiag hoff

/-- Exact rank-`2` attainment via `ℙ¹(K)`: over every finite field `K`, there exists a
`(|K| + 1) × (|K| + 1)` matrix of rank `2` with zero diagonal and nonzero off-diagonal entries. -/
theorem exists_zeroDiag_offDiag_ne_zero_rank_two_card_succ (K : Type*) [Field K] [Fintype K] :
    ∃ M : Matrix (Fin (Fintype.card K + 1)) (Fin (Fintype.card K + 1)) K,
      M.rank = 2 ∧ (∀ i, M i i = 0) ∧ (∀ i j, i ≠ j → M i j ≠ 0) := by
  let q := Fintype.card K
  let e : Fin q ≃ K := (Fintype.equivFin K).symm
  let a : Fin (q + 1) → K := fun i => if i.val < q then 1 else 0
  let b : Fin (q + 1) → K := fun i => if h : i.val < q then e ⟨i.val, h⟩ else 1
  let M : Matrix (Fin (q + 1)) (Fin (q + 1)) K := Matrix.of fun i j => a i * b j - b i * a j
  refine ⟨M, le_antisymm ?_ ?_, fun i => by simp only [M, Matrix.of_apply, mul_comm, sub_self],
    fun i j hij => ?_⟩
  · exact (Matrix.rank_sub_le (Matrix.of fun i j => a i * b j)
      (Matrix.of fun i j => b i * a j)).trans
      (Nat.add_le_add (Matrix.rank_outer_le_one a b) (Matrix.rank_outer_le_one b a))
  · have hqpos : 0 < q := Fintype.card_pos
    let idx : Fin 2 → Fin (q + 1) := ![⟨0, by omega⟩, ⟨q, by omega⟩]
    have hdet : (M.submatrix idx idx).det ≠ 0 := by
      simp only [Matrix.det_fin_two, M, idx, a, b, Matrix.submatrix_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, hqpos, lt_irrefl, ↓reduceIte, ↓reduceDIte]
      ring_nf
      exact one_ne_zero
    simpa only [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] using
      Matrix.rank_submatrix_le_of_finite_width M idx idx
  · simp only [M, a, b, Matrix.of_apply]
    by_cases hi : i.val < q <;> by_cases hj : j.val < q
    · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, one_mul, mul_one, sub_ne_zero]
      exact fun h => hij (Fin.ext (congrArg Fin.val (e.injective h)).symm)
    · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, mul_one, mul_zero, sub_zero, ne_eq,
        one_ne_zero, not_false_eq_true]
    · simp only [hi, hj, ↓reduceIte, ↓reduceDIte, zero_mul, one_mul, zero_sub, neg_ne_zero,
        ne_eq, one_ne_zero, not_false_eq_true]
    · exact absurd (Fin.ext (by omega : i.val = j.val)) hij

/-! ### Section 2: Alon's perturbed-identity rank lower bounds -/

/-- Alon's polynomial-method binomial bound for real perturbed-identity matrices: if
`|M i i| ≥ 1/2`, `|M i j| ≤ ε` off-diagonal, and `(m - 1) * (2 * ε) ^ (2 * k) ≤ 1`, then
`m ≤ 2 * (M.rank + k - 1).choose k`. -/
theorem alon_perturbed_identity_choose_ge {N m k : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (M : Matrix (Fin N) (Fin N) ℝ) {ε : ℝ}
    (hdiag : ∀ i, (1 : ℝ) / 2 ≤ |M i i|) (hoff : ∀ i j, i ≠ j → |M i j| ≤ ε)
    (hbal : ((m - 1 : ℕ) : ℝ) * (2 * ε) ^ (2 * k) ≤ 1) :
    m ≤ 2 * (M.rank + k - 1).choose k := by
  let emb : Fin m → Fin N := Fin.castLE hmN
  let A : Matrix (Fin m) (Fin m) ℝ := M.submatrix emb emb
  let A' : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => (A i i)⁻¹) * A
  have hArank : A'.rank ≤ M.rank :=
    (Matrix.rank_mul_le_right _ A).trans (Matrix.rank_submatrix_le_of_finite_width M emb emb)
  have hAdiag_ne (i : Fin m) : A i i ≠ 0 := fun h0 => by
    have h : (1 : ℝ) / 2 ≤ |A i i| := hdiag (emb i)
    rw [h0, abs_zero] at h
    linarith
  have hA'diag (i : Fin m) : A' i i = 1 := by
    simpa only [A', Matrix.diagonal_mul] using inv_mul_cancel₀ (hAdiag_ne i)
  have hA'off (i j : Fin m) (hij : i ≠ j) : |A' i j| ≤ 2 * ε := by
    simp only [A', Matrix.diagonal_mul, abs_mul, abs_inv]
    have h1 : (1 : ℝ) / 2 ≤ |A i i| := hdiag (emb i)
    have hinv : |A i i|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    exact mul_le_mul hinv (hoff (emb i) (emb j) (fun h => hij (Fin.castLE_injective hmN h)))
      (abs_nonneg _) (by norm_num)
  let B : Matrix (Fin m) (Fin m) ℝ := A'.map fun x => x ^ k
  have hBtr : B.trace = (m : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, B, Matrix.map_apply, hA'diag, one_pow,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hBfrob : ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 ≤ 2 * (m : ℝ) := by
    have hrow (i : Fin m) : ∑ j : Fin m, (B i j) ^ 2 ≤ 2 := by
      rw [← Finset.add_sum_erase _ _ (mem_univ i)]
      have hoff_sum : ∑ j ∈ univ.erase i, (B i j) ^ 2 ≤
          ((m - 1 : ℕ) : ℝ) * (2 * ε) ^ (2 * k) := by
        calc ∑ j ∈ univ.erase i, (B i j) ^ 2
            ≤ ∑ _j ∈ univ.erase i, (2 * ε) ^ (2 * k) := Finset.sum_le_sum fun j hj => by
              simp only [B, Matrix.map_apply]
              rw [← sq_abs, abs_pow, ← pow_mul, mul_comm k 2]
              exact pow_le_pow_left₀ (abs_nonneg _) (hA'off i j (mem_erase.mp hj).1.symm) (2 * k)
          _ = ((m - 1 : ℕ) : ℝ) * (2 * ε) ^ (2 * k) := by
              simp only [Finset.sum_const, card_erase_of_mem (mem_univ i), card_univ,
                Fintype.card_fin, nsmul_eq_mul]
      have hbi : (B i i) ^ 2 = 1 := by simp only [B, Matrix.map_apply, hA'diag i, one_pow]
      linarith
    simpa only [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using
      Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin m))) => hrow i
  have htf : (m : ℝ) ^ 2 ≤ (B.rank : ℝ) * ∑ i : Fin m, ∑ j : Fin m, (B i j) ^ 2 := by
    simpa only [hBtr, Cslib.Matrix.PartialTransposeCrossing.frobSq, Real.norm_eq_abs, sq_abs]
      using Cslib.Matrix.PartialTransposeCrossing.norm_trace_sq_le_rank_mul_frobSq B
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_le_nat : m ≤ 2 * B.rank := by
    have h1 := htf.trans (mul_le_mul_of_nonneg_left hBfrob (Nat.cast_nonneg _))
    exact_mod_cast (show (m : ℝ) ≤ 2 * (B.rank : ℝ) by nlinarith)
  have hBrk : B.rank ≤ (M.rank + k - 1).choose k :=
    (rank_hadamardPow_le_choose A').trans (Nat.choose_le_choose k (by omega))
  omega

private theorem alon_pow_le_two_mul_choose {N k : ℕ} (hN : 1 ≤ N)
    (M : Matrix (Fin N) (Fin N) ℝ) {ε : ℝ} (hε : 0 < ε)
    (hdiag : ∀ i, (1 : ℝ) / 2 ≤ |M i i|) (hoff : ∀ i j, i ≠ j → |M i j| ≤ ε)
    (hXle : (1 / (4 * ε ^ 2)) ^ k ≤ (N : ℝ)) :
    (1 / (4 * ε ^ 2)) ^ k ≤ 2 * (((M.rank + k - 1).choose k : ℕ) : ℝ) := by
  set X : ℝ := (1 / (4 * ε ^ 2)) ^ k
  let m : ℕ := min N (⌊X⌋₊ + 1)
  have hbal : ((m - 1 : ℕ) : ℝ) * (2 * ε) ^ (2 * k) ≤ 1 := by
    have hle : m - 1 ≤ ⌊X⌋₊ := Nat.sub_le_of_le_add (min_le_right _ _)
    have hcast : ((m - 1 : ℕ) : ℝ) ≤ X := (Nat.cast_le.mpr hle).trans (Nat.floor_le (by positivity))
    have hXinv : X * (2 * ε) ^ (2 * k) = 1 := by
      rw [show (2 * ε) ^ (2 * k) = (4 * ε ^ 2) ^ k by
        rw [pow_mul]
        ring, ← mul_pow, one_div_mul_cancel (by positivity), one_pow]
    nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2 * ε) (2 * k)]
  have hXlem : X ≤ (m : ℝ) := by
    rcases le_total N (⌊X⌋₊ + 1) with h | h
    · simpa only [m, min_eq_left h] using hXle
    · simpa only [m, min_eq_right h, Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one X).le
  exact hXlem.trans (by exact_mod_cast
    alon_perturbed_identity_choose_ge (le_min hN (by omega)) (min_le_left _ _) M hdiag hoff hbal)

/-- Alon's perturbed-identity rank lower bound (non-vacuous across all `64 ≤ N`, where
`[1 / √N, 1 / 8]` is nonempty): `Real.log N / (384 * ε ^ 2 * Real.log (1 / ε)) < M.rank`. -/
theorem alon_perturbed_identity_rank_gt {N : ℕ} (hN : 64 ≤ N) (M : Matrix (Fin N) (Fin N) ℝ)
    {ε : ℝ} (hε_lo : 1 / √(N : ℝ) ≤ ε) (hε_hi : ε ≤ 1 / 8)
    (hdiag : ∀ i, (1 : ℝ) / 2 ≤ |M i i|) (hoff : ∀ i j, i ≠ j → |M i j| ≤ ε) :
    Real.log (N : ℝ) / (384 * ε ^ 2 * Real.log (1 / ε)) < (M.rank : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN64 : (64 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hεpos : 0 < ε := lt_of_lt_of_le (by positivity) hε_lo
  have hlog2_pos : 0 < Real.log (1 / (2 * ε)) :=
    Real.log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))
  have hlog_pos : 0 < Real.log (1 / ε) :=
    Real.log_pos ((lt_div_iff₀ hεpos).mpr (by linarith))
  have hlog2_lt : Real.log (1 / (2 * ε)) < Real.log (1 / ε) :=
    Real.log_lt_log (by positivity) ((div_lt_div_iff₀ (by positivity) hεpos).mpr (by linarith))
  by_cases hsmall : Real.log (N : ℝ) < 48 * Real.log (1 / ε)
  · have hεsq : 1 / (N : ℝ) ≤ ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hε_lo 2
      rwa [div_pow, one_pow, Real.sq_sqrt hNpos.le] at hsq
    have hX1 : (1 / (4 * ε ^ 2)) ^ 1 ≤ (N : ℝ) := by
      rw [pow_one, div_le_iff₀ (by positivity)]
      have := (div_le_iff₀ hNpos).mp hεsq
      linarith
    have hch1 := alon_pow_le_two_mul_choose (by omega) M hεpos hdiag hoff hX1
    simp only [pow_one, Nat.add_sub_cancel, Nat.choose_one_right] at hch1
    have hbound : Real.log (N : ℝ) / (384 * ε ^ 2 * Real.log (1 / ε)) < 1 / (8 * ε ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hεpos]
    have h2 : 1 / (8 * ε ^ 2) = (1 / (4 * ε ^ 2)) / 2 := by ring
    linarith
  · push Not at hsmall
    by_contra hle
    push Not at hle
    let r := M.rank
    let L : ℝ := Real.log (N : ℝ) / (2 * Real.log (1 / (2 * ε)))
    have hL_gt : Real.log (N : ℝ) / (2 * Real.log (1 / ε)) < L :=
      div_lt_div_of_pos_left (Real.log_pos (by linarith)) (by positivity) (by linarith)
    have hL24 : 24 < L :=
      ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans_lt hL_gt
    let k : ℕ := ⌊L⌋₊
    have hk24 : 24 ≤ k := Nat.le_floor hL24.le
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_gt : (23 / 24 : ℝ) * L < (k : ℝ) := by linarith [Nat.sub_one_lt_floor L]
    have hk_log : 23 * Real.log (N : ℝ) < 48 * (k : ℝ) * Real.log (1 / ε) := by
      have h1 : (23 / 24 : ℝ) * (Real.log (N : ℝ) / (2 * Real.log (1 / ε))) < (k : ℝ) :=
        (mul_lt_mul_of_pos_left hL_gt (by norm_num)).trans hk_gt
      have h2 := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < 48 * Real.log (1 / ε))
      have h3 : (23 / 24 : ℝ) * (Real.log (N : ℝ) / (2 * Real.log (1 / ε))) *
          (48 * Real.log (1 / ε)) = 23 * Real.log (N : ℝ) := by
        field_simp
        ring
      linarith
    have hXleN : (1 / (4 * ε ^ 2)) ^ k ≤ (N : ℝ) := by
      rw [← Real.log_le_log_iff (by positivity) hNpos, Real.log_pow,
        show (1 : ℝ) / (4 * ε ^ 2) = (1 / (2 * ε)) ^ 2 by ring, Real.log_pow, Nat.cast_ofNat]
      have hmul := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by linarith) : (k : ℝ) ≤ L)
      linarith
    have hch := alon_pow_le_two_mul_choose (by omega) M hεpos hdiag hoff hXleN
    have hbase : 3 * ((r + k - 1 : ℕ) : ℝ) / (k : ℝ) ≤ 1 / (15 * ε ^ 2) := by
      have hr : (r : ℝ) * (384 * ε ^ 2 * Real.log (1 / ε)) ≤ Real.log (N : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hle
      have hrk : 184 * ε ^ 2 * (r : ℝ) < (k : ℝ) := by nlinarith
      have h64 : 64 * ε ^ 2 * (k : ℝ) ≤ (k : ℝ) := by
        nlinarith [show 64 * ε ^ 2 ≤ 1 by nlinarith]
      have hsum : ((r + k - 1 : ℕ) : ℝ) ≤ (r : ℝ) + (k : ℝ) := by
        exact_mod_cast (show r + k - 1 ≤ r + k by omega)
      rw [div_le_div_iff₀ hk_pos (by positivity)]
      nlinarith
    have hch_ub : (((r + k - 1).choose k : ℕ) : ℝ) ≤ (1 / (15 * ε ^ 2)) ^ k :=
      (Nat.choose_le_three_mul_div_pow (r + k - 1) k).trans
        (pow_le_pow_left₀ (by positivity) hbase k)
    have hfinal : (1 / (4 * ε ^ 2)) ^ k ≤ 2 * (1 / (15 * ε ^ 2)) ^ k :=
      hch.trans (mul_le_mul_of_nonneg_left hch_ub (by norm_num))
    have hmul15 := mul_le_mul_of_nonneg_right hfinal (by positivity : (0 : ℝ) ≤ (15 * ε ^ 2) ^ k)
    have hlhs : (1 / (4 * ε ^ 2)) ^ k * (15 * ε ^ 2) ^ k = (15 / 4 : ℝ) ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
    have hrhs : 2 * (1 / (15 * ε ^ 2)) ^ k * (15 * ε ^ 2) ^ k = 2 := by
      rw [mul_assoc, ← mul_pow, one_div_mul_cancel (by positivity), one_pow, mul_one]
    rw [hlhs, hrhs] at hmul15
    linarith [le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 15 / 4) (by omega : k ≠ 0)]

/-! ### Section 3: All-field `I_N = A ⊕ B` codegree bounds and symplectic `W(2d - 1, 2^m)` -/

private theorem card_le_add_two_of_codegree {N d : ℕ} {B : Matrix (Fin N) (Fin N) Bool}
    (hcodeg : ∀ i j, i ≠ j → #(univ.filter fun c : Fin N => B i c = true ∧ B j c = true) ≤ d)
    {X : Finset (Fin N)} {u v : Fin N} (huv : u ≠ v)
    (hX : ∀ c ∈ X, c ≠ u → c ≠ v → B u c = true ∧ B v c = true) : #X ≤ d + 2 := by
  have hsub : X ⊆ {u, v} ∪ univ.filter fun c : Fin N => B u c = true ∧ B v c = true := by
    intro c hc
    by_cases h1 : c = u
    · simp [h1]
    · by_cases h2 : c = v
      · simp [h2]
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hX c hc h1 h2⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le {u, v} (univ.filter fun c : Fin N => B u c = true ∧ B v c = true)
  have h3 : #({u, v} : Finset (Fin N)) ≤ 2 := Finset.card_le_two
  have h4 := hcodeg u v huv
  omega

/-- All-field rank lower bound for Boolean XOR-splittings `I_N = A ⊕ B` with at most `b₀` diagonal
ones in `B` and row codegree at most `d`: `N ≤ b₀ + (d + 2) * r ^ 2`. -/
theorem identity_xor_codegree_card_le (F : Type*) [Field F] {N b₀ d : ℕ}
    (A B : Matrix (Fin N) (Fin N) Bool)
    (hx : ∀ i j, xor (A i j) (B i j) = decide (i = j))
    (hdiag : #(univ.filter fun i : Fin N => B i i = true) ≤ b₀)
    (hcodeg : ∀ i j, i ≠ j → #(univ.filter fun c : Fin N => B i c = true ∧ B j c = true) ≤ d) :
    let r := (A.map fun b => if b then (1 : F) else 0).rank
    N ≤ b₀ + (d + 2) * r ^ 2 := by
  classical
  let AF : Matrix (Fin N) (Fin N) F := A.map fun b => if b then (1 : F) else 0
  let r := AF.rank
  change N ≤ b₀ + (d + 2) * r ^ 2
  let S : Finset (Fin N) := univ.filter fun i : Fin N => ¬ B i i = true
  have hNS : N ≤ b₀ + #S := by
    have hpart := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (p := fun i => B i i = true)
    change _ + #S = _ at hpart
    rw [Finset.card_univ, Fintype.card_fin] at hpart
    omega
  have hdiagA (i : Fin N) (hi : i ∈ S) : AF i i = 1 := by
    have hxi := hx i i
    rw [Bool.eq_false_iff.mpr (mem_filter.mp hi).2, Bool.xor_false, decide_eq_true rfl] at hxi
    simp only [AF, Matrix.map_apply, hxi, ↓reduceIte]
  have hA_true (i j : Fin N) (hne : AF i j ≠ 0) : A i j = true :=
    Bool.eq_true_of_not_eq_false fun h =>
      hne (by simp only [AF, Matrix.map_apply, h, Bool.false_eq_true, ↓reduceIte])
  have hAF_eq_one (i j : Fin N) (hne : AF i j ≠ 0) : AF i j = 1 := by
    simp only [AF, Matrix.map_apply, hA_true i j hne, ↓reduceIte]
  have hAF_off_B (i j : Fin N) (hij : i ≠ j) (hne : AF i j ≠ 0) : B i j = true := by
    simpa only [hA_true i j hne, hij, decide_false, Bool.true_xor, Bool.not_eq_false'] using hx i j
  obtain ⟨κ, ι, hι, hspan, hli⟩ := exists_linearIndependent' F (fun i : S => AF i.val)
  let _ := @Fintype.ofFinite κ (Finite.of_injective ι hι)
  let I : Finset (Fin N) := univ.image fun k : κ => (ι k).val
  have hIr : #I ≤ r := Finset.card_image_le.trans <| (finrank_span_eq_card hli).symm.trans_le <|
    (Submodule.finrank_mono (Submodule.span_mono
      (show Set.range ((fun i : S => AF i.val) ∘ ι) ⊆ Set.range AF.row from
        fun _ ⟨k, hk⟩ => ⟨(ι k).val, hk⟩))).trans_eq AF.finrank_span_range_row
  have hlincomb (c : Fin N) (hc : c ∈ S) :
      ∃ lam : Fin N → F, ∀ j : Fin N, AF c j = ∑ u ∈ I, lam u * AF u j := by
    have hsub : Set.range ((fun i : S => AF i.val) ∘ ι) ⊆ Set.range fun u : I => AF u.val :=
      fun _ ⟨k, hk⟩ => ⟨⟨(ι k).val, mem_image_of_mem _ (mem_univ k)⟩, hk⟩
    have hmem : AF c ∈ Submodule.span F (Set.range fun u : I => AF u.val) :=
      Submodule.span_mono hsub (hspan.symm ▸ Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩)
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
    refine ⟨fun u => if hu : u ∈ I then g ⟨u, hu⟩ else 0, fun j => ?_⟩
    rw [← congrFun hg j, Finset.sum_apply, ← Finset.sum_coe_sort I]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul, x.property, ↓reduceDIte]
  let O (u v : Fin N) : Finset (Fin N) := S.filter fun c => AF u c ≠ 0 ∧ AF v c ≠ 0
  have hO_card (u v : Fin N) (huv : u ≠ v) : #(O u v) ≤ d + 2 :=
    card_le_add_two_of_codegree hcodeg huv fun c hc hcu hcv =>
      ⟨hAF_off_B u c hcu.symm (mem_filter.mp hc).2.1,
        hAF_off_B v c hcv.symm (mem_filter.mp hc).2.2⟩
  let P (u : Fin N) : Finset (Fin N) := S.filter fun c => AF u c ≠ 0 ∧ ∀ v ∈ I, v ≠ u → AF v c = 0
  have hP_card (u : Fin N) (hu : u ∈ I) : #(P u) ≤ d + 2 := by
    rcases le_or_gt #(P u) 1 with hle1 | hgt1
    · omega
    · obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hgt1
      have hBedge (c : Fin N) (hc : c ∈ P u) (c' : Fin N) (hc' : c' ∈ P u) (hcc' : c ≠ c') :
          B c c' = true := by
        obtain ⟨hcS, hcu_ne, hcv_zero⟩ := mem_filter.mp hc
        obtain ⟨_, hc'u_ne, hc'v_zero⟩ := mem_filter.mp hc'
        obtain ⟨lam, hlam⟩ := hlincomb c hcS
        have hsum (x : Fin N) (hx1 : AF u x ≠ 0) (hx0 : ∀ v ∈ I, v ≠ u → AF v x = 0) :
            ∑ v ∈ I, lam v * AF v x = lam u := by
          rw [Finset.sum_eq_single_of_mem u hu fun v hv hvu => by rw [hx0 v hv hvu, mul_zero],
            hAF_eq_one u x hx1, mul_one]
        have hAFcc' : AF c c' = 1 :=
          (hlam c').trans ((hsum c' hc'u_ne hc'v_zero).trans
            ((hsum c hcu_ne hcv_zero).symm.trans ((hlam c).symm.trans (hdiagA c hcS))))
        exact hAF_off_B c c' hcc' (hAFcc'.symm ▸ one_ne_zero)
      exact card_le_add_two_of_codegree hcodeg hne fun c hc h1 h2 =>
        ⟨hBedge c₁ hc₁ c hc h1.symm, hBedge c₂ hc₂ c hc h2.symm⟩
  have hcover : S ⊆ I.biUnion P ∪ I.offDiag.biUnion fun p => O p.1 p.2 := by
    intro c hc
    obtain ⟨lam, hlam⟩ := hlincomb c hc
    obtain ⟨u, hu, huc⟩ : ∃ u ∈ I, AF u c ≠ 0 := by
      by_contra hall
      push Not at hall
      exact one_ne_zero ((hdiagA c hc).symm.trans
        ((hlam c).trans (Finset.sum_eq_zero fun u hu => by rw [hall u hu, mul_zero])))
    by_cases huniq : ∀ v ∈ I, v ≠ u → AF v c = 0
    · exact mem_union_left _ (mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hc, huc, huniq⟩⟩)
    · push Not at huniq
      obtain ⟨v, hv, hvu, hvc⟩ := huniq
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨(u, v), mem_offDiag.mpr ⟨hu, hv, hvu.symm⟩, mem_filter.mpr ⟨hc, huc, hvc⟩⟩)
  have hbiU {α : Type} (T : Finset α) (f : α → Finset (Fin N)) (hf : ∀ a ∈ T, #(f a) ≤ d + 2) :
      #(T.biUnion f) ≤ #T * (d + 2) :=
    Finset.card_biUnion_le.trans <|
      (Finset.sum_le_sum hf).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
  have hS_le : #S ≤ (d + 2) * r ^ 2 := by
    have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h2 := hbiU I P hP_card
    have h3 := hbiU I.offDiag (fun p => O p.1 p.2) fun p hp =>
      hO_card p.1 p.2 (mem_offDiag.mp hp).2.2
    have hquad : #I + #I.offDiag ≤ r ^ 2 := by
      have := Finset.offDiag_card (s := I)
      have := Nat.le_mul_self #I
      have : #I * #I ≤ r ^ 2 := sq r ▸ Nat.mul_le_mul hIr hIr
      omega
    have := Nat.mul_le_mul_left (d + 2) hquad
    nlinarith
  omega

private def sympPartner {d : ℕ} (t : Fin (2 * d)) : Fin (2 * d) :=
  if h : t.val % 2 = 0 then ⟨t.val + 1, by omega⟩ else ⟨t.val - 1, by omega⟩

private theorem sympPartner_invol {d : ℕ} (t : Fin (2 * d)) :
    sympPartner (sympPartner t) = t := by
  ext
  by_cases h : t.val % 2 = 0
  · simp only [sympPartner, h, ↓reduceDIte, show ¬ (t.val + 1) % 2 = 0 by omega,
      Nat.add_sub_cancel]
  · simp only [sympPartner, h, ↓reduceDIte, show (t.val - 1) % 2 = 0 by omega,
      Nat.sub_add_cancel (by omega : 1 ≤ t.val)]

private def sympForm {E : Type*} [Field E] {d : ℕ} (x y : Fin (2 * d) → E) : E :=
  ∑ t : Fin (2 * d), x t * y (sympPartner t)

private theorem sympForm_symm {E : Type*} [Field E] {d : ℕ} (x y : Fin (2 * d) → E) :
    sympForm x y = sympForm y x := by
  unfold sympForm
  let e : Fin (2 * d) ≃ Fin (2 * d) :=
    ⟨sympPartner, sympPartner, sympPartner_invol, sympPartner_invol⟩
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun t _ => by
    simp only [e, Equiv.coe_fn_mk, sympPartner_invol, mul_comm]

private theorem sympForm_self_eq_zero {E : Type*} [Field E] [CharP E 2] {d : ℕ}
    (x : Fin (2 * d) → E) : sympForm x x = 0 := by
  rw [sympForm, ← Finset.sum_filter_add_sum_filter_not univ (fun t : Fin (2 * d) => t.val % 2 = 0)]
  have hswap : ∑ t ∈ univ.filter (fun t : Fin (2 * d) => ¬ t.val % 2 = 0),
        x t * x (sympPartner t) =
      ∑ t ∈ univ.filter (fun t : Fin (2 * d) => t.val % 2 = 0), x t * x (sympPartner t) :=
    Finset.sum_bij (fun t _ => sympPartner t)
      (fun t ht => mem_filter.mpr ⟨mem_univ _, by
        have h := (mem_filter.mp ht).2
        simp only [sympPartner, h, ↓reduceDIte]
        omega⟩)
      (fun t₁ _ t₂ _ h => by
        simpa only [sympPartner_invol] using congrArg sympPartner h)
      (fun t ht => ⟨sympPartner t, mem_filter.mpr ⟨mem_univ _, by
        have h := (mem_filter.mp ht).2
        simp only [sympPartner, h, ↓reduceDIte]
        omega⟩, sympPartner_invol t⟩)
      (fun t _ => by rw [sympPartner_invol, mul_comm])
  rw [hswap]
  exact CharTwo.add_self_eq_zero _

private def IsMonicVec {E : Type*} [Field E] {n : ℕ} (v : Fin n → E) : Prop :=
  ∃ i : Fin n, v i = 1 ∧ ∀ j : Fin n, j < i → v j = 0

private theorem isMonicVec_ne_zero {E : Type*} [Field E] {n : ℕ} {v : Fin n → E}
    (hv : IsMonicVec v) : v ≠ 0 :=
  let ⟨_, hi, _⟩ := hv
  fun h0 => zero_ne_one (h0 ▸ hi)

private theorem isMonicVec_smul_eq {E : Type*} [Field E] {n : ℕ} {u v : Fin n → E}
    (hu : IsMonicVec u) (hv : IsMonicVec v) {c : E} (hc : c ≠ 0) (heq : c • u = v) :
    c = 1 ∧ u = v := by
  obtain ⟨i, hi1, hi0⟩ := hu
  obtain ⟨j, hj1, hj0⟩ := hv
  have hij : i = j := by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have h1 := congrFun heq i
      simp only [Pi.smul_apply, smul_eq_mul, hi1, mul_one, hj0 i hlt] at h1
      exact absurd h1 hc
    · rfl
    · have h1 := congrFun heq j
      simp only [Pi.smul_apply, smul_eq_mul, hi0 j hgt, mul_zero, hj1] at h1
      exact absurd h1 zero_ne_one
  subst hij
  have h1 : c = 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, hi1, mul_one, hj1] using congrFun heq i
  exact ⟨h1, by simpa only [h1, one_smul] using heq⟩

private theorem isMonicVec_linear_dep_eq {E : Type*} [Field E] {n : ℕ} {u v : Fin n → E}
    (hu : IsMonicVec u) (hv : IsMonicVec v) {a b : E} (ha : a ≠ 0) (h0 : a • u + b • v = 0) :
    u = v := by
  have hb0 : b ≠ 0 := fun hb =>
    isMonicVec_ne_zero hu
      ((smul_eq_zero.mp (by simpa only [hb, zero_smul, add_zero] using h0)).resolve_left ha)
  have hsmul : (-(b⁻¹ * a)) • u = v := by
    have h2 := congrArg (b⁻¹ • ·) (eq_neg_of_add_eq_zero_right h0)
    simpa only [inv_smul_smul₀ hb0, smul_neg, smul_smul, neg_smul] using h2.symm
  exact (isMonicVec_smul_eq hu hv (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hb0) ha)) hsmul).2

private theorem exists_monic_decomp {E : Type*} [Field E] {n : ℕ} {w : Fin n → E} (hw : w ≠ 0) :
    ∃ c : Eˣ, ∃ v : {v : Fin n → E // IsMonicVec v}, (c : E) • v.val = w := by
  classical
  let supp : Finset (Fin n) := univ.filter fun i => w i ≠ 0
  have hne : supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    exact hw (funext fun i => by_contra fun hwi =>
      Finset.notMem_empty i (hempty ▸ mem_filter.mpr ⟨mem_univ i, hwi⟩))
  let i₀ := supp.min' hne
  have hwi₀ : w i₀ ≠ 0 := (mem_filter.mp (Finset.min'_mem supp hne)).2
  let c : Eˣ := Units.mk0 (w i₀) hwi₀
  refine ⟨c, ⟨(c⁻¹ : Eˣ) • w, i₀, by
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Units.val_inv_eq_inv_val, c,
        Units.val_mk0, inv_mul_cancel₀ hwi₀],
    fun j hj => by
      have hj0 : w j = 0 := by_contra fun hjne =>
        not_le_of_gt hj (Finset.min'_le supp j (mem_filter.mpr ⟨mem_univ j, hjne⟩))
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hj0, mul_zero]⟩, ?_⟩
  simp only [Units.smul_def, smul_smul, Units.val_inv_eq_inv_val, c, Units.val_mk0,
    mul_inv_cancel₀ hwi₀, one_smul]

private theorem card_monic_in_submodule {E : Type*} [Field E] [Fintype E] {n : ℕ}
    [Fintype {v : Fin n → E // IsMonicVec v}]
    (W : Submodule E (Fin n → E)) [DecidablePred fun p : {v : Fin n → E // IsMonicVec v} =>
      p.val ∈ W] :
    #(univ.filter fun p : {v : Fin n → E // IsMonicVec v} => p.val ∈ W) =
      (Fintype.card E ^ Module.finrank E W - 1) / (Fintype.card E - 1) := by
  classical
  let PW := {p : {v : Fin n → E // IsMonicVec v} // p.val ∈ W}
  let fwd : Eˣ × PW → {w : W // w ≠ 0} := fun x =>
    ⟨⟨(x.1 : E) • x.2.val.val, W.smul_mem (x.1 : E) x.2.property⟩,
      fun h0 => smul_ne_zero x.1.ne_zero
        (isMonicVec_ne_zero x.2.val.property) (congrArg Subtype.val h0)⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun x₁ x₂ heq => ?_, fun z => ?_⟩
    · have hval : (x₁.1 : E) • x₁.2.val.val = (x₂.1 : E) • x₂.2.val.val :=
        congrArg (fun z : {w : W // w ≠ 0} => z.val.val) heq
      have hsmul : ((x₂.1 : E)⁻¹ * (x₁.1 : E)) • x₁.2.val.val = x₂.2.val.val := by
        rw [mul_smul, hval, inv_smul_smul₀ x₂.1.ne_zero]
      obtain ⟨hc, hv⟩ := isMonicVec_smul_eq x₁.2.val.property x₂.2.val.property
        (mul_ne_zero (inv_ne_zero x₂.1.ne_zero) x₁.1.ne_zero) hsmul
      refine Prod.ext (Units.ext ?_) (Subtype.ext (Subtype.ext hv))
      simpa only [← mul_assoc, mul_inv_cancel₀ x₂.1.ne_zero, one_mul, mul_one] using
        congrArg ((x₂.1 : E) * ·) hc
    · obtain ⟨c, v, hcv⟩ := exists_monic_decomp (Submodule.coe_eq_zero.not.mpr z.property)
      have hvW : v.val ∈ W := by
        rw [← inv_smul_smul₀ c.ne_zero v.val, hcv]
        exact W.smul_mem _ z.val.property
      exact ⟨(c, ⟨v, hvW⟩), Subtype.ext (Subtype.ext hcv)⟩
  have hcard_eq := Fintype.card_of_bijective hbij
  rw [Fintype.card_prod, Fintype.card_units, Fintype.card_subtype,
    Fintype.card_subtype_compl, Fintype.card_unique (α := {w : W // w = 0}),
    Module.card_eq_pow_finrank (K := E) (V := W)] at hcard_eq
  have hdiv := congrArg (· / (Fintype.card E - 1)) hcard_eq
  rwa [Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt Fintype.one_lt_card)] at hdiv

/-- Symplectic polar-space `W(2d - 1, 2 ^ m)` construction of a symmetric Boolean XOR-splitting
`I_N = A ⊕ B` with zero diagonal in `B`, codegree at most
`(2 ^ ((2 * d - 2) * m) - 1) / (2 ^ m - 1)`, and `ZMod 2`-rank of `A` at most `1 + (2 * d) ^ m`. -/
theorem exists_symplectic_identity_xor_zmodTwo_rank_le (d m : ℕ) (hd : 2 ≤ d) (hm : 1 ≤ m) :
    let N := (2 ^ (2 * d * m) - 1) / (2 ^ m - 1)
    let dco := (2 ^ ((2 * d - 2) * m) - 1) / (2 ^ m - 1)
    ∃ A B : Matrix (Fin N) (Fin N) Bool,
      A.IsSymm ∧ B.IsSymm ∧
      (∀ i j, xor (A i j) (B i j) = decide (i = j)) ∧
      (∀ i, B i i = false) ∧
      (∀ i j, i ≠ j → #(univ.filter fun c : Fin N => B i c = true ∧ B j c = true) ≤ dco) ∧
      (A.map fun b => if b then (1 : ZMod 2) else 0).rank ≤ 1 + (2 * d) ^ m := by
  classical
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := GaloisField 2 m
  have : Fintype E := Fintype.ofFinite E
  have hEcard : Fintype.card E = 2 ^ m :=
    (Nat.card_eq_fintype_card (α := E)).symm.trans (GaloisField.card 2 m (by omega))
  have hqpos : 0 < 2 ^ m - 1 := Nat.sub_pos_of_lt (hEcard ▸ Fintype.one_lt_card (α := E))
  let N := (2 ^ (2 * d * m) - 1) / (2 ^ m - 1)
  let P := {v : Fin (2 * d) → E // IsMonicVec v}
  have hPcard : Fintype.card P = N := by
    simpa only [Submodule.mem_top, Finset.filter_true, Finset.card_univ, hEcard, finrank_top,
      Module.finrank_fin_fun, ← pow_mul, mul_comm m (2 * d)] using
      card_monic_in_submodule (⊤ : Submodule E (Fin (2 * d) → E))
  let eP : Fin N ≃ P := (finCongr hPcard.symm).trans (Fintype.equivFin P).symm
  let v : Fin N → (Fin (2 * d) → E) := fun i => (eP i).val
  let A : Matrix (Fin N) (Fin N) Bool := Matrix.of fun i j => decide (sympForm (v i) (v j) = 0)
  let B : Matrix (Fin N) (Fin N) Bool :=
    Matrix.of fun i j => decide (i ≠ j ∧ sympForm (v i) (v j) = 0)
  refine ⟨A, B,
    Matrix.ext fun i j => by
      simp only [A, Matrix.transpose_apply, Matrix.of_apply, sympForm_symm (v j) (v i)],
    Matrix.ext fun i j => by
      simp only [B, Matrix.transpose_apply, Matrix.of_apply, ne_comm (a := j),
        sympForm_symm (v j) (v i)],
    ?_, fun i => by
      simp only [B, Matrix.of_apply, ne_eq, not_true_eq_false, false_and, decide_false], ?_, ?_⟩
  · intro i j
    simp only [A, B, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij
      simp only [sympForm_self_eq_zero, decide_true, ne_eq, not_true_eq_false, false_and,
        decide_false, Bool.xor_false]
    · simp only [hij, ne_eq, not_false_eq_true, true_and, decide_false, Bool.xor_self]
  · intro i j hij
    let Lmat : Matrix (Fin 2) (Fin (2 * d)) E :=
      Matrix.of fun k t => (if k = 0 then v i else v j) (sympPartner t)
    have hLmul (k : Fin 2) (x : Fin (2 * d) → E) :
        Lmat.mulVecLin x k = sympForm (if k = 0 then v i else v j) x := by
      rw [sympForm_symm]
      simp only [Lmat, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        sympForm, mul_comm]
    have hli : LinearIndependent E Lmat.row := Fintype.linearIndependent_iff.mpr fun c hc k => by
      have h0 : c 0 • v i + c 1 • v j = 0 := funext fun t => by
        simpa only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Lmat,
          Matrix.row_apply, Matrix.of_apply, ↓reduceIte, one_ne_zero, sympPartner_invol,
          Pi.add_apply, Pi.zero_apply] using congrFun hc (sympPartner t)
      by_contra hk
      fin_cases k
      · exact hij (eP.injective (Subtype.ext
          (isMonicVec_linear_dep_eq (eP i).property (eP j).property hk h0)))
      · exact hij (eP.injective (Subtype.ext
          (isMonicVec_linear_dep_eq (eP j).property (eP i).property hk
            (add_comm (c 0 • v i) (c 1 • v j) ▸ h0)).symm))
    let W := LinearMap.ker Lmat.mulVecLin
    have hWdim : Module.finrank E W = 2 * d - 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker Lmat.mulVecLin
      change _ + Module.finrank E W = _ at hrn
      rw [Matrix.finrank_range_mulVecLin, ← Lmat.finrank_span_range_row,
        finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_fin_fun] at hrn
      omega
    have hWfilt := card_monic_in_submodule W
    rw [hEcard, hWdim, ← pow_mul, mul_comm m (2 * d - 2)] at hWfilt
    rw [← hWfilt]
    refine Finset.card_le_card_of_injOn (fun c => eP c) (fun c hc => ?_)
      (fun _ _ _ _ h => eP.injective h)
    have hcf := (mem_filter.mp hc).2
    simp only [B, Matrix.of_apply, decide_eq_true_eq] at hcf
    refine mem_filter.mpr ⟨mem_univ _, funext fun k => ?_⟩
    fin_cases k
    · simpa only [Fin.zero_eta, hLmul, ↓reduceIte, Pi.zero_apply] using hcf.1.2
    · simpa only [Fin.mk_one, hLmul, one_ne_zero, ↓reduceIte, Pi.zero_apply] using hcf.2.2
  · let AZ := A.map fun b => if b then (1 : ZMod 2) else 0
    rw [← Matrix.rank_map_of_field (algebraMap (ZMod 2) E) AZ]
    let J : Matrix (Fin N) (Fin N) E := Matrix.of fun _ _ => (1 : E)
    let Wmat : Matrix (Fin N) (Fin N) E := Matrix.of fun i j => sympForm (v i) (v j)
    have hAE_eq : AZ.map (algebraMap (ZMod 2) E) = J + Wmat.map (fun x => x ^ (2 ^ m - 1)) := by
      ext i j
      simp only [AZ, A, J, Wmat, Matrix.map_apply, Matrix.add_apply, Matrix.of_apply]
      by_cases h0 : sympForm (v i) (v j) = 0
      · simp only [h0, decide_true, ↓reduceIte, map_one, zero_pow hqpos.ne', add_zero]
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, map_zero, ← hEcard,
          FiniteField.pow_card_sub_one_eq_one _ h0, CharTwo.add_self_eq_zero]
    have hWrank : Wmat.rank ≤ 2 * d :=
      (show Wmat = (Matrix.of fun i t => v i t) * Matrix.of fun t j => v j (sympPartner t) from
        Matrix.ext fun _ _ => rfl) ▸
        (Matrix.rank_mul_le_left _ _).trans
          ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin _))
    have hpow_rk := rank_hadamardPow_charP_le_prod_digits (p := 2) (k := 2 ^ m - 1) Wmat
    simp only [digits_pow_sub_one le_rfl m, List.map_replicate, List.prod_replicate,
      show 2 - 1 = 1 from rfl, Nat.add_sub_cancel, Nat.choose_one_right] at hpow_rk
    rw [hAE_eq]
    exact (Cslib.ForMathlib.Matrix.rank_add_le J _).trans
      (Nat.add_le_add (rank_allOnes_le_one E N) (hpow_rk.trans (Nat.pow_le_pow_left hWrank m)))

end Cslib.ForMathlib.Matrix
end
