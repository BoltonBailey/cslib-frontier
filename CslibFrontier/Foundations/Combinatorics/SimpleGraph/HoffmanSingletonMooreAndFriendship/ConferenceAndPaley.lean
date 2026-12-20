/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularKrein
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularRationality
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tier 3 Conference Graph Two-Square Obstruction, Three-Tier Witnesses, and Paley SRGs

Pure-`ℚ`/`ℤ` (`assert_not_exists Real`) proof of the Belevitch (1950) / van Lint–Seidel (1966)
conference graph two-square theorem, concrete nonexistence witnesses across all three strongly
regular graph obstruction tiers, and the finite-field Paley strongly regular graph construction.

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.paleySRGGraph`: quadratic-residue Paley graph on a finite
  field `F` with `Fintype.card F % 4 = 1`.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.IsStronglyRegular.conference_exists_sq_add_sq`: every
  conference graph `SRG(4μ + 1, 2μ, μ - 1, μ)` (`1 ≤ μ`) has order `4μ + 1 = a ^ 2 + b ^ 2`.
* `Cslib.Combinatorics.MooreAndFriendship.not_exists_isStronglyRegular_obstruction_witnesses`:
  concrete nonexistence witnesses `(22, 7, 0, 3)` and `(9, 4, 0, 3)` (Tier 1), `(28, 9, 0, 4)` and
  `(28, 18, 12, 10)` (Tier 2 Krein), and `(21, 10, 4, 5)` and `(33, 16, 7, 8)` (Tier 3 conference).
* `Cslib.Combinatorics.MooreAndFriendship.isStronglyRegular_paleySRGGraph`: every finite field `F`
  with `|F| % 4 = 1` realizes `SRG(q, (q - 1) / 2, (q - 5) / 4, (q - 1) / 4)`.

## Implementation notes

* The conference two-square theorem borders the Seidel matrix `S = J - I - 2 A` to obtain a
  `(4μ + 2) × (4μ + 2)` rational orthogonal matrix with `Mᵀ M = (4μ + 1) I`, reduces dimension `4`
  at a time via Lagrange's four-square matrix `L` and a `16`-sign determinant averaging argument
  (`exists_sign_det_ne_zero`, `bruck_ryser_reduce_four`), and finishes with Aubry's integer descent
  (`aubry_two_squares_of_rat_sq_add_sq`).
* Common neighbor counting in `paleySRGGraph` uses the `4`-to-`1` algebraic bijection
  `(x, y) ↦ x + y` on nonzero solutions of `x² - y² = w - u` (`paley_four_mul_commonNeighborCard`).

## References

* V. Belevitch, *Theorem of 2n-terminal networks with application to conference telephony* (1950).
* J. H. van Lint and J. J. Seidel, *Equilateral point sets in elliptic geometry* (1966).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators Matrix

universe u

/-! ### 1. Bruck–Ryser four-variable reduction and Aubry two-square descent -/

private def signDiag (b : Fin 4 → Bool) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.diagonal fun i => if b i then 1 else -1

private theorem signDiag_mul_self (b : Fin 4 → Bool) : signDiag b * signDiag b = 1 := by
  ext i j
  rw [signDiag, Matrix.diagonal_mul_diagonal]
  by_cases h : i = j
  · subst h
    cases hbi : b i <;> simp [hbi]
  · simp [h]

/-- Given an invertible `4 × 4` rational matrix `L` and any `A`, some diagonal sign matrix `D_ε`
makes `D_ε L - A` invertible, proved by averaging the determinant over all `16` sign choices. -/
private theorem exists_sign_det_ne_zero (L A : Matrix (Fin 4) (Fin 4) ℚ) (hL : L.det ≠ 0) :
    ∃ b : Fin 4 → Bool, (signDiag b * L - A).det ≠ 0 := by
  let sgn : Bool → ℚ := fun c => if c then 1 else -1
  let M : Finset (Fin 4) → (Fin 4 → Bool) → Matrix (Fin 4) (Fin 4) ℚ := fun s b i =>
    if i ∈ s then L i - sgn (b i) • A i else L i
  -- Flipping row `i₀`'s sign pairs matrices whose determinants average to fixing row `i₀` at `L`.
  have hsum : ∀ s : Finset (Fin 4), ∑ b : Fin 4 → Bool, (M s b).det = 16 * L.det := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [M, Finset.notMem_empty, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    | @insert i₀ s hi₀ ih =>
      let flip : Equiv.Perm (Fin 4 → Bool) :=
        Function.Involutive.toPerm (fun b => Function.update b i₀ (!b i₀)) fun b => by
          ext i
          by_cases h : i = i₀ <;> simp [h]
      have hflip : ∀ b, flip b = Function.update b i₀ (!b i₀) := fun _ => rfl
      have hpair : ∀ b,
          (M (insert i₀ s) b).det + (M (insert i₀ s) (flip b)).det = 2 * (M s b).det := fun b => by
        have h1 : M (insert i₀ s) b = (M s b).updateRow i₀ (L i₀ - sgn (b i₀) • A i₀) := by
          ext i j
          rw [Matrix.updateRow_apply]
          by_cases h : i = i₀ <;> simp [M, h]
        have h2 : M (insert i₀ s) (flip b) = (M s b).updateRow i₀ (L i₀ + sgn (b i₀) • A i₀) := by
          ext i j
          rw [Matrix.updateRow_apply, hflip]
          by_cases h : i = i₀
          · subst h
            cases b i <;> simp [M, sgn, sub_eq_add_neg]
          · simp [M, h]
        have h0 : (M s b).updateRow i₀ (L i₀) = M s b := by
          ext i j
          rw [Matrix.updateRow_apply]
          by_cases h : i = i₀ <;> simp [M, h, hi₀]
        have hadd : (L i₀ - sgn (b i₀) • A i₀) + (L i₀ + sgn (b i₀) • A i₀) = (2 : ℚ) • L i₀ := by
          rw [sub_add_add_cancel, ← two_smul ℚ]
        rw [h1, h2, ← Matrix.det_updateRow_add, hadd, Matrix.det_updateRow_smul, h0]
      have hdouble : 2 * ∑ b, (M (insert i₀ s) b).det = 2 * ∑ b, (M s b).det := by
        calc 2 * ∑ b, (M (insert i₀ s) b).det
            = ∑ b, (M (insert i₀ s) b).det + ∑ b, (M (insert i₀ s) (flip b)).det := by
              rw [Equiv.sum_comp flip (fun b => (M (insert i₀ s) b).det), two_mul]
          _ = 2 * ∑ b, (M s b).det := by
              rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun b _ => hpair b,
                ← Finset.mul_sum]
      linarith
  -- Since `16 * L.det ≠ 0`, at least one summand `D * (D * L - A)` has nonzero determinant.
  by_contra hall
  push Not at hall
  refine mul_ne_zero (by norm_num : (16 : ℚ) ≠ 0) hL
    ((hsum Finset.univ).symm.trans (Finset.sum_eq_zero fun b _ => ?_))
  have hprod : signDiag b * (signDiag b * L - A) = M Finset.univ b := by
    rw [mul_sub, ← mul_assoc, signDiag_mul_self, one_mul]
    ext i j
    cases hbi : b i <;> simp [M, signDiag, sgn, hbi]
  rw [← hprod, Matrix.det_mul]
  exact mul_eq_zero_of_right _ (hall b)

private theorem reindex_orth {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) {q : ℚ} {M : Matrix I I ℚ} (hM : Mᵀ * M = q • 1) :
    (Matrix.reindex e e M)ᵀ * Matrix.reindex e e M = q • 1 := by
  ext i j
  have hmul : ((Matrix.reindex e e M)ᵀ * Matrix.reindex e e M) i j =
      (Mᵀ * M) (e.symm i) (e.symm j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun k => M k (e.symm i) * M k (e.symm j))
  rw [hmul, hM]
  simp only [Matrix.smul_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]

private theorem bruck_ryser_reduce_four {m : ℕ} {q : ℚ}
    (L : Matrix (Fin 4) (Fin 4) ℚ) (hL_orth : Lᵀ * L = q • 1) (hL_det : L.det ≠ 0)
    (M : Matrix (Fin (4 + m)) (Fin (4 + m)) ℚ) (hM : Mᵀ * M = q • 1) :
    ∃ M' : Matrix (Fin m) (Fin m) ℚ, M'ᵀ * M' = q • 1 := by
  let M_sum : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℚ :=
    Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M
  have hMs : M_sumᵀ * M_sum = q • 1 := reindex_orth finSumFinEquiv.symm hM
  obtain ⟨b, hdet⟩ := exists_sign_det_ne_zero L M_sum.toBlocks₁₁ hL_det
  let P : Matrix (Fin 4) (Fin 4) ℚ := signDiag b * L - M_sum.toBlocks₁₁
  let K : Matrix (Fin 4) (Fin m) ℚ := P⁻¹ * M_sum.toBlocks₁₂
  have hAK : M_sum.toBlocks₁₁ * K + M_sum.toBlocks₁₂ = signDiag b * L * K :=
    (sub_eq_iff_eq_add'.mp (by
      rw [← Matrix.sub_mul, Matrix.mul_nonsing_inv_cancel_left P _ (Ne.isUnit hdet)])).symm
  -- Eliminate the first four variables by restricting `M_sum` to the column block `W = [0 K; 0 I]`.
  let M' : Matrix (Fin m) (Fin m) ℚ := M_sum.toBlocks₂₁ * K + M_sum.toBlocks₂₂
  refine ⟨M', ?_⟩
  let W : Matrix (Fin 4 ⊕ Fin m) (Fin 4 ⊕ Fin m) ℚ := Matrix.fromBlocks 0 K 0 1
  have hMW : M_sum * W = Matrix.fromBlocks 0 (signDiag b * L * K) 0 M' := by
    rw [← Matrix.fromBlocks_toBlocks M_sum]
    simp only [W, Matrix.fromBlocks_multiply, Matrix.mul_zero, add_zero, Matrix.mul_one, hAK, M']
  have hW_eq : (M_sum * W)ᵀ * (M_sum * W) = q • (Wᵀ * W) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc M_sumᵀ, hMs,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have hDK : (signDiag b * L * K)ᵀ * (signDiag b * L * K) = q • (Kᵀ * K) := by
    calc (signDiag b * L * K)ᵀ * (signDiag b * L * K)
        = Kᵀ * (Lᵀ * (((signDiag b)ᵀ * signDiag b) * (L * K))) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = q • (Kᵀ * K) := by
          rw [show (signDiag b)ᵀ * signDiag b = 1 by
              rw [signDiag, Matrix.diagonal_transpose]
              exact signDiag_mul_self b,
            Matrix.one_mul, ← Matrix.mul_assoc Lᵀ, hL_orth,
            Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  have h22 := congrArg Matrix.toBlocks₂₂ hW_eq
  simp only [hMW, W, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_smul, Matrix.toBlocks_fromBlocks₂₂, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.mul_one, hDK, smul_add] at h22
  exact add_left_cancel h22

/-- Aubry's circle-reflection descent: any natural number representable as a sum of two rational
squares is a sum of two natural squares. -/
private theorem aubry_two_squares_of_rat_sq_add_sq {n : ℕ}
    {r₀ r₁ : ℚ} (hr : r₀ ^ 2 + r₁ ^ 2 = (n : ℚ)) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = n := by
  suffices ∀ z : ℕ, 1 ≤ z → ∀ x y : ℤ, x ^ 2 + y ^ 2 = (n : ℤ) * (z : ℤ) ^ 2 →
      ∃ a b : ℕ, a ^ 2 + b ^ 2 = n by
    let z : ℕ := r₀.den * r₁.den
    let x : ℤ := r₀.num * (r₁.den : ℤ)
    let y : ℤ := r₁.num * (r₀.den : ℤ)
    have hxy_rat : ((x ^ 2 + y ^ 2 : ℤ) : ℚ) = (((n : ℤ) * (z : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast [x, y, z]
      rw [← r₀.mul_den_eq_num, ← r₁.mul_den_eq_num]
      linear_combination (r₀.den * r₁.den : ℚ) ^ 2 * hr
    exact this z (Nat.mul_pos r₀.pos r₁.pos) x y (Int.cast_injective hxy_rat)
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro hz1 x y hxy
    let zℤ : ℤ := (z : ℤ)
    let m : ℤ := (2 * x + zℤ) / (2 * zℤ)
    let q : ℤ := (2 * y + zℤ) / (2 * zℤ)
    let r : ℤ := x - m * zℤ
    let s : ℤ := y - q * zℤ
    have hrem_bd : ∀ a : ℤ, 4 * (a - ((2 * a + zℤ) / (2 * zℤ)) * zℤ) ^ 2 ≤ zℤ ^ 2 := fun a => by
      have h1 := Int.emod_add_mul_ediv (2 * a + zℤ) (2 * zℤ)
      have h2 := Int.emod_nonneg (2 * a + zℤ) (by omega : 2 * zℤ ≠ 0)
      have h3 := Int.emod_lt_of_pos (2 * a + zℤ) (by omega : 0 < 2 * zℤ)
      have h4 : -zℤ ≤ 2 * (a - ((2 * a + zℤ) / (2 * zℤ)) * zℤ) ∧
          2 * (a - ((2 * a + zℤ) / (2 * zℤ)) * zℤ) < zℤ := ⟨by linarith, by linarith⟩
      nlinarith
    let t : ℤ := ((n : ℤ) + m ^ 2 + q ^ 2) * zℤ - 2 * (m * x + q * y)
    have hzt : zℤ * t = r ^ 2 + s ^ 2 := by
      dsimp only [t, r, s]
      linear_combination -hxy
    have ht_nn : 0 ≤ t := by nlinarith
    have ht_lt : t < zℤ := by nlinarith [hrem_bd x, hrem_bd y]
    by_cases ht0 : t = 0
    · rw [ht0, mul_zero] at hzt
      have hmq : m ^ 2 + q ^ 2 = (n : ℤ) := by
        have hr0 : r = 0 := by nlinarith
        have hs0 : s = 0 := by nlinarith
        have hmul : (m ^ 2 + q ^ 2 - (n : ℤ)) * zℤ ^ 2 = 0 := by
          dsimp only [r, s] at hr0 hs0
          linear_combination hxy - (x + m * zℤ) * hr0 - (y + q * zℤ) * hs0
        nlinarith [show (1 : ℤ) ≤ zℤ by omega]
      refine ⟨m.natAbs, q.natAbs, ?_⟩
      zify
      simpa only [sq_abs] using hmq
    · let c : ℤ := m ^ 2 + q ^ 2 - (n : ℤ)
      have hxy' : (m * t + c * r) ^ 2 + (q * t + c * s) ^ 2 = (n : ℤ) * (t.toNat : ℤ) ^ 2 := by
        rw [Int.toNat_of_nonneg ht_nn]
        have ht2 : 2 * (m * r + q * s) = -c * zℤ - t := by
          dsimp only [c, r, s, t]
          ring
        linear_combination t * c * ht2 - c ^ 2 * hzt
      exact ih t.toNat (by omega) (by omega) _ _ hxy'

/-- Lagrange's four-square theorem packaged as a `4 × 4` rational matrix `L` satisfying
`Lᵀ * L = n • 1` and `L.det ≠ 0` whenever `1 ≤ n`. -/
private theorem sum_four_squares_orth_matrix {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : Matrix (Fin 4) (Fin 4) ℚ, Lᵀ * L = (n : ℚ) • 1 ∧ L.det ≠ 0 := by
  obtain ⟨a₄, b₄, c₄, d₄, habcd⟩ := Nat.sum_four_squares n
  let L : Matrix (Fin 4) (Fin 4) ℚ := fun i j =>
    match i, j with
    | 0, 0 => (a₄ : ℚ) | 0, 1 => -(b₄ : ℚ) | 0, 2 => -(c₄ : ℚ) | 0, 3 => -(d₄ : ℚ)
    | 1, 0 => (b₄ : ℚ) | 1, 1 =>  (a₄ : ℚ) | 1, 2 => -(d₄ : ℚ) | 1, 3 =>  (c₄ : ℚ)
    | 2, 0 => (c₄ : ℚ) | 2, 1 =>  (d₄ : ℚ) | 2, 2 =>  (a₄ : ℚ) | 2, 3 => -(b₄ : ℚ)
    | 3, 0 => (d₄ : ℚ) | 3, 1 => -(c₄ : ℚ) | 3, 2 =>  (b₄ : ℚ) | 3, 3 =>  (a₄ : ℚ)
  have hnq : (a₄ : ℚ) ^ 2 + (b₄ : ℚ) ^ 2 + (c₄ : ℚ) ^ 2 + (d₄ : ℚ) ^ 2 = (n : ℚ) := by
    exact_mod_cast habcd
  have hL_orth : Lᵀ * L = (n : ℚ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_four]
    simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp [L] <;> grind
  have hL_det : L.det ≠ 0 := by
    have hdet := congrArg Matrix.det hL_orth
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin,
      Matrix.det_one, mul_one] at hdet
    intro h0
    rw [h0, zero_mul] at hdet
    exact pow_ne_zero 4 (Nat.cast_ne_zero.mpr (by omega) : (n : ℚ) ≠ 0) hdet.symm
  exact ⟨L, hL_orth, hL_det⟩

/-! ### 2. Tier 3 conference two-square theorem and concrete obstruction witnesses -/

/-- For a conference graph `SRG(4μ + 1, 2μ, μ - 1, μ)`, its Seidel matrix `S = J - I - 2 A`
satisfies `S² = (4μ + 1) I - J` and has zero row sums. -/
private theorem conference_seidel_sq_and_row_sum {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {mu : ℕ}
    (hmu : 1 ≤ mu) (hG : IsStronglyRegular G (4 * mu + 1) (2 * mu) (mu - 1) mu) :
    ((Matrix.of fun _ _ : V => (1 : ℚ)) - 1 - (2 : ℚ) • G.adjMatrix ℚ) *
        ((Matrix.of fun _ _ : V => (1 : ℚ)) - 1 - (2 : ℚ) • G.adjMatrix ℚ) =
      ((4 * mu + 1 : ℕ) : ℚ) • 1 - (Matrix.of fun _ _ : V => (1 : ℚ)) ∧
    ∀ u : V, ∑ w : V,
      ((Matrix.of fun _ _ : V => (1 : ℚ)) - 1 - (2 : ℚ) • G.adjMatrix ℚ) u w = 0 := by
  let J : Matrix V V ℚ := Matrix.of fun _ _ : V => (1 : ℚ)
  let A : Matrix V V ℚ := G.adjMatrix ℚ
  let S : Matrix V V ℚ := J - 1 - (2 : ℚ) • A
  change S * S = ((4 * mu + 1 : ℕ) : ℚ) • 1 - J ∧ ∀ u : V, ∑ w : V, S u w = 0
  have hAJ : A * J = (2 * (mu : ℚ)) • J := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using MooreAndFriendship.adjMatrix_mul_ones hG.regular
  have hJA : J * A = (2 * (mu : ℚ)) • J := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using MooreAndFriendship.ones_mul_adjMatrix hG.regular
  have hJJ : J * J = ((4 * mu + 1 : ℕ) : ℚ) • J := MooreAndFriendship.ones_mul_ones hG.card_eq
  refine ⟨?_, fun u => ?_⟩
  · have hAsq : A * A = ((2 * mu : ℕ) - (mu : ℚ)) • 1 + (((mu - 1 : ℕ) : ℚ) - (mu : ℚ)) • A +
        (mu : ℚ) • J := hG.adjMatrix_sq_eq ℚ
    simp only [S, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hJJ, hAJ, hJA,
      hAsq]
    ext u w
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_sub hmu]
    push_cast
    ring
  · have hArow : ∑ w : V, A u w = 2 * (mu : ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        MooreAndFriendship.adjMatrix_row_sum hG.regular u
    simp only [S, J, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hG.card_eq,
      nsmul_eq_mul, mul_one, hArow, Matrix.one_apply, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    push_cast
    ring

/-- **Tier 3 — Belevitch (1950) / van Lint–Seidel (1966) conference two-square theorem:** every
conference graph `SRG(4 * mu + 1, 2 * mu, mu - 1, mu)` (`1 ≤ mu`) has order `v = a ^ 2 + b ^ 2`. -/
theorem IsStronglyRegular.conference_exists_sq_add_sq {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {mu : ℕ}
    (hmu : 1 ≤ mu) (hG : IsStronglyRegular G (4 * mu + 1) (2 * mu) (mu - 1) mu) :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = 4 * mu + 1 := by
  classical
  let n : ℕ := 4 * mu + 1
  let J : Matrix V V ℚ := Matrix.of fun _ _ : V => (1 : ℚ)
  let S : Matrix V V ℚ := J - 1 - (2 : ℚ) • G.adjMatrix ℚ
  obtain ⟨hSS, hSrow⟩ : S * S = (n : ℚ) • 1 - J ∧ ∀ u : V, ∑ w : V, S u w = 0 :=
    conference_seidel_sq_and_row_sum hmu hG
  have hSSymm : Sᵀ = S := by
    simp only [S, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
      SimpleGraph.transpose_adjMatrix]
    rfl
  -- Border `S` to build a `(4μ + 2) × (4μ + 2)` matrix with `M_bᵀ * M_b = n I`.
  let u₁ : Matrix Unit V ℚ := Matrix.of fun _ _ => 1
  let M_b : Matrix (Unit ⊕ V) (Unit ⊕ V) ℚ := Matrix.fromBlocks 0 u₁ u₁ᵀ S
  have huuT : u₁ * u₁ᵀ = (n : ℚ) • 1 := by
    ext
    simp [u₁, Matrix.mul_apply, hG.card_eq, n]
  have huTu : u₁ᵀ * u₁ = J := by
    ext
    simp [u₁, J, Matrix.mul_apply]
  have hSu : S * u₁ᵀ = 0 := by
    ext u _
    simp [u₁, Matrix.mul_apply, hSrow u]
  have huS : u₁ * S = 0 := by
    rw [← Matrix.transpose_transpose (u₁ * S), Matrix.transpose_mul, hSSymm, hSu,
      Matrix.transpose_zero]
  have hMb_orth : M_bᵀ * M_b = (n : ℚ) • 1 := by
    simp only [M_b, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero,
      Matrix.transpose_transpose, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero, hSSymm,
      huuT, huTu, hSu, huS, hSS, add_sub_cancel]
    rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
  -- Descend by `4` dimensions `mu` times using Lagrange's four-square matrix, then apply Aubry.
  obtain ⟨L, hL_orth, hL_det⟩ := sum_four_squares_orth_matrix (n := n) (by omega)
  have hcard_b : Fintype.card (Unit ⊕ V) = 2 + 4 * mu := by
    rw [Fintype.card_sum, Fintype.card_unit, hG.card_eq]
    omega
  let eOpt : Unit ⊕ V ≃ Fin (2 + 4 * mu) := Fintype.equivFinOfCardEq hcard_b
  have hdesc :
      ∀ t : ℕ, (∃ M : Matrix (Fin (2 + 4 * t)) (Fin (2 + 4 * t)) ℚ, Mᵀ * M = (n : ℚ) • 1) →
        ∃ M₂ : Matrix (Fin 2) (Fin 2) ℚ, M₂ᵀ * M₂ = (n : ℚ) • 1 := by
    intro t
    induction t with
    | zero => exact id
    | succ t iht =>
      rintro ⟨Mt, hMt⟩
      let eRe : Fin (2 + 4 * (t + 1)) ≃ Fin (4 + (2 + 4 * t)) := finCongr (by omega)
      exact iht (bruck_ryser_reduce_four L hL_orth hL_det
        (Matrix.reindex eRe eRe Mt) (reindex_orth eRe hMt))
  obtain ⟨M₂, hM₂⟩ := hdesc mu ⟨Matrix.reindex eOpt eOpt M_b, reindex_orth eOpt hMb_orth⟩
  have h00 := congrFun (congrFun hM₂ 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h00
  simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, ← sq] at h00
  exact aubry_two_squares_of_rat_sq_add_sq h00

/-- Concrete nonexistence witnesses across all three tiers: `(22, 7, 0, 3)` and `(9, 4, 0, 3)`
(Tier 1), `(28, 9, 0, 4)` and `(28, 18, 12, 10)` (Tier 2 Krein), and `(21, 10, 4, 5)` and
`(33, 16, 7, 8)` (Tier 3 conference two-square). -/
theorem not_exists_isStronglyRegular_obstruction_witnesses :
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ¬ IsStronglyRegular G 22 7 0 3 ∧
      ¬ IsStronglyRegular G 9 4 0 3 ∧
      ¬ IsStronglyRegular G 28 9 0 4 ∧
      ¬ IsStronglyRegular G 28 18 12 10 ∧
      ¬ IsStronglyRegular G 21 10 4 5 ∧
      ¬ IsStronglyRegular G 33 16 7 8 := by
  intro V _ G _
  have h28_9 : ∀ (W : Type u) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      ¬ IsStronglyRegular H 28 9 0 4 := fun W _ H _ hH => by
    have hk := hH.scott_krein_bounds (by decide) (by decide) (by decide) (d := 6) (by decide)
    norm_num at hk
  have hno_sq : ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ 21 ∧ a ^ 2 + b ^ 2 ≠ 33 := fun a b => by
    by_cases h : a < 6 ∧ b < 6
    · exact (by decide : ∀ x y : Fin 6, x.val ^ 2 + y.val ^ 2 ≠ 21 ∧ x.val ^ 2 + y.val ^ 2 ≠ 33)
        ⟨a, h.1⟩ ⟨b, h.2⟩
    · rcases not_and_or.mp h with _ | _ <;> constructor <;> nlinarith
  refine ⟨?_, ?_, h28_9 V G, ?_, ?_, ?_⟩
  · intro hG
    obtain ⟨_, ⟨_, _, hv, _⟩ | ⟨d, mp, mm, _, _, _, hdsq, _, htr⟩⟩ :=
      hG.rationality_and_multiplicity_integrality (by decide) (by decide) (by decide)
    · omega
    · norm_num [srgDiscriminant] at hdsq
      obtain rfl : d = 5 := by nlinarith
      norm_num [srgTraceOrth] at htr
      omega
  · intro hG
    obtain ⟨_, ⟨_, htr0, _⟩ | ⟨d, _, _, _, _, _, hdsq, _⟩⟩ :=
      hG.rationality_and_multiplicity_integrality (by decide) (by decide) (by decide)
    · norm_num [srgTraceOrth] at htr0
    · norm_num [srgDiscriminant] at hdsq
      have hd4 : d ≤ 4 := by nlinarith
      interval_cases d <;> omega
  · intro hG
    classical
    exact h28_9 V Gᶜ (hG.degree_mul_eq_and_compl (by decide) (by decide)).2.2.2.2
  · intro hG
    obtain ⟨a, b, hab⟩ := hG.conference_exists_sq_add_sq (mu := 5) (by decide)
    exact (hno_sq a b).1 hab
  · intro hG
    obtain ⟨a, b, hab⟩ := hG.conference_exists_sq_add_sq (mu := 8) (by decide)
    exact (hno_sq a b).2 hab

/-! ### 3. Finite-field Paley strongly regular graphs -/

/-- Quadratic-residue Paley graph on a finite field `F` with `Fintype.card F % 4 = 1`. -/
@[expose] def paleySRGGraph (F : Type u) [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) : SimpleGraph F where
  Adj u w := u ≠ w ∧ ∃ r : F, r ≠ 0 ∧ r ^ 2 = w - u
  symm := ⟨fun u w h => by
    obtain ⟨hne, r, hr0, hr⟩ := h
    obtain ⟨ι, hι⟩ := FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card F % 4 ≠ 3)
    have hι2 : ι ^ 2 = -1 := by rw [sq, ← hι]
    have hι0 : ι ≠ 0 := left_ne_zero_of_mul (hι ▸ neg_ne_zero.mpr one_ne_zero)
    refine ⟨hne.symm, ι * r, mul_ne_zero hι0 hr0, ?_⟩
    rw [mul_pow, hι2, hr, neg_one_mul, neg_sub]⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidable adjacency for `paleySRGGraph`. -/
instance instDecidableRelPaleySRGGraphAdj (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) : DecidableRel (paleySRGGraph F hq).Adj :=
  fun u w => inferInstanceAs (Decidable (u ≠ w ∧ ∃ r : F, r ≠ 0 ∧ r ^ 2 = w - u))

private theorem paley_two_ne_zero (F : Type u) [Field F] [Fintype F]
    (hq : Fintype.card F % 4 = 1) : (2 : F) ≠ 0 := fun h20 => by
  have hdvd : ringChar F ∣ 2 :=
    (CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by simpa only [Nat.cast_ofNat] using h20)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact (CharP.char_is_prime F (ringChar F)).ne_one h1
  · have := FiniteField.even_card_of_char_two h2
    omega

private theorem paley_sq_fiber_eq_pair (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (h2ne0 : (2 : F) ≠ 0) {r : F} (hr0 : r ≠ 0) :
    ((Finset.univ.erase (0 : F)).filter fun x => x ^ 2 = r ^ 2).card = 2 ∧
      ({r, -r} : Finset F).card = 2 := by
  have hpair : ({r, -r} : Finset F).card = 2 :=
    Finset.card_pair fun h => mul_ne_zero h2ne0 hr0 (by linear_combination h)
  refine ⟨(congrArg Finset.card (Finset.ext fun x => ?_)).trans hpair, hpair⟩
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
    sq_eq_sq_iff_eq_or_eq_neg, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨And.right, fun h => ⟨h.elim (· ▸ hr0) (· ▸ neg_ne_zero.mpr hr0), h⟩⟩

/-- Exact `4`-to-`1` count of common neighbors in `paleySRGGraph` via the bijection
`(x, y) ↦ x + y` from nonzero solutions of `x² - y² = w - u` to `{a ≠ 0 | a² ≠ ±(w - u)}`. -/
private theorem paley_four_mul_commonNeighborCard (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] (hq : Fintype.card F % 4 = 1) {u w : F} (hne : u ≠ w) :
    4 * commonNeighborCard (paleySRGGraph F hq) u w =
      ((Finset.univ.erase (0 : F)).filter fun a => a ^ 2 ≠ w - u ∧ a ^ 2 ≠ -(w - u)).card := by
  have h2ne0 : (2 : F) ≠ 0 := paley_two_ne_zero F hq
  let nz : Finset F := Finset.univ.erase 0
  let d : F := w - u
  have hd0 : d ≠ 0 := sub_ne_zero.mpr hne.symm
  let P : Finset (F × F) := (nz ×ˢ nz).filter fun p => p.1 ^ 2 - p.2 ^ 2 = d
  let CN : Finset F := Finset.univ.filter fun z =>
    (paleySRGGraph F hq).Adj u z ∧ (paleySRGGraph F hq).Adj w z
  let Aset : Finset F := nz.filter fun a => a ^ 2 ≠ d ∧ a ^ 2 ≠ -d
  have hP (x y : F) : (x, y) ∈ P ↔ x ≠ 0 ∧ y ≠ 0 ∧ x ^ 2 - y ^ 2 = d := by
    simp [P, nz, and_assoc]
  have hA (a : F) : a ∈ Aset ↔ a ≠ 0 ∧ a ^ 2 ≠ d ∧ a ^ 2 ≠ -d := by
    simp [Aset, nz]
  have hsum_ne {x y : F} (hxy : x ^ 2 - y ^ 2 = d) : x + y ≠ 0 :=
    left_ne_zero_of_mul ((show (x + y) * (x - y) = d by linear_combination hxy).symm ▸ hd0)
  -- Each common neighbor `z` lifts to `4` sign choices `(±x₀, ±y₀)` in `P`.
  have h4CN : 4 * CN.card = P.card := by
    have hfib : P.card = ∑ z ∈ CN, (P.filter fun p => u + p.1 ^ 2 = z).card :=
      Finset.card_eq_sum_card_fiberwise fun ⟨x, y⟩ hp => by
        obtain ⟨hx0, hy0, hxy⟩ := (hP x y).mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨fun h => pow_ne_zero 2 hx0 (by linear_combination -h), x, hx0, by ring⟩,
          ⟨fun h => pow_ne_zero 2 hy0 (by linear_combination -hxy - h), y, hy0,
            by linear_combination -hxy⟩⟩
    rw [hfib, Finset.sum_congr rfl (g := fun _ => 4) fun z hz => by
        obtain ⟨_, ⟨huz, x₀, hx₀, hx₀_sq⟩, ⟨hwz, y₀, hy₀, hy₀_sq⟩⟩ := Finset.mem_filter.mp hz
        have hset : (P.filter fun p => u + p.1 ^ 2 = z) =
            ({x₀, -x₀} : Finset F) ×ˢ ({y₀, -y₀} : Finset F) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, hP, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, ← sq_eq_sq_iff_eq_or_eq_neg, hx₀_sq, hy₀_sq, d]
          refine ⟨fun ⟨⟨_, _, hdiff⟩, hux⟩ =>
              ⟨by linear_combination hux, by linear_combination hux - hdiff⟩,
            fun ⟨hx, hy⟩ => ⟨⟨fun h => huz (by linear_combination hx - x * h),
              fun h => hwz (by linear_combination hy - y * h),
              by linear_combination hx - hy⟩, by linear_combination hx⟩⟩
        rw [hset, Finset.card_product, (paley_sq_fiber_eq_pair F h2ne0 hx₀).2,
          (paley_sq_fiber_eq_pair F h2ne0 hy₀).2],
      Finset.sum_const, smul_eq_mul, mul_comm]
  -- Biject `P` onto `Aset = {a ≠ 0 | a² ≠ ±d}` via `(x, y) ↦ x + y`.
  refine h4CN.trans (Finset.card_bij' (fun p _ => p.1 + p.2)
    (fun a _ => ((a ^ 2 + d) / (2 * a), (a ^ 2 - d) / (2 * a))) ?_ ?_ ?_ ?_)
  · intro ⟨x, y⟩ hp
    obtain ⟨hx0, hy0, hxy⟩ := (hP x y).mp hp
    have ha0 := hsum_ne hxy
    rw [hA]
    exact ⟨ha0,
      fun had => mul_ne_zero (mul_ne_zero h2ne0 hy0) ha0 (by linear_combination had - hxy),
      fun hand => mul_ne_zero (mul_ne_zero h2ne0 hx0) ha0 (by linear_combination hand + hxy)⟩
  · intro a ha
    obtain ⟨ha0, had, hand⟩ := (hA a).mp ha
    rw [hP]
    refine ⟨div_ne_zero (fun h => hand (eq_neg_of_add_eq_zero_left h)) (mul_ne_zero h2ne0 ha0),
      div_ne_zero (sub_ne_zero.mpr had) (mul_ne_zero h2ne0 ha0), ?_⟩
    field_simp [h2ne0, ha0]
    ring
  · intro ⟨x, y⟩ hp
    obtain ⟨_, _, hxy⟩ := (hP x y).mp hp
    refine Prod.ext ?_ ?_ <;> rw [div_eq_iff (mul_ne_zero h2ne0 (hsum_ne hxy))]
    · linear_combination -hxy
    · linear_combination hxy
  · intro a ha
    have ha0 := ((hA a).mp ha).1
    field_simp [h2ne0, ha0]
    ring

/-- Every Paley graph on a finite field `F` with `|F| % 4 = 1` (automatically `|F| ≥ 5`) is
strongly regular with conference parameters `(q, (q - 1) / 2, (q - 5) / 4, (q - 1) / 4)`. -/
theorem isStronglyRegular_paleySRGGraph (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) :
    IsStronglyRegular (paleySRGGraph F hq) (Fintype.card F)
      ((Fintype.card F - 1) / 2) ((Fintype.card F - 5) / 4) ((Fintype.card F - 1) / 4) := by
  have h1lt : 1 < Fintype.card F := Fintype.one_lt_card
  have h2ne0 : (2 : F) ≠ 0 := paley_two_ne_zero F hq
  let SqSet : Finset F := Finset.univ.filter fun a : F => ∃ r : F, r ≠ 0 ∧ r ^ 2 = a
  let nz : Finset F := Finset.univ.erase 0
  have hnz_card : nz.card = Fintype.card F - 1 :=
    (Finset.card_erase_of_mem (Finset.mem_univ (0 : F))).trans (by rw [Finset.card_univ])
  have hSq_card : 2 * SqSet.card = Fintype.card F - 1 := by
    have hfib : nz.card = ∑ a ∈ SqSet, (nz.filter fun x => x ^ 2 = a).card :=
      Finset.card_eq_sum_card_fiberwise fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, (Finset.mem_erase.mp hx).1, rfl⟩
    rw [Finset.sum_congr rfl (g := fun _ => 2) fun a ha => by
        obtain ⟨_, r, hr0, rfl⟩ := Finset.mem_filter.mp ha
        exact (paley_sq_fiber_eq_pair F h2ne0 hr0).1,
      Finset.sum_const, smul_eq_mul, hnz_card] at hfib
    omega
  obtain ⟨ι, hι⟩ := FiniteField.isSquare_neg_one_iff.mpr (by omega : Fintype.card F % 4 ≠ 3)
  have hι2 : ι ^ 2 = -1 := by rw [sq, ← hι]
  have hι0 : ι ≠ 0 := left_ne_zero_of_mul (hι ▸ neg_ne_zero.mpr one_ne_zero)
  refine ⟨rfl, ?_, ?_, ?_⟩
  · -- Degree regularity: `N(u) = u + SqSet`.
    intro u
    have hnb : (paleySRGGraph F hq).neighborFinset u =
        SqSet.map ⟨(u + ·), add_right_injective u⟩ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      dsimp only [SqSet]
      simp only [paleySRGGraph, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, r, hr0, hr⟩ => ⟨w - u, ⟨r, hr0, hr⟩, add_sub_cancel u w⟩,
        fun ⟨_, ⟨r, hr0, rfl⟩, h⟩ =>
          ⟨fun he => pow_ne_zero 2 hr0 (by grind), r, hr0, by grind⟩⟩
    rw [← (paleySRGGraph F hq).card_neighborFinset_eq_degree, hnb, Finset.card_map]
    omega
  · -- Adjacent vertices: exactly four roots `{±r₀, ±ι r₀}` satisfy `a² = ±(w - u)`.
    intro u w ⟨hne, r₀, hr₀, hr₀_sq⟩
    have h4 := paley_four_mul_commonNeighborCard F hq hne
    have hneg_sq : -(w - u) = (ι * r₀) ^ 2 := by rw [mul_pow, hι2, hr₀_sq, neg_one_mul]
    let S₁ := nz.filter fun a => a ^ 2 = r₀ ^ 2
    let S₂ := nz.filter fun a => a ^ 2 = (ι * r₀) ^ 2
    have hA_eq : (nz.filter fun a => a ^ 2 ≠ w - u ∧ a ^ 2 ≠ -(w - u)) = nz \ (S₁ ∪ S₂) := by
      ext a
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union, hr₀_sq, ← hneg_sq]
      tauto
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_filter.mpr fun a _ h1 h2 => by
      rw [mul_pow, hι2, neg_one_mul] at h2
      exact mul_ne_zero h2ne0 (pow_ne_zero 2 hr₀) (by linear_combination -h1 + h2)
    have hsd := Finset.card_sdiff_add_card_eq_card
      (show S₁ ∪ S₂ ⊆ nz from Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))
    rw [Finset.card_union_of_disjoint hdisj, (paley_sq_fiber_eq_pair F h2ne0 hr₀).1,
      (paley_sq_fiber_eq_pair F h2ne0 (mul_ne_zero hι0 hr₀)).1] at hsd
    rw [hA_eq] at h4
    omega
  · -- Non-adjacent distinct vertices: neither `w - u` nor `-(w - u)` is a nonzero square.
    intro u w hne hnadj
    have h4 := paley_four_mul_commonNeighborCard F hq hne
    rw [Finset.filter_eq_self.mpr fun a ha =>
        ⟨fun had => hnadj ⟨hne, a, (Finset.mem_erase.mp ha).1, had⟩,
         fun hand => hnadj ⟨hne, ι * a, mul_ne_zero hι0 (Finset.mem_erase.mp ha).1,
           by rw [mul_pow, hι2, hand, neg_one_mul, neg_neg]⟩⟩,
      hnz_card] at h4
    omega

end Cslib.Combinatorics.MooreAndFriendship
