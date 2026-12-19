/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.Internal
import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.SliceRank
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tri-colored sum-free, Ellenberg–Gijswijt cap-set, and Pellegrino bounds

Pure-algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans tri-colored sum-free bounds
([BlasiakChurchCohnGrochowNaslundSawinUmans2017]), Ellenberg–Gijswijt odd-prime cap-set bounds on
Mathlib's `ThreeAPFree` ([EllenbergGijswijt2017]), rational Cramer monomial-count bounds, and the
explicit `20`-element Pellegrino cap set in `AG(4, 3)` ([Pellegrino1970], [Edel2004]) with its
coordinate-concatenation product powers.

## Main definitions

* `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount`: degree-bounded monomial count
  `#{α : Fin n → Fin p | 3 * ∑ i, (α i).val ≤ (p - 1) * n}`.
* `Cslib.Combinatorics.SliceRankMethod.pellegrinoCap4`: the `20`-element punctured quadric cap set
  in `Fin 4 → ZMod 3`.

## Main results

* `Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_shift_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_prod_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.tricoloredSumFree_pow_mul_le_all_prime`: all-prime
  tri-colored sum-free bounds with label shifts and uniform saving `20 ^ n * m ≤ 3 * (19 * p) ^ n`.
* `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount_pow_le_of_weight`,
  `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount_pow_le_all_prime`: integer-weight
  Cramer certificates and all-prime monomial-count saving.
* `Cslib.Combinatorics.SliceRankMethod.threeAPFree_zmod3_iff`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_all_odd_prime_le`: Ellenberg–Gijswijt
  odd-prime cap-set bounds on `ThreeAPFree`.
* `Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_prodConcat`,
  `Cslib.Combinatorics.SliceRankMethod.threeAPFree_and_card_pellegrinoCap4`,
  `Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_zmod3_twenty_pow`: product cap sets,
  verification of `#pellegrinoCap4 = 20`, and `20 ^ m > 2 ^ (4 * m)` cap sets in `(ZMod 3)^(4 * m)`.

## References

* J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin, and C. Umans, *On cap
  sets and the group-theoretic approach to matrix multiplication*, Discrete Analysis (2017)
  [BlasiakChurchCohnGrochowNaslundSawinUmans2017].
* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_q^n` with no three-term arithmetic
  progression*, Annals of Mathematics (2017) [EllenbergGijswijt2017].
* G. Pellegrino, *Sul massimo ordine delle calotte in `S_{4, 3}`*, Matematiche (1970)
  [Pellegrino1970]; Y. Edel, *Extensions of generalized product caps*, Designs, Codes and
  Cryptography (2004) [Edel2004].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SliceRankMethod

open Finset
open scoped BigOperators
open Internal

/-- Degree-bounded monomial count `#{α : Fin n → Fin p | 3 * ∑ i, (α i).val ≤ (p - 1) * n}`. -/
@[expose] def lowDegMonomialCount (p n : ℕ) : ℕ :=
  #(univ.filter fun α : Fin n → Fin p => 3 * (∑ i : Fin n, (α i).val) ≤ (p - 1) * n)

/-- Pure-`ℕ` homogenized Cramer bound for `lowDegMonomialCount` cubed. -/
private theorem homog_cramer_cube_le {p n a b : ℕ} (hab : a ≤ b) :
    (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3 ≤
      (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ (3 * n) := by
  let K : ℕ := (p - 1) * n
  let M : Finset (Fin n → Fin p) := univ.filter fun α => 3 * (∑ i : Fin n, (α i).val) ≤ K
  let wt (α : Fin n → Fin p) : ℕ := ∏ i : Fin n, (a ^ (α i).val * b ^ (p - 1 - (α i).val))
  have hwt_sum : ∑ α : Fin n → Fin p, wt α = (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ n := by
    dsimp only [wt]
    rw [(Fintype.prod_sum (fun (_ : Fin n) (j : Fin p) =>
        a ^ j.val * b ^ (p - 1 - j.val))).symm, prod_const, card_univ, Fintype.card_fin]
    exact congr_arg (· ^ n) (Fin.sum_univ_eq_sum_range (fun j => a ^ j * b ^ (p - 1 - j)) p)
  have hwt_eq (α : Fin n → Fin p) :
      wt α = a ^ (∑ i : Fin n, (α i).val) * b ^ (K - ∑ i : Fin n, (α i).val) := by
    dsimp only [wt]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    have hsum : (∑ i : Fin n, (p - 1 - (α i).val)) + ∑ i : Fin n, (α i).val = K := by
      rw [← sum_add_distrib]
      have heach (i : Fin n) : p - 1 - (α i).val + (α i).val = p - 1 := by
        have := (α i).isLt
        omega
      simp_rw [heach]
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [show ∑ i : Fin n, (p - 1 - (α i).val) = K - ∑ i : Fin n, (α i).val by omega]
  have hterm_le (α β γ : Fin n → Fin p) (hα : α ∈ M) (hβ : β ∈ M) (hγ : γ ∈ M) :
      (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n ≤ wt α * wt β * wt γ := by
    have hαd := (mem_filter.mp hα).2
    have hβd := (mem_filter.mp hβ).2
    have hγd := (mem_filter.mp hγ).2
    set dα := ∑ i : Fin n, (α i).val
    set dβ := ∑ i : Fin n, (β i).val
    set dγ := ∑ i : Fin n, (γ i).val
    set d := dα + dβ + dγ
    have hlhs : (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n = a ^ d * (a ^ (K - d) * b ^ (2 * K)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc 2 (p - 1) n, ← mul_assoc (a ^ d), ← pow_add,
        show d + (K - d) = K by omega]
    have hrhs : wt α * wt β * wt γ = a ^ d * (b ^ (K - d) * b ^ (2 * K)) := by
      rw [hwt_eq α, hwt_eq β, hwt_eq γ,
        show a ^ dα * b ^ (K - dα) * (a ^ dβ * b ^ (K - dβ)) * (a ^ dγ * b ^ (K - dγ)) =
          (a ^ dα * a ^ dβ * a ^ dγ) * (b ^ (K - dα) * b ^ (K - dβ) * b ^ (K - dγ)) by ring,
        ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add b,
        show (K - dα) + (K - dβ) + (K - dγ) = (K - d) + 2 * K by omega]
    rw [hlhs, hrhs]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _))
  let tripleWt : (Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p) → ℕ
    | (α, β, γ) => wt α * wt β * wt γ
  calc (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3
      = ∑ _p₃ ∈ M ×ˢ (M ×ˢ M), (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n := by
          rw [sum_const, card_product, card_product, smul_eq_mul]
          dsimp only [lowDegMonomialCount, M, K]
          ring
    _ ≤ ∑ p₃ ∈ M ×ˢ (M ×ˢ M), tripleWt p₃ := sum_le_sum fun ⟨α, β, γ⟩ hp₃ =>
          hterm_le α β γ (mem_product.mp hp₃).1 (mem_product.mp (mem_product.mp hp₃).2).1
            (mem_product.mp (mem_product.mp hp₃).2).2
    _ ≤ ∑ p₃ ∈ (univ : Finset (Fin n → Fin p)) ×ˢ
          ((univ : Finset (Fin n → Fin p)) ×ˢ (univ : Finset (Fin n → Fin p))), tripleWt p₃ :=
          sum_le_sum_of_subset (product_subset_product (filter_subset _ _)
            (product_subset_product (filter_subset _ _) (filter_subset _ _)))
    _ = (∑ α : Fin n → Fin p, wt α) ^ 3 := by sum_ring [sum_product, tripleWt, pow_three]
    _ = (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ (3 * n) := by
          rw [hwt_sum, ← pow_mul, mul_comm n 3]

private theorem homog_cramer_cube_le_of_eq {p n a b A B : ℕ} (hab : a ≤ b)
    (hA : a ^ (p - 1) * b ^ (2 * (p - 1)) = A)
    (hB : (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ 3 = B) :
    A ^ n * lowDegMonomialCount p n ^ 3 ≤ B ^ n := by
  have h := homog_cramer_cube_le (p := p) (n := n) hab
  rwa [hA, pow_mul, hB] at h

private theorem zmod_one_sub_pow_eq_ite (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    1 - x ^ (p - 1) = if x = 0 then 1 else 0 := by
  have hp1 : p - 1 ≠ 0 := by
    have := (Fact.out : p.Prime).two_le
    omega
  split_ifs with hx
  · rw [hx, zero_pow hp1, sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one hx, sub_self]

private theorem add_pow_fin {R : Type*} [CommRing R] {p k : ℕ} (hk : k < p) (x y : R) :
    (x + y) ^ k = ∑ u : Fin p,
      if u.val ≤ k then (k.choose u.val : R) * x ^ u.val * y ^ (k - u.val) else 0 := by
  rw [add_pow, Fin.sum_univ_eq_sum_range (fun u =>
      if u ≤ k then (k.choose u : R) * x ^ u * y ^ (k - u) else 0) p,
    ← sum_subset (range_mono (Nat.succ_le_of_lt hk))]
  · refine sum_congr rfl fun u hu => ?_
    rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hu))]
    ring
  · intro u _ hu
    have hgt : ¬ u ≤ k := by
      simp only [mem_range] at hu
      omega
    exact ite_eq_right hgt

private def degLeTriples (p : ℕ) : Finset (Fin p × Fin p × Fin p) :=
  univ.filter fun τ => τ.1.val + τ.2.1.val + τ.2.2.val ≤ p - 1

private def shiftedFermatCoef (p : ℕ) [NeZero p] (τ : Fin p × Fin p × Fin p) (d : ZMod p) :
    ZMod p :=
  (if τ = (0, 0, 0) then 1 else 0) -
    (((p - 1).choose τ.1.val * (p - 1 - τ.1.val).choose τ.2.1.val *
      (p - 1 - τ.1.val - τ.2.1.val).choose τ.2.2.val : ℕ) : ZMod p) *
      d ^ (p - 1 - τ.1.val - τ.2.1.val - τ.2.2.val)

private theorem shifted_expansion (p : ℕ) [Fact p.Prime] (a b c d : ZMod p) :
    (1 : ZMod p) - (a + b + c + d) ^ (p - 1) =
      ∑ τ ∈ degLeTriples p, shiftedFermatCoef p τ d *
        (a ^ τ.1.val * b ^ τ.2.1.val * c ^ τ.2.2.val) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h0_mem : ((0 : Fin p), (0 : Fin p), (0 : Fin p)) ∈ degLeTriples p :=
    mem_filter.mpr ⟨mem_univ _, by simp only [Fin.val_zero, add_zero, Nat.zero_le]⟩
  simp_rw [shiftedFermatCoef, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_eq_single ((0 : Fin p), (0 : Fin p), (0 : Fin p))
      (fun τ _ h => by rw [ite_eq_right h, zero_mul]) (fun h => absurd h0_mem h)]
    simp only [ite_true, Fin.val_zero, pow_zero, mul_one]
  · rw [show a + b + c + d = a + (b + (c + d)) by ring, add_pow_fin (by omega : p - 1 < p),
      degLeTriples, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    split_ifs with hu
    · rw [add_pow_fin (show p - 1 - u.val < p by omega), mul_sum]
      refine sum_congr rfl fun v _ => ?_
      split_ifs with hv
      · rw [add_pow_fin (show p - 1 - u.val - v.val < p by omega), mul_sum, mul_sum]
        refine sum_congr rfl fun w _ => ?_
        dsimp only
        split_ifs with hw hsum
        · push_cast
          ring
        · omega
        · omega
        · rw [mul_zero, mul_zero]
      · rw [mul_zero]
        exact (sum_eq_zero fun w _ => ite_eq_right (by
          dsimp only
          omega)).symm
    · exact (sum_eq_zero fun v _ => sum_eq_zero fun w _ =>
        ite_eq_right (by
          dsimp only
          omega)).symm

private theorem tagged_sum_rank {F A H ι μ : Type*} [CommSemiring F] [Fintype H] {k : ℕ}
    (S : Finset ι) (M : Finset μ) (tag : Fin k → A → H)
    (coef : ι → (Fin k → H) → F) (lbl : ι → Fin k → μ) (basis : Fin k → μ → A → F)
    (hcov : ∀ ω ∈ S, ∃ j : Fin k, lbl ω j ∈ M)
    {T : (Fin k → A) → F}
    (hT : ∀ x, T x = ∑ ω ∈ S, coef ω (fun j => tag j (x j)) *
      ∏ j, basis j (lbl ω j) (x j)) :
    HasOrderSliceRankLe F k T (k * #M * Fintype.card H) := by
  classical
  rw [mul_assoc, ← card_univ, ← card_product]
  refine hasOrderSliceRankLe_of_covered_sum (S ×ˢ (univ : Finset (Fin k → H))) _
    (fun w => coef w.1 w.2) (fun w j => (lbl w.1 j, w.2 j))
    (fun j l a => if l.2 = tag j a then basis j l.1 a else 0)
    (fun w hw => by
      obtain ⟨j, hj⟩ := hcov w.1 (mem_product.mp hw).1
      exact ⟨j, mem_product.mpr ⟨hj, mem_univ _⟩⟩)
    fun x => ?_
  rw [hT, sum_product]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (fun j => tag j (x j))]
  · simp
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero]
  · simp

/-- A labelled slice-rank bound for tricolored families with a shift depending
on the labels. Both the admissibility test and the shift may be arbitrary.
This original variant permits carries from any section of a quotient map. -/
theorem card_tricoloredSumFree_shift_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    {H : Type*} [Fintype H]
    (x y z : Fin m → Fin n → ZMod p) (X Y Z : Fin m → H)
    (ok : H → H → H → Prop) (c : H → H → H → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k + c (X i) (Y j) (Z k) = 0 ∧
      ok (X i) (Y j) (Z k) ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n * Fintype.card H := by
  classical
  let tag : Fin 3 → Fin m → H := ![X, Y, Z]
  let g (a : Fin 3 → H) : ZMod p := if ok (a 0) (a 1) (a 2) then 1 else 0
  let T (f : Fin 3 → Fin m) : ZMod p :=
    (∏ l : Fin n, (1 - (x (f 0) l + y (f 1) l + z (f 2) l +
      c (X (f 0)) (Y (f 1)) (Z (f 2)) l) ^ (p - 1))) * g (fun i => tag i (f i))
  have hT_diag : ∀ f : Fin 3 → Fin m, T f ≠ 0 ↔ ∀ i j : Fin 3, f i = f j := fun f => by
    dsimp only [T]
    rw [mul_ne_zero_iff, prod_ne_zero_iff]
    change _ ∧ (if ok (X (f 0)) (Y (f 1)) (Z (f 2)) then (1 : ZMod p) else 0) ≠ 0 ↔ _
    simp only [zmod_one_sub_pow_eq_ite p, mem_univ, forall_true_left, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    have h := hdiag (f 0) (f 1) (f 2)
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply] at h
    rw [h]
    exact ⟨fun ⟨h₁, h₂⟩ i j => by fin_cases i <;> fin_cases j <;> simp [h₁, h₂],
      fun h => ⟨h 0 1, h 1 2⟩⟩
  let S := Fintype.piFinset fun _ : Fin n => degLeTriples p
  let M := univ.filter fun α : Fin n → Fin p => 3 * (∑ l : Fin n, (α l).val) ≤ (p - 1) * n
  let lbl (ω : Fin n → Fin p × Fin p × Fin p) : Fin 3 → Fin n → Fin p :=
    ![fun l => (ω l).1, fun l => (ω l).2.1, fun l => (ω l).2.2]
  let basis (j : Fin 3) (α : Fin n → Fin p) (i : Fin m) : ZMod p :=
    ∏ l : Fin n, ![x, y, z] j i l ^ (α l).val
  have hcov : ∀ ω ∈ S, ∃ j : Fin 3, lbl ω j ∈ M := by
    intro ω hω
    have hsum_le : (∑ l : Fin n, (lbl ω 0 l).val) + (∑ l : Fin n, (lbl ω 1 l).val) +
        (∑ l : Fin n, (lbl ω 2 l).val) ≤ (p - 1) * n := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact (sum_le_sum fun l _ => (mem_filter.mp (Fintype.mem_piFinset.mp hω l)).2).trans_eq
        (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
    exact if h0 : 3 * (∑ l : Fin n, (lbl ω 0 l).val) ≤ (p - 1) * n then
        ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
      else if h1 : 3 * (∑ l : Fin n, (lbl ω 1 l).val) ≤ (p - 1) * n then
        ⟨1, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      else ⟨2, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  let coef (ω : Fin n → Fin p × Fin p × Fin p) (a : Fin 3 → H) :=
    (∏ l : Fin n, shiftedFermatCoef p (ω l) (c (a 0) (a 1) (a 2) l)) * g a
  have hsr : HasOrderSliceRankLe (ZMod p) 3 T (3 * #M * Fintype.card H) :=
    tagged_sum_rank S M tag coef lbl basis hcov fun f => by
      dsimp only [T]
      simp_rw [shifted_expansion p]
      rw [prod_univ_sum, sum_mul]
      refine sum_congr rfl fun ω _ => ?_
      rw [prod_mul_distrib, Fin.prod_univ_three, mul_right_comm]
      dsimp only [basis, coef]
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      rfl
  have hle := (hasOrderSliceRankLe_diagonal_iff (ZMod p) (by decide : 2 ≤ 3) hT_diag _).mp hsr
  simpa only [Fintype.card_fin, lowDegMonomialCount, M] using hle

/-- Helper for the mixed pair-sumset bound, after
[BlasiakChurchCohnGrochowNaslundSawinUmans2017, Theorem 4.14]. This proves the
prime-field slice step with a label factor, leaving the prime-power case and
the real exponential estimate to the source. Splitting each slice on a label
requires only addition and zero on the label type. -/
theorem card_tricoloredSumFree_prod_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    {H : Type*} [Fintype H] [Add H] [Zero H]
    (x y z : Fin m → Fin n → ZMod p) (X Y Z : Fin m → H)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ∧ X i + Y j + Z k = 0 ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n * Fintype.card H :=
  card_tricoloredSumFree_shift_le_lowDeg p x y z X Y Z (fun a b c => a + b + c = 0)
    (fun _ _ _ => 0) (by simpa using hdiag)

/-- **Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (2017) All-Prime Tri-Colored Sum-Free
Theorem** (covering every prime `p ≥ 2`, including `p = 2`, and all `n, m : ℕ`). -/
theorem card_tricoloredSumFree_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (x y z : Fin m → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n := by
  simpa using card_tricoloredSumFree_prod_le_lowDeg p x y z (fun _ => (0 : ZMod 1))
    (fun _ => 0) (fun _ => 0) (by simpa using hdiag)

private theorem zmod3_add_eq_twice_iff :
    ∀ a b c : ZMod 3, a + b = c + c ↔ a + b + c = 0 := by
  decide

/-- Over `ZMod 3`, Mathlib's `ThreeAPFree` is equivalent to `x + y + z = 0 → x = y ∧ y = z`. -/
theorem threeAPFree_zmod3_iff {n : ℕ} (A : Set (Fin n → ZMod 3)) :
    ThreeAPFree A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z := by
  have heq (x y z : Fin n → ZMod 3) : x + y = z + z ↔ x + y + z = 0 := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply, zmod3_add_eq_twice_iff]
  refine ⟨fun hA x hx y hy z hz hsum => ?_, fun hA a ha b hb c hc hsum => ?_⟩
  · have hxz := hA hx hz hy ((heq x y z).mpr hsum)
    have hzy := hA.eq_right hx hz hy ((heq x y z).mpr hsum)
    exact ⟨hxz.trans hzy, hzy.symm⟩
  · obtain ⟨hac, hcb⟩ := hA a ha c hc b hb ((heq a c b).mp hsum)
    exact hac.trans hcb

/-- **Ellenberg–Gijswijt (2017) Cap-Set Theorem** for every odd prime `p` (`p ≠ 2`) and `n : ℕ`,
stated on Mathlib's `ThreeAPFree`. -/
theorem card_threeAPFree_le_lowDeg (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    {A : Finset (Fin n → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    #A ≤ 3 * lowDegMonomialCount p n := by
  have hp_odd : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h20)
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2p : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  let e : Fin #A ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine card_tricoloredSumFree_le_lowDeg p
    (fun i => (2 : ZMod p)⁻¹ • (e i).val)
    (fun i => (2 : ZMod p)⁻¹ • (e i).val)
    (fun i => -(e i).val) fun i j k => ?_
  constructor
  · intro hsum
    have hxy : (e i).val + (e j).val = (e k).val + (e k).val := funext fun l => by
      have hl : (2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e j).val l + -((e k).val l) = 0 :=
        by simpa only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] using
          congr_fun hsum l
      simp only [Pi.add_apply]
      calc (e i).val l + (e j).val l
          = 2 * ((2 : ZMod p)⁻¹ * ((e i).val l + (e j).val l)) := by
              rw [mul_inv_cancel_left₀ hp_odd]
        _ = 2 * (((2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e j).val l + -((e k).val l)) +
              (e k).val l) := by ring
        _ = (e k).val l + (e k).val l := by
              rw [hl, zero_add]
              ring
    have hik := hA (mem_coe.mpr (e i).property) (mem_coe.mpr (e k).property)
      (mem_coe.mpr (e j).property) hxy
    have hkj := hA.eq_right (mem_coe.mpr (e i).property) (mem_coe.mpr (e k).property)
      (mem_coe.mpr (e j).property) hxy
    exact ⟨e.injective (Subtype.ext (hik.trans hkj)), e.injective (Subtype.ext hkj.symm)⟩
  · rintro ⟨rfl, rfl⟩
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    calc (2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e i).val l + -((e i).val l)
        = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (e i).val l - (e i).val l := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hp_odd, one_mul, sub_self]

/-- **Division-free rational Ellenberg–Gijswijt bound on `(ZMod 3)^n`:**
`5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n` (`117649 / 5625 ≈ 20.9154 < 27`, effective base
`(117649 / 5625)^(1/3) ≈ 2.7552 < 3`). -/
theorem card_threeAPFree_zmod3_cube_le {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n := by
  have hle : #A ≤ 3 * lowDegMonomialCount 3 n := card_threeAPFree_le_lowDeg 3 (by decide) hA
  have hcram : 5625 ^ n * lowDegMonomialCount 3 n ^ 3 ≤ 117649 ^ n :=
    homog_cramer_cube_le_of_eq (p := 3) (a := 3) (b := 5) (by decide) (by decide) (by decide)
  calc 5625 ^ n * #A ^ 3
      ≤ 5625 ^ n * (3 * lowDegMonomialCount 3 n) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
    _ = 27 * (5625 ^ n * lowDegMonomialCount 3 n ^ 3) := by ring
    _ ≤ 27 * 117649 ^ n := Nat.mul_le_mul_left 27 hcram

private theorem weight_le (p n u v : ℕ) :
    (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3 ≤
      (∑ j ∈ range p, u ^ j * v ^ (p - 1 - j)) ^ (3 * n) := by
  rcases le_total u v with h | h
  · exact homog_cramer_cube_le h
  rw [← sum_range_reflect]
  have he : (∑ j ∈ range p, u ^ (p - 1 - j) * v ^ (p - 1 - (p - 1 - j))) =
      ∑ j ∈ range p, v ^ j * u ^ (p - 1 - j) := sum_congr rfl fun j hj => by
    have hj_le : j ≤ p - 1 := Nat.le_sub_one_of_lt (mem_range.mp hj)
    rw [Nat.sub_sub_self hj_le, mul_comm]
  rw [he]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ n)) (homog_cramer_cube_le h)
  rw [two_mul, pow_add, pow_add]
  nlinarith only [Nat.mul_le_mul_left (u ^ (p - 1) * v ^ (p - 1)) (Nat.pow_le_pow_left h (p - 1))]

/-- An integer weight certificate for a rational monomial-count exponent. -/
theorem lowDegMonomialCount_pow_le_of_weight {p u v a e : ℕ} (hu : 0 < u)
    (h : (∑ j ∈ range p, u ^ j * v ^ (p - 1 - j)) ^ (3 * e) ≤
      (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ e * p ^ (3 * a)) (n : ℕ) :
    lowDegMonomialCount p n ^ e ≤ (p ^ n) ^ a := by
  have hp : 0 < (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ e := by
    by_cases h1 : p ≤ 1
    · simp [Nat.sub_eq_zero_of_le h1]
    have hn := single_le_sum (f := fun j => u ^ j * v ^ (p - 1 - j))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show p - 1 < p by omega))
    have hu_pos : 0 < u ^ (p - 1) * v ^ (p - 1 - (p - 1)) := by
      rw [tsub_self, pow_zero, mul_one]
      exact pow_pos hu (p - 1)
    exact Nat.pos_of_mul_pos_right ((Nat.pow_pos (n := 3 * e) (hu_pos.trans_le hn)).trans_le h)
  have H := Nat.pow_le_pow_left (weight_le p n u v) e
  rw [mul_pow, pow_right_comm _ n, pow_right_comm _ 3, ← pow_mul _ (3 * n),
    show 3 * n * e = 3 * e * n by ring, pow_mul _ (3 * e)] at H
  have H' := H.trans (Nat.pow_le_pow_left h n)
  rw [mul_pow _ (p ^ (3 * a)), pow_right_comm p, mul_comm 3 a, pow_mul _ a 3] at H'
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left H' (by positivity))

private def capSetCramerNum (p : ℕ) : ℕ :=
  ∑ j ∈ range p, (2 * p - 1) ^ (3 * j) * (2 * p) ^ (3 * (p - 1 - j))

private def capSetCramerDen (p : ℕ) : ℕ :=
  (2 * p - 1) ^ (p - 1) * (2 * p) ^ (2 * (p - 1))

private theorem one_sub_pow_ge_cubic {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (k : ℚ) * x + (k : ℚ) * ((k : ℚ) - 1) / 2 * x ^ 2 -
      (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 * x ^ 3 ≤ (1 - x) ^ k
  | 0 => by norm_num
  | k + 1 => by
    have ih := one_sub_pow_ge_cubic hx0 hx1 k
    have hrem : 0 ≤ (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 * x ^ 4 := by
      rcases k with _ | _ | _ | m
      · norm_num
      · norm_num
      · norm_num
      · have hmul : ((m + 3 : ℕ) : ℚ) * (((m + 3 : ℕ) : ℚ) - 1) *
            (((m + 3 : ℕ) : ℚ) - 2) = ((m : ℚ) + 3) * ((m : ℚ) + 2) * ((m : ℚ) + 1) := by
          push_cast
          ring
        rw [hmul]
        positivity
    have hid : (1 - x) * (1 - (k : ℚ) * x + (k : ℚ) * ((k : ℚ) - 1) / 2 * x ^ 2 -
          (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 * x ^ 3) -
        (1 - ((k + 1 : ℕ) : ℚ) * x + ((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) / 2 * x ^ 2 -
          ((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) * (((k + 1 : ℕ) : ℚ) - 2) / 6 * x ^ 3) =
        (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6 * x ^ 4 := by
      push_cast
      ring
    rw [pow_succ' (1 - x) k]
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hx1)]

private theorem cramer_rat_ratio_le (t : ℕ) :
    let pQ : ℚ := (t : ℚ) + 7
    let r : ℚ := 1 - 1 / (2 * pQ)
    25 * (∑ j ∈ range (t + 7), (r ^ 3) ^ j) ≤ 23 * pQ * r ^ (t + 6) := by
  intro pQ r
  have hpQ_ne : pQ ≠ 0 := by positivity
  have hr_pos : 0 < r :=
    sub_pos.mpr ((div_lt_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℚ) t]))
  have hrp : (19 / 32 : ℚ) ≤ r ^ (t + 7) := by
    have hcb := one_sub_pow_ge_cubic (by positivity) (sub_nonneg.mp hr_pos.le) (t + 7)
    rw [show ((t + 7 : ℕ) : ℚ) = pQ by simp only [pQ, Nat.cast_add, Nat.cast_ofNat]] at hcb
    refine (sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_
      (by positivity : (0 : ℚ) < 96 * pQ ^ 3))).trans hcb
    rw [show 96 * pQ ^ 3 * (1 - pQ * (1 / (2 * pQ)) + pQ * (pQ - 1) / 2 * (1 / (2 * pQ)) ^ 2 -
        pQ * (pQ - 1) * (pQ - 2) / 6 * (1 / (2 * pQ)) ^ 3 - 19 / 32) =
        (t : ℚ) ^ 3 + 15 * (t : ℚ) ^ 2 + 59 * (t : ℚ) + 21 by
      field_simp [hpQ_ne]
      dsimp only [pQ]
      ring]
    positivity
  have hpoly : 25 * r * (1 - (19 / 32 : ℚ) ^ 3) ≤ 23 * pQ * (1 - r ^ 3) * (19 / 32) := by
    refine sub_nonneg.mp (nonneg_of_mul_nonneg_right ?_ (by positivity : (0 : ℚ) < 65536 * pQ ^ 2))
    rw [show 65536 * pQ ^ 2 *
        (23 * pQ * (1 - r ^ 3) * (19 / 32) - 25 * r * (1 - (19 / 32 : ℚ) ^ 3)) =
        47014 * (t : ℚ) ^ 2 + 634689 * (t : ℚ) + 2251009 by
      dsimp only [r]
      field_simp [hpQ_ne]
      dsimp only [pQ]
      ring]
    positivity
  have h1mr3_pos : 0 < 1 - r ^ 3 :=
    sub_pos.mpr (pow_lt_one₀ hr_pos.le (sub_lt_self 1 (by positivity)) (by decide))
  refine le_of_mul_le_mul_left ?_ (mul_pos hr_pos h1mr3_pos)
  have hr3p : (19 / 32 : ℚ) ^ 3 ≤ r ^ (3 * (t + 7)) :=
    (pow_le_pow_left₀ (by norm_num) hrp 3).trans_eq (by rw [← pow_mul, mul_comm])
  have hgeom : (1 - r ^ 3) * (∑ j ∈ range (t + 7), (r ^ 3) ^ j) = 1 - r ^ (3 * (t + 7)) := by
    rw [← neg_sub (r ^ 3), neg_mul, mul_geom_sum, ← pow_mul, neg_sub]
  have hstep := mul_le_mul_of_nonneg_left hrp (by positivity : 0 ≤ 23 * pQ * (1 - r ^ 3))
  nlinarith only [hr_pos, hr3p, hpoly, hgeom, hstep, pow_succ' r (t + 6)]

private theorem capSetCramerNum_ratio_le {p : ℕ} (hp3 : 3 ≤ p) (hodd : p % 2 = 1) :
    25 * capSetCramerNum p ≤ 23 * p * capSetCramerDen p := by
  by_cases hp7 : p < 7
  · rcases (by omega : p = 3 ∨ p = 5) with rfl | rfl <;> decide
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, p = t + 7 := ⟨p - 7, by omega⟩
  let pQ : ℚ := (t : ℚ) + 7
  have hpQ_cast : ((t + 7 : ℕ) : ℚ) = pQ := by simp only [pQ, Nat.cast_add, Nat.cast_ofNat]
  have hpQ_ne : pQ ≠ 0 := by positivity
  let r : ℚ := 1 - 1 / (2 * pQ)
  have hscale (k : ℕ) (hk : k ≤ 3 * (t + 6)) :
      (2 * pQ) ^ (3 * (t + 6)) * r ^ k =
        ((2 * (t + 7) - 1 : ℕ) : ℚ) ^ k * (2 * pQ) ^ (3 * (t + 6) - k) := by
    have hr_div : r = ((2 * (t + 7) - 1 : ℕ) : ℚ) / (2 * pQ) := by
      rw [Nat.cast_sub (by omega)]
      simp only [r, pQ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
      field_simp [hpQ_ne]
    conv_lhs => rw [hr_div, div_pow, show 3 * (t + 6) = k + (3 * (t + 6) - k) by omega,
      pow_add (2 * pQ), mul_comm ((2 * pQ) ^ k), mul_assoc, mul_div_cancel₀ _ (by positivity)]
    ring
  have hnum_Q : (2 * pQ) ^ (3 * (t + 6)) * (∑ j ∈ range (t + 7), (r ^ 3) ^ j) =
      (capSetCramerNum (t + 7) : ℚ) := by
    rw [capSetCramerNum, mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [← pow_mul, hscale (3 * j) (by omega), show 3 * (t + 6) - 3 * j = 3 * (t + 6 - j) by omega,
      show t + 7 - 1 = t + 6 by omega]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpQ_cast]
  have hden_Q : (2 * pQ) ^ (3 * (t + 6)) * r ^ (t + 6) = (capSetCramerDen (t + 7) : ℚ) := by
    rw [capSetCramerDen, hscale (t + 6) (by omega), show t + 7 - 1 = t + 6 by omega,
      show 3 * (t + 6) - (t + 6) = 2 * (t + 6) by omega]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hpQ_cast]
  have hmul := mul_le_mul_of_nonneg_left (cramer_rat_ratio_le t)
    (by positivity : 0 ≤ (2 * pQ) ^ (3 * (t + 6)))
  rw [show (2 * pQ) ^ (3 * (t + 6)) * (25 * ∑ j ∈ range (t + 7), (r ^ 3) ^ j) =
        25 * ((2 * pQ) ^ (3 * (t + 6)) * ∑ j ∈ range (t + 7), (r ^ 3) ^ j) by ring,
      show (2 * pQ) ^ (3 * (t + 6)) * (23 * pQ * r ^ (t + 6)) =
        23 * pQ * ((2 * pQ) ^ (3 * (t + 6)) * r ^ (t + 6)) by ring, hnum_Q, hden_Q] at hmul
  exact Nat.cast_le (α := ℚ).mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat, hpQ_cast] using hmul)

private theorem odd_prime_lowDeg_pow_le (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    25 ^ n * lowDegMonomialCount p n ≤ (23 * p) ^ n := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  have hden : 1 ≤ capSetCramerDen p :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
  have hcram : capSetCramerDen p ^ n * lowDegMonomialCount p n ≤ capSetCramerNum p ^ n := by
    have h := weight_le p n ((2 * p - 1) ^ 3) ((2 * p) ^ 3)
    rw [← Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0), mul_pow, pow_right_comm _ n,
      pow_right_comm (capSetCramerNum p) n, ← pow_mul (capSetCramerNum p)]
    unfold capSetCramerDen capSetCramerNum
    rw [mul_pow, pow_right_comm _ (p - 1), pow_right_comm _ (2 * (p - 1))]
    simpa only [← pow_mul] using h
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.one_le_pow n _ hden)
  calc capSetCramerDen p ^ n * (25 ^ n * lowDegMonomialCount p n)
      = 25 ^ n * (capSetCramerDen p ^ n * lowDegMonomialCount p n) := by ring
    _ ≤ 25 ^ n * capSetCramerNum p ^ n := Nat.mul_le_mul_left _ hcram
    _ = (25 * capSetCramerNum p) ^ n := (mul_pow _ _ _).symm
    _ ≤ (23 * p * capSetCramerDen p) ^ n :=
          Nat.pow_le_pow_left (capSetCramerNum_ratio_le hp3 hodd) n
    _ = capSetCramerDen p ^ n * (23 * p) ^ n := by rw [mul_pow, mul_comm]

/-- Uniform monomial-count estimate for every prime, including two. -/
theorem lowDegMonomialCount_pow_le_all_prime (p : ℕ) [Fact p.Prime] (n : ℕ) :
    20 ^ n * lowDegMonomialCount p n ≤ (19 * p) ^ n := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [← Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)]
    have hc : 4 ^ n * lowDegMonomialCount 2 n ^ 3 ≤ 27 ^ n :=
      homog_cramer_cube_le_of_eq (p := 2) (a := 1) (b := 2) (by decide) (by decide) (by decide)
    calc (20 ^ n * lowDegMonomialCount 2 n) ^ 3
        = 2000 ^ n * (4 ^ n * lowDegMonomialCount 2 n ^ 3) := by
            rw [mul_pow, pow_right_comm 20 n 3, show (20 ^ 3 : ℕ) = 2000 * 4 by decide, mul_pow]
            ring
      _ ≤ 2000 ^ n * 27 ^ n := Nat.mul_le_mul_left _ hc
      _ = 54000 ^ n := by
            rw [← mul_pow]
            norm_num
      _ ≤ (54872 : ℕ) ^ n := Nat.pow_le_pow_left (by decide) n
      _ = ((19 * 2) ^ n) ^ 3 := by
            rw [pow_right_comm (19 * 2) n 3]
            norm_num
  · refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 25 ^ n)
    calc 25 ^ n * (20 ^ n * lowDegMonomialCount p n)
        = 20 ^ n * (25 ^ n * lowDegMonomialCount p n) := by ring
      _ ≤ 20 ^ n * (23 * p) ^ n := Nat.mul_le_mul_left _ (odd_prime_lowDeg_pow_le p hp2 n)
      _ = (460 * p) ^ n := by
            rw [← mul_pow]
            ring_nf
      _ ≤ (475 * p) ^ n := Nat.pow_le_pow_left (by omega) n
      _ = 25 ^ n * (19 * p) ^ n := by
            rw [← mul_pow]
            ring_nf

/-- **Universal all-prime (`p ≥ 2`, including `p = 2`) zero-`Real` exponential tri-colored saving:**
`20 ^ n * m ≤ 3 * (19 * p) ^ n`. -/
theorem tricoloredSumFree_pow_mul_le_all_prime (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (x y z : Fin m → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) :
    20 ^ n * m ≤ 3 * (19 * p) ^ n := by
  calc 20 ^ n * m
      ≤ 20 ^ n * (3 * lowDegMonomialCount p n) :=
          Nat.mul_le_mul_left _ (card_tricoloredSumFree_le_lowDeg p x y z hdiag)
    _ = 3 * (20 ^ n * lowDegMonomialCount p n) := by ring
    _ ≤ 3 * (19 * p) ^ n := Nat.mul_le_mul_left 3 (lowDegMonomialCount_pow_le_all_prime p n)

/-- **Universal all-odd-prime (`p ≥ 3`) pure-`ℕ` exponential cap-set bound:**
`25 ^ n * #A ≤ 3 * (23 * p) ^ n`. -/
theorem card_threeAPFree_all_odd_prime_le (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    {A : Finset (Fin n → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    25 ^ n * #A ≤ 3 * (23 * p) ^ n := by
  calc 25 ^ n * #A
      ≤ 25 ^ n * (3 * lowDegMonomialCount p n) :=
          Nat.mul_le_mul_left _ (card_threeAPFree_le_lowDeg p hp hA)
    _ = 3 * (25 ^ n * lowDegMonomialCount p n) := by ring
    _ ≤ 3 * (23 * p) ^ n := Nat.mul_le_mul_left 3 (odd_prime_lowDeg_pow_le p hp n)

private theorem threeAPFree_prodConcatFinset {p n₁ n₂ : ℕ} {A : Finset (Fin n₁ → ZMod p)}
    {B : Finset (Fin n₂ → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n₁ → ZMod p)))
    (hB : ThreeAPFree (B : Set (Fin n₂ → ZMod p))) :
    ThreeAPFree (prodConcatFinset A B : Set (Fin (n₁ + n₂) → ZMod p)) := by
  intro a ha b hb c hc hsum
  obtain ⟨qa, qc, qb, haA, haB, hcA, hcB, hbA, hbB, rfl, rfl, rfl, hsum₁, hsum₂⟩ :=
    prodConcatFinset_threeAP_decomp (mem_coe.mp ha) (mem_coe.mp hc) (mem_coe.mp hb)
      (by rwa [two_nsmul])
  rw [two_nsmul] at hsum₁ hsum₂
  rw [hA (mem_coe.mpr haA) (mem_coe.mpr hbA) (mem_coe.mpr hcA) hsum₁,
    hB (mem_coe.mpr haB) (mem_coe.mpr hbB) (mem_coe.mpr hcB) hsum₂]

/-- Coordinate-concatenation product preserves `ThreeAPFree` and multiplies cardinalities. -/
theorem exists_threeAPFree_prodConcat {p n₁ n₂ : ℕ} {A : Finset (Fin n₁ → ZMod p)}
    {B : Finset (Fin n₂ → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n₁ → ZMod p)))
    (hB : ThreeAPFree (B : Set (Fin n₂ → ZMod p))) :
    ∃ C : Finset (Fin (n₁ + n₂) → ZMod p),
      ThreeAPFree (C : Set (Fin (n₁ + n₂) → ZMod p)) ∧ #C = #A * #B :=
  ⟨prodConcatFinset A B, threeAPFree_prodConcatFinset hA hB, card_prodConcatFinset A B⟩

/-- **Explicit `20`-element cap set in `AG(4, 3)`** (realizing the maximum cap size `20` established
for `PG(4, 3)` by Pellegrino, 1970): the punctured isotropic cone
`{x : Fin 4 → ZMod 3 | x ≠ 0 ∧ x 0 * x 1 = x 2 ^ 2 + x 3 ^ 2}` of an elliptic quadric. -/
@[expose] def pellegrinoCap4 : Finset (Fin 4 → ZMod 3) :=
  univ.filter fun x => x ≠ 0 ∧ x 0 * x 1 = x 2 ^ 2 + x 3 ^ 2

private def pellegrinoQuad (x : Fin 4 → ZMod 3) : ZMod 3 :=
  x 0 * x 1 - x 2 ^ 2 - x 3 ^ 2

private def pellegrinoBilin (x y : Fin 4 → ZMod 3) : ZMod 3 :=
  x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3

private theorem zmod3_sq_add_sq_eq_zero :
    ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

private theorem zmod3_add_eq_zero_of_ne_zero_ne :
    ∀ c d : ZMod 3, c ≠ 0 → d ≠ 0 → c ≠ d → c + d = 0 := by
  decide

private theorem zmod3_neg_add_self : ∀ a : ZMod 3, -(a + a) = a := by
  decide

private theorem zmod3_neg_add_two_mul : ∀ a : ZMod 3, -(a + 2 * a) = 0 := by
  decide

private theorem zmod3_eq_two_of_ne : ∀ a : ZMod 3, a ≠ 0 → a ≠ 1 → a = 2 := by
  decide

private theorem pellegrinoQuad_tail_zero {w : Fin 4 → ZMod 3}
    (hw0 : w 0 = 0) (hwQ : pellegrinoQuad w = 0) : w 2 = 0 ∧ w 3 = 0 := by
  dsimp only [pellegrinoQuad] at hwQ
  rw [hw0] at hwQ
  exact zmod3_sq_add_sq_eq_zero (w 2) (w 3) (by linear_combination -hwQ)

private theorem pellegrino_eq_smul_of_bilin_zero {x y : Fin 4 → ZMod 3}
    (hxQ0 : x 0 * x 1 = x 2 ^ 2 + x 3 ^ 2) (hyQ0 : y 0 * y 1 = y 2 ^ 2 + y 3 ^ 2)
    (hBxy : pellegrinoBilin x y = 0) (hx0 : x 0 ≠ 0) :
    y = (y 0 * (x 0)⁻¹) • x := by
  have hchar : (3 : ZMod 3) = 0 := rfl
  let w : Fin 4 → ZMod 3 := y 0 • x - x 0 • y
  have hw0 : w 0 = 0 := by
    dsimp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hwQ : pellegrinoQuad w = 0 := by
    dsimp only [pellegrinoQuad, pellegrinoBilin, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    linear_combination y 0 ^ 2 * hxQ0 + x 0 ^ 2 * hyQ0 - x 0 * y 0 * hBxy +
      x 0 * y 0 * (x 2 * y 2 + x 3 * y 3) * hchar
  obtain ⟨hw2, hw3⟩ := pellegrinoQuad_tail_zero hw0 hwQ
  have hw1 : w 1 = 0 := by
    have hBw : pellegrinoBilin w x = 0 := by
      dsimp only [pellegrinoBilin, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
      linear_combination 2 * y 0 * hxQ0 - x 0 * hBxy + y 0 * (x 2 ^ 2 + x 3 ^ 2) * hchar
    simp only [pellegrinoBilin, hw0, hw2, hw3, zero_mul, zero_add, add_zero] at hBw
    exact (mul_eq_zero.mp hBw).resolve_right hx0
  have hw_zero : w = 0 := funext fun i => by fin_cases i <;> assumption
  funext i
  have hwi : y 0 * x i - x 0 * y i = 0 := by
    simpa only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congr_fun hw_zero i
  dsimp only [Pi.smul_apply, smul_eq_mul]
  calc y i = (x 0)⁻¹ * (x 0 * y i) := by rw [inv_mul_cancel_left₀ hx0]
    _ = (x 0)⁻¹ * (y 0 * x i) := by rw [(sub_eq_zero.mp hwi).symm]
    _ = y 0 * (x 0)⁻¹ * x i := by ring

/-- `pellegrinoCap4` is `ThreeAPFree` of cardinality `20` in `Fin 4 → ZMod 3`. -/
theorem threeAPFree_and_card_pellegrinoCap4 :
    ThreeAPFree (pellegrinoCap4 : Set (Fin 4 → ZMod 3)) ∧ #pellegrinoCap4 = 20 := by
  refine ⟨?_, by decide⟩
  rw [threeAPFree_zmod3_iff]
  intro x hx y hy z hz hsum
  rcases (mem_filter.mp (mem_coe.mp hx)).2 with ⟨hx_ne, hxQ0⟩
  rcases (mem_filter.mp (mem_coe.mp hy)).2 with ⟨hy_ne, hyQ0⟩
  rcases (mem_filter.mp (mem_coe.mp hz)).2 with ⟨hz_ne, hzQ0⟩
  have hQx : pellegrinoQuad x = 0 := by
    dsimp only [pellegrinoQuad]
    linear_combination hxQ0
  have hQy : pellegrinoQuad y = 0 := by
    dsimp only [pellegrinoQuad]
    linear_combination hyQ0
  have hz_eq : z = -(x + y) := eq_neg_of_add_eq_zero_right hsum
  have hBxy : pellegrinoBilin x y = 0 := by
    have hchar : (3 : ZMod 3) = 0 := rfl
    have hQz : (-(x 0 + y 0)) * (-(x 1 + y 1)) = (-(x 2 + y 2)) ^ 2 + (-(x 3 + y 3)) ^ 2 := by
      simpa only [hz_eq, Pi.neg_apply, Pi.add_apply] using hzQ0
    dsimp only [pellegrinoBilin]
    linear_combination hQz - hxQ0 - hyQ0 + (x 2 * y 2 + x 3 * y 3) * hchar
  have hxy_eq : x = y := by
    by_cases hx0 : x 0 = 0
    · obtain ⟨hx2, hx3⟩ := pellegrinoQuad_tail_zero hx0 hQx
      have hx1_ne : x 1 ≠ 0 := fun hx1 => hx_ne (funext fun i => by fin_cases i <;> assumption)
      have hy0 : y 0 = 0 := by
        simp only [pellegrinoBilin, hx0, hx2, hx3, zero_mul, zero_add, add_zero] at hBxy
        exact (mul_eq_zero.mp hBxy).resolve_left hx1_ne
      obtain ⟨hy2, hy3⟩ := pellegrinoQuad_tail_zero hy0 hQy
      have hy1_ne : y 1 ≠ 0 := fun hy1 => hy_ne (funext fun i => by fin_cases i <;> assumption)
      have hx1_eq_y1 : x 1 = y 1 := by
        by_contra hne1
        have hxy1_zero := zmod3_add_eq_zero_of_ne_zero_ne (x 1) (y 1) hx1_ne hy1_ne hne1
        exact hz_ne (by
          rw [hz_eq]
          funext i
          fin_cases i <;> simp only [Pi.neg_apply, Pi.add_apply, Pi.zero_apply, Fin.zero_eta,
            Fin.mk_one, Fin.reduceFinMk, hx0, hy0, hx2, hy2, hx3, hy3, hxy1_zero, add_zero,
            neg_zero])
      funext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hx0, hy0, hx1_eq_y1,
        hx2, hy2, hx3, hy3]
    · have hy_lam := pellegrino_eq_smul_of_bilin_zero hxQ0 hyQ0 hBxy hx0
      set lam : ZMod 3 := y 0 * (x 0)⁻¹
      have hlam_ne0 : lam ≠ 0 := fun hl0 => hy_ne (by rw [hy_lam, hl0, zero_smul])
      have hlam_eq1 : lam = 1 := by_contra fun hne1 => hz_ne (by
        rw [hz_eq, hy_lam, zmod3_eq_two_of_ne lam hlam_ne0 hne1]
        exact funext fun i => zmod3_neg_add_two_mul (x i))
      rw [hy_lam, hlam_eq1, one_smul]
  refine ⟨hxy_eq, ?_⟩
  rw [hz_eq, hxy_eq]
  exact funext fun i => (zmod3_neg_add_self (y i)).symm

/-- **Super-`2^n` cap-set product lower bound on `(ZMod 3)^(4 * m)`:** explicit `ThreeAPFree` sets
of size `20 ^ m`, strictly exceeding `2 ^ (4 * m) = 16 ^ m` for every `1 ≤ m`. -/
theorem exists_threeAPFree_zmod3_twenty_pow (m : ℕ) :
    ∃ A : Finset (Fin (4 * m) → ZMod 3),
      ThreeAPFree (A : Set (Fin (4 * m) → ZMod 3)) ∧ #A = 20 ^ m ∧
      (1 ≤ m → 2 ^ (4 * m) < #A) := by
  have hfree : ThreeAPFree (prodConcatPow pellegrinoCap4 m : Set (Fin (4 * m) → ZMod 3)) :=
    prodConcatPow_preserves
      (fun {n} (A : Finset (Fin n → ZMod 3)) => ThreeAPFree (A : Set (Fin n → ZMod 3)))
      (by
        rw [coe_singleton]
        exact threeAPFree_singleton 0)
      threeAPFree_and_card_pellegrinoCap4.1
      threeAPFree_prodConcatFinset m
  have hcard : #(prodConcatPow pellegrinoCap4 m) = 20 ^ m := by
    rw [card_prodConcatPow, threeAPFree_and_card_pellegrinoCap4.2]
  refine ⟨prodConcatPow pellegrinoCap4 m, hfree, hcard, fun hm => ?_⟩
  rw [hcard, pow_mul]
  exact Nat.pow_lt_pow_left (by decide : 2 ^ 4 < 20) (by omega)

end Cslib.Combinatorics.SliceRankMethod
