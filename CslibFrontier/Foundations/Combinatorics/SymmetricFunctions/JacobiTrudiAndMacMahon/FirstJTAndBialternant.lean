/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.YoungTableaux.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Foundations.Combinatorics.SymmetricFunctions.JacobiTrudiAndMacMahon.DiagonalGridAndSecondJT
import CslibFrontier.Foundations.Data.MvPolynomial.MonomialProd
import CslibFrontier.Foundations.LinearAlgebra.Matrix.JacobiMinors
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Symmetric-Function Convolution, First Jacobi–Trudi, Cauchy Bialternant, and Weyl Dimension

Develops the characteristic-free alternating convolution between `MvPolynomial.esymm` and
`MvPolynomial.hsymm`, derives the **First Jacobi–Trudi Identity** (`schurPoly_eq_det_hsymm`) from
the Second Jacobi–Trudi Identity via Jacobi's complementary minor theorem on inverse triangular
Toeplitz matrices `H * E = 1` and the Maya-diagram permutation, and establishes single-row/column
Schur specializations, Cauchy's bialternant identity, and Weyl's `GL_n` dimension formula.

## Main results

* `Cslib.Combinatorics.LGV.sum_alt_esymm_mul_hsymm`: `∑_{r = 0}^m (-1)^r e_r h_{m - r} = 0` for
  `1 ≤ m`.
* `Cslib.Combinatorics.LGV.schurPoly_eq_det_hsymm`: First Jacobi–Trudi identity
  `s_λ = det [h_{λ_i + j - i}]` over every `[CommRing R]`.
* `Cslib.Combinatorics.LGV.schurPoly_singleRow_and_singleCol`: `s_{(d)} = h_d` and
  `s_{(1^d)} = e_d`.
* `Cslib.Combinatorics.LGV.det_alternant_eq_schurPoly_mul_det_vandermonde`: Cauchy's bialternant
  identity over every `[CommRing R]`.
* `Cslib.Combinatorics.LGV.card_boundedSSYTFinset_mul_prod_diff`: Weyl's cleared-denominator
  `GL_n` dimension formula on `boundedSSYTFinset lam n`.

## References

* C. G. J. Jacobi (1841), N. Trudi (1864), A.-L. Cauchy (1815), H. Weyl; see
  [R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Ch. 7][Stanley1999].
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Combinatorics.LGV

open scoped BigOperators
open YoungTableaux

universe u

/-! ### 1. Complete homogeneous coefficients and alternating `e_r`–`h_k` convolution -/

private theorem multiset_map_X_prod_eq_monomial (R : Type u) [CommRing R] {n : ℕ}
    (m : Multiset (Fin n)) :
    (m.map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R)).prod =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => m.count i) (1 : R) := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.count_zero]
    have h0 : (Finsupp.equivFunOnFinite.symm fun _ : Fin n => (0 : ℕ)) = 0 := by
      ext
      simp
    rw [h0, MvPolynomial.monomial_zero', map_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih]
    have hX : (MvPolynomial.X a : MvPolynomial (Fin n) R) =
        MvPolynomial.monomial (Finsupp.single a 1) 1 := rfl
    rw [hX, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun e => MvPolynomial.monomial e (1 : R)) ?_
    ext i
    change Finsupp.single a 1 i + s.count i = (a ::ₘ s).count i
    rw [Multiset.count_cons]
    by_cases hia : i = a
    · subst hia
      simp [Nat.add_comm]
    · simp [hia]

private theorem coeff_hsymm (R : Type u) [CommRing R] (n d : ℕ) (μ : Fin n →₀ ℕ) :
    (MvPolynomial.hsymm (Fin n) R d).coeff μ = if ∑ i : Fin n, μ i = d then 1 else 0 := by
  rw [MvPolynomial.hsymm, MvPolynomial.coeff_sum]
  simp_rw [multiset_map_X_prod_eq_monomial, MvPolynomial.coeff_monomial]
  by_cases hsum : ∑ i : Fin n, μ i = d
  · simp only [hsum, ↓reduceIte]
    let m : Multiset (Fin n) := Finset.univ.sum fun i : Fin n => Multiset.replicate (μ i) i
    have hm_count : ∀ i : Fin n, m.count i = μ i := fun i => by
      dsimp only [m]
      rw [Multiset.count_sum', Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Multiset.count_replicate, hji]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have hm_card : m.card = d := by
      dsimp only [m]
      rw [Multiset.card_sum]
      simpa only [Multiset.card_replicate] using hsum
    let s₀ : Sym (Fin n) d := ⟨m, hm_card⟩
    refine (Finset.sum_eq_single_of_mem s₀ (Finset.mem_univ s₀) ?_).trans ?_
    · intro s _ hne
      have hne' : (Finsupp.equivFunOnFinite.symm fun i : Fin n => s.val.count i) ≠ μ := fun h =>
        hne (Subtype.ext (Multiset.ext.mpr fun i => by
          have := congrArg (fun g : Fin n →₀ ℕ => g i) h
          exact this.trans (hm_count i).symm))
      exact ite_eq_right_iff.mpr fun h => absurd h.symm hne'
    · have heq : (Finsupp.equivFunOnFinite.symm fun i : Fin n => m.count i) = μ := by
        ext i
        exact hm_count i
      exact ite_eq_left_iff.mpr fun h => absurd heq.symm h
  · simp only [hsum, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hs_sum : ∑ i : Fin n, s.val.count i = d := by
      have hsub : ∑ i ∈ s.val.toFinset, s.val.count i = ∑ i : Fin n, s.val.count i :=
        Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
          Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hi)
      rw [← hsub, Multiset.toFinset_sum_count_eq, s.prop]
    have hne : (Finsupp.equivFunOnFinite.symm fun i : Fin n => s.val.count i) ≠ μ := fun h =>
      hsum (by rw [← h]; exact hs_sum)
    exact ite_eq_right_iff.mpr fun h => absurd h.symm hne

private theorem coeff_sum_powersetCard_mul_hsymm (R : Type u) [CommRing R] {n : ℕ}
    (U : Finset (Fin n)) (r k : ℕ) (μ : Fin n →₀ ℕ) :
    ((∑ S ∈ U.powersetCard r, ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R)) *
        MvPolynomial.hsymm (Fin n) R k).coeff μ =
      if ∑ i : Fin n, μ i = r + k then
        (((U.filter fun i : Fin n => 0 < μ i).powersetCard r).card : R)
      else 0 := by
  let ind (S : Finset (Fin n)) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => if i ∈ S then 1 else 0
  have heq : (∑ S ∈ U.powersetCard r, ∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) R)) =
      ∑ S ∈ U.powersetCard r, MvPolynomial.monomial (ind S) (1 : R) :=
    Finset.sum_congr rfl fun S _ => MvPolynomial.prod_X_eq_monomial_indicator S
  rw [heq, Finset.sum_mul, MvPolynomial.coeff_sum]
  let S_pos : Finset (Fin n) := U.filter fun i => 0 < μ i
  have hterm : ∀ S ∈ U.powersetCard r,
      (MvPolynomial.monomial (ind S) (1 : R) * MvPolynomial.hsymm (Fin n) R k).coeff μ =
        if ∑ i : Fin n, μ i = r + k ∧ S ⊆ S_pos then 1 else 0 := by
    intro S hS
    obtain ⟨hSubU, hScard⟩ := Finset.mem_powersetCard.mp hS
    rw [MvPolynomial.coeff_monomial_mul']
    by_cases hle : ind S ≤ μ
    · simp only [hle, ↓reduceIte, one_mul, coeff_hsymm]
      have hsub : S ⊆ S_pos := fun i hi => by
        have h1 : ind S i ≤ μ i := hle i
        change (if i ∈ S then 1 else 0) ≤ μ i at h1
        simp only [hi, ↓reduceIte] at h1
        exact Finset.mem_filter.mpr ⟨hSubU hi, by omega⟩
      have hsum_sub : (∑ i : Fin n, (μ - ind S) i) + r = ∑ i : Fin n, μ i := by
        calc (∑ i : Fin n, (μ - ind S) i) + r
            = (∑ i : Fin n, (μ - ind S) i) + ∑ i : Fin n, ind S i := by
                congr 1
                simp [ind, hScard]
          _ = ∑ i : Fin n, ((μ - ind S) i + ind S i) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin n, μ i := Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
      by_cases hsum : ∑ i : Fin n, μ i = r + k
      · have hk : (∑ i : Fin n, (μ - ind S) i) = k := by omega
        simp only [hk, hsum, hsub, and_self, ↓reduceIte]
      · have hne : (∑ i : Fin n, (μ - ind S) i) ≠ k := by omega
        simp only [hne, hsum, false_and, ↓reduceIte]
    · simp only [hle, ↓reduceIte]
      have hnsub : ¬ (S ⊆ S_pos) := fun hsub => hle fun i => by
        change (if i ∈ S then 1 else 0) ≤ μ i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          exact (Finset.mem_filter.mp (hsub hi)).2
        · simp only [hi, ↓reduceIte]
          exact Nat.zero_le _
      simp only [hnsub, and_false, ↓reduceIte]
  rw [Finset.sum_congr rfl hterm]
  by_cases hsum : ∑ i : Fin n, μ i = r + k
  · simp only [hsum, true_and, ↓reduceIte, Finset.sum_boole]
    congr 2
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ => ⟨hsub, hc⟩,
      fun ⟨hsub, hc⟩ => ⟨⟨hsub.trans (Finset.filter_subset _ _), hc⟩, hsub⟩⟩
  · simp [hsum]

private theorem sum_range_neg_one_pow_mul_choose (R : Type u) [CommRing R] {s N : ℕ} (hs : s < N) :
    ∑ r ∈ Finset.range N, (-1 : R) ^ r * (s.choose r : R) = if s = 0 then 1 else 0 := by
  have htrunc : ∑ r ∈ Finset.range N, (-1 : R) ^ r * (s.choose r : R) =
      ∑ r ∈ Finset.range (s + 1), (-1 : R) ^ r * (s.choose r : R) :=
    (Finset.sum_subset (Finset.range_mono hs) fun r _ hnot => by
      have hgt : s < r := Nat.lt_of_succ_le (not_lt.mp (by simpa [Finset.mem_range] using hnot))
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, mul_zero]).symm
  have hcast := congrArg (Int.cast (R := R)) (Int.alternating_sum_range_choose (n := s))
  rw [htrunc]
  split_ifs at hcast ⊢ <;>
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_zero, Int.cast_natCast] using hcast

private theorem coeff_sum_alt_powersetCard_mul_hsymm (R : Type u) [CommRing R] {n : ℕ}
    (U : Finset (Fin n)) (M N : ℕ) (hN : U.card < N ∨ M < N) (μ : Fin n →₀ ℕ) :
    (∑ r ∈ Finset.range N,
        (-1 : MvPolynomial (Fin n) R) ^ r *
          (∑ S ∈ U.powersetCard r, ∏ i ∈ S, MvPolynomial.X i) *
          (if r ≤ M then MvPolynomial.hsymm (Fin n) R (M - r) else 0)).coeff μ =
      if ∑ i : Fin n, μ i = M ∧ ∀ i ∈ U, μ i = 0 then 1 else 0 := by
  rw [MvPolynomial.coeff_sum]
  let S_pos : Finset (Fin n) := U.filter fun i => 0 < μ i
  have hcard_le_M : ∑ i : Fin n, μ i = M → S_pos.card ≤ M := fun hsum =>
    calc S_pos.card = ∑ _i ∈ S_pos, 1 := by simp
      _ ≤ ∑ i ∈ S_pos, μ i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin n, μ i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = M := hsum
  have hterm : ∀ r ∈ Finset.range N,
      ((-1 : MvPolynomial (Fin n) R) ^ r *
        (∑ S ∈ U.powersetCard r, ∏ i ∈ S, MvPolynomial.X i) *
        (if r ≤ M then MvPolynomial.hsymm (Fin n) R (M - r) else 0)).coeff μ =
      if ∑ i : Fin n, μ i = M then (-1 : R) ^ r * (S_pos.card.choose r : R) else 0 := by
    intro r _
    by_cases hrM : r ≤ M
    · simp only [hrM, ↓reduceIte]
      have hmul : (-1 : MvPolynomial (Fin n) R) ^ r *
          (∑ S ∈ U.powersetCard r, ∏ i ∈ S, MvPolynomial.X i) *
          MvPolynomial.hsymm (Fin n) R (M - r) =
          MvPolynomial.C ((-1 : R) ^ r) *
            ((∑ S ∈ U.powersetCard r, ∏ i ∈ S, MvPolynomial.X i) *
              MvPolynomial.hsymm (Fin n) R (M - r)) := by
        rw [map_pow, map_neg, map_one, mul_assoc]
      rw [hmul, MvPolynomial.coeff_C_mul, coeff_sum_powersetCard_mul_hsymm,
        Nat.add_sub_cancel' hrM, Finset.card_powersetCard]
      split_ifs <;> simp [S_pos]
    · simp only [hrM, ↓reduceIte, mul_zero]
      change (0 : R) = _
      by_cases hsum : ∑ i : Fin n, μ i = M
      · simp only [hsum, ↓reduceIte]
        have := hcard_le_M hsum
        rw [Nat.choose_eq_zero_of_lt (by omega : S_pos.card < r), Nat.cast_zero, mul_zero]
      · simp [hsum]
  rw [Finset.sum_congr rfl hterm]
  by_cases hsum : ∑ i : Fin n, μ i = M
  · simp only [hsum, true_and, ↓reduceIte]
    have hs_lt : S_pos.card < N := by
      rcases hN with hU | hM
      · exact lt_of_le_of_lt (Finset.card_filter_le _ _) hU
      · exact lt_of_le_of_lt (hcard_le_M hsum) hM
    rw [sum_range_neg_one_pow_mul_choose R hs_lt]
    have hiff : S_pos.card = 0 ↔ ∀ i ∈ U, μ i = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact ⟨fun h i hi => Nat.eq_zero_of_not_pos (h hi),
        fun h i hi hpos => by have := h i hi; omega⟩
    by_cases hs0 : S_pos.card = 0
    · rw [ite_eq_left hs0, ite_eq_left (hiff.mp hs0)]
    · rw [ite_eq_right hs0, ite_eq_right (mt hiff.mpr hs0)]
  · simp [hsum]

/-- Fundamental alternating convolution `∑_{r = 0}^m (-1)^r e_r h_{m - r} = 0` for `1 ≤ m`. -/
theorem sum_alt_esymm_mul_hsymm (R : Type u) [CommRing R] (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.range (m + 1),
      (-1 : MvPolynomial (Fin n) R) ^ r * MvPolynomial.esymm (Fin n) R r *
        MvPolynomial.hsymm (Fin n) R (m - r) = 0 := by
  ext μ
  have hcongr : ∑ r ∈ Finset.range (m + 1),
      (-1 : MvPolynomial (Fin n) R) ^ r * MvPolynomial.esymm (Fin n) R r *
        MvPolynomial.hsymm (Fin n) R (m - r) =
      ∑ r ∈ Finset.range (m + 1),
        (-1 : MvPolynomial (Fin n) R) ^ r *
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ S, MvPolynomial.X i) *
          (if r ≤ m then MvPolynomial.hsymm (Fin n) R (m - r) else 0) :=
    Finset.sum_congr rfl fun r hr => by
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), MvPolynomial.esymm]
  rw [hcongr, coeff_sum_alt_powersetCard_mul_hsymm R Finset.univ m (m + 1)
    (Or.inr (Nat.lt_succ_self m)) μ]
  change _ = (0 : R)
  refine ite_eq_right fun ⟨hsum, hzero⟩ => ?_
  have : ∑ i : Fin n, μ i = 0 := Finset.sum_eq_zero fun i _ => hzero i (Finset.mem_univ i)
  omega

/-! ### 2. First Jacobi–Trudi Identity via Jacobi's complementary minor theorem -/

private theorem toeplitz_hsymm_mul_esymm (R : Type u) [CommRing R] (n N : ℕ) :
    let H : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) R) := Matrix.of fun p q =>
      if q.val ≤ p.val then MvPolynomial.hsymm (Fin n) R (p.val - q.val) else 0
    let E : Matrix (Fin N) (Fin N) (MvPolynomial (Fin n) R) := Matrix.of fun p q =>
      if q.val ≤ p.val then
        (-1 : MvPolynomial (Fin n) R) ^ (p.val - q.val) *
          MvPolynomial.esymm (Fin n) R (p.val - q.val)
      else 0
    H * E = 1 ∧ H.det = 1 := by
  intro H E
  refine ⟨?_, ?_⟩
  · apply Matrix.ext
    intro p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hqp : q.val ≤ p.val
    · by_cases hpq : p = q
      · subst hpq
        rw [ite_eq_left rfl, Finset.sum_eq_single p]
        · simp [H, E]
        · intro r _ hrp
          have hne : r.val ≠ p.val := fun h => hrp (Fin.ext h)
          simp only [H, E, Matrix.of_apply]
          split_ifs <;> first | omega | simp
        · intro h
          exact absurd (Finset.mem_univ p) h
      · have hlt : q.val < p.val := lt_of_le_of_ne hqp fun h => hpq (Fin.ext h.symm)
        have hfilt : ∑ r : Fin N, H p r * E r q =
            ∑ r ∈ Finset.univ.filter (fun r : Fin N => q.val ≤ r.val ∧ r.val ≤ p.val),
              H p r * E r q :=
          (Finset.sum_subset (Finset.filter_subset _ _) fun r _ hnot => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hnot
            simp only [H, E, Matrix.of_apply]
            rcases hnot with h1 | h2
            · rw [ite_eq_right (not_le.mpr h1), mul_zero]
            · rw [ite_eq_right (not_le.mpr h2), zero_mul]).symm
        rw [ite_eq_right hpq, hfilt,
          ← sum_alt_esymm_mul_hsymm R n (show 1 ≤ p.val - q.val by omega)]
        refine Finset.sum_bij (fun r _ => r.val - q.val)
          (fun r hr => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
          (fun r₁ h1 r₂ h2 heq => Fin.ext (by
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega))
          (fun t ht => ⟨⟨q.val + t, by have := Finset.mem_range.mp ht; have := p.isLt; omega⟩,
            Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by have := Finset.mem_range.mp ht; dsimp; omega⟩,
            by dsimp; omega⟩)
          (fun r hr => by
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
            simp only [H, E, Matrix.of_apply, h1, h2, ↓reduceIte]
            rw [show p.val - q.val - (r.val - q.val) = p.val - r.val by omega]
            ring)
    · rw [ite_eq_right (fun h => hqp (by rw [h]))]
      refine Finset.sum_eq_zero fun r _ => ?_
      simp only [H, E, Matrix.of_apply]
      split_ifs <;> first | omega | simp
  · have htri : H.transpose.BlockTriangular id := fun i j hij => by
      change j.val < i.val at hij
      simp only [H, Matrix.transpose_apply, Matrix.of_apply]
      exact ite_eq_right (by omega)
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => by simp [H]

private def mayaFun (lam : YoungDiagram) (ℓ : ℕ) {m : ℕ} (hm : lam.rowLen 0 ≤ m) :
    Fin (ℓ + m) → Fin (ℓ + m) := fun k =>
  if hk : k.val < ℓ then
    ⟨lam.rowLen (ℓ - 1 - k.val) + k.val, by
      have := (lam.rowLen_anti 0 (ℓ - 1 - k.val) (Nat.zero_le _)).trans hm
      omega⟩
  else
    ⟨k.val - lam.colLen (k.val - ℓ), by have := k.isLt; omega⟩

private theorem mayaFun_cross_iff {ℓ m : ℕ} (lam : YoungDiagram)
    (hℓ : lam.colLen 0 ≤ ℓ) (hm : lam.rowLen 0 ≤ m) {a b : Fin (ℓ + m)}
    (ha : a.val < ℓ) (hb : ℓ ≤ b.val) :
    (mayaFun lam ℓ hm b ≤ mayaFun lam ℓ hm a ↔ (ℓ - 1 - a.val, b.val - ℓ) ∈ lam) ∧
      mayaFun lam ℓ hm b ≠ mayaFun lam ℓ hm a := by
  have hfa : (mayaFun lam ℓ hm a).val = lam.rowLen (ℓ - 1 - a.val) + a.val := by
    simp [mayaFun, ha]
  have hfb : (mayaFun lam ℓ hm b).val = b.val - lam.colLen (b.val - ℓ) := by
    simp [mayaFun, not_lt.mpr hb]
  have hcb := (lam.colLen_anti 0 (b.val - ℓ) (Nat.zero_le _)).trans hℓ
  by_cases hmem : (ℓ - 1 - a.val, b.val - ℓ) ∈ lam
  · have hr := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hc := YoungDiagram.mem_iff_lt_colLen.mp hmem
    refine ⟨iff_of_true (by change (mayaFun lam ℓ hm b).val ≤ (mayaFun lam ℓ hm a).val; omega) hmem,
      fun h => by have := congrArg Fin.val h; omega⟩
  · have hr : ¬ (b.val - ℓ < lam.rowLen (ℓ - 1 - a.val)) :=
      fun h => hmem (YoungDiagram.mem_iff_lt_rowLen.mpr h)
    have hc : ¬ (ℓ - 1 - a.val < lam.colLen (b.val - ℓ)) :=
      fun h => hmem (YoungDiagram.mem_iff_lt_colLen.mpr h)
    refine ⟨iff_of_false
      (by change ¬ ((mayaFun lam ℓ hm b).val ≤ (mayaFun lam ℓ hm a).val); omega) hmem,
      fun h => by have := congrArg Fin.val h; omega⟩

private theorem mayaFun_mono_and_inj {ℓ m : ℕ} (lam : YoungDiagram)
    (hℓ : lam.colLen 0 ≤ ℓ) (hm : lam.rowLen 0 ≤ m) :
    (∀ {a b : Fin (ℓ + m)}, a < b → b.val < ℓ → mayaFun lam ℓ hm a < mayaFun lam ℓ hm b) ∧
    (∀ {a b : Fin (ℓ + m)}, a < b → ℓ ≤ a.val → mayaFun lam ℓ hm a < mayaFun lam ℓ hm b) ∧
    Function.Injective (mayaFun lam ℓ hm) := by
  have hmono_lt : ∀ {a b : Fin (ℓ + m)}, a < b → b.val < ℓ →
      mayaFun lam ℓ hm a < mayaFun lam ℓ hm b := by
    intro a b hab hb
    have ha : a.val < ℓ := lt_trans hab hb
    have hrl : lam.rowLen (ℓ - 1 - a.val) ≤ lam.rowLen (ℓ - 1 - b.val) :=
      lam.rowLen_anti _ _ (by have : a.val < b.val := hab; omega)
    change (mayaFun lam ℓ hm a).val < (mayaFun lam ℓ hm b).val
    simp only [mayaFun, ha, hb, ↓reduceDIte]
    have : a.val < b.val := hab
    omega
  have hmono_ge : ∀ {a b : Fin (ℓ + m)}, a < b → ℓ ≤ a.val →
      mayaFun lam ℓ hm a < mayaFun lam ℓ hm b := by
    intro a b hab ha
    have hb : ℓ ≤ b.val := le_trans ha hab.le
    have hcl : lam.colLen (b.val - ℓ) ≤ lam.colLen (a.val - ℓ) :=
      lam.colLen_anti _ _ (by have : a.val < b.val := hab; omega)
    have hca := (lam.colLen_anti 0 (a.val - ℓ) (Nat.zero_le _)).trans hℓ
    have hcb := (lam.colLen_anti 0 (b.val - ℓ) (Nat.zero_le _)).trans hℓ
    change (mayaFun lam ℓ hm a).val < (mayaFun lam ℓ hm b).val
    simp only [mayaFun, not_lt.mpr ha, not_lt.mpr hb, ↓reduceDIte]
    have : a.val < b.val := hab
    omega
  refine ⟨hmono_lt, hmono_ge, fun a b hab => ?_⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · by_cases hb : b.val < ℓ
    · exact absurd hab (hmono_lt hlt hb).ne
    · by_cases ha : a.val < ℓ
      · exact absurd hab.symm (mayaFun_cross_iff lam hℓ hm ha (not_lt.mp hb)).2
      · exact absurd hab (hmono_ge hlt (not_lt.mp ha)).ne
  · rfl
  · by_cases ha : a.val < ℓ
    · exact absurd hab.symm (hmono_lt hgt ha).ne
    · by_cases hb : b.val < ℓ
      · exact absurd hab (mayaFun_cross_iff lam hℓ hm hb (not_lt.mp ha)).2
      · exact absurd hab.symm (hmono_ge hgt (not_lt.mp hb)).ne

private theorem maya_perm_and_sign {ℓ m : ℕ} (lam : YoungDiagram)
    (hℓ : lam.colLen 0 ≤ ℓ) (hm : lam.rowLen 0 ≤ m) :
    ∃ p : Equiv.Perm (Fin (ℓ + m)),
      (∀ i : Fin ℓ, (p (Fin.castAdd m i)).val = lam.rowLen (ℓ - 1 - i.val) + i.val) ∧
      (∀ j : Fin m, (p (Fin.natAdd ℓ j)).val = ℓ + j.val - lam.colLen j.val) ∧
      Equiv.Perm.sign p = (-1 : ℤˣ) ^ (∑ j : Fin m, lam.colLen j.val) := by
  obtain ⟨hmono_lt, hmono_ge, hf_inj⟩ := mayaFun_mono_and_inj lam hℓ hm
  let p : Equiv.Perm (Fin (ℓ + m)) :=
    Equiv.ofBijective (mayaFun lam ℓ hm) (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨p, fun i => by simp [p, mayaFun, i.isLt],
    fun j => by simp [p, mayaFun, show ¬ (ℓ + j.val < ℓ) by omega], ?_⟩
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, Fin.prod_univ_add]
  have hright : ∏ j : Fin m, ∏ y ∈ Finset.Ioi (Fin.natAdd ℓ j),
      (if p (Fin.natAdd ℓ j) < p y then (1 : ℤˣ) else -1) = 1 :=
    Finset.prod_eq_one fun j _ => Finset.prod_eq_one fun y hy =>
      ite_eq_left_iff.mpr fun h =>
        absurd (hmono_ge (Finset.mem_Ioi.mp hy) (Nat.le_add_right ℓ j.val)) h
  have hrow (i : Fin ℓ) : (∏ y ∈ Finset.Ioi (Fin.castAdd m i),
      if p (Fin.castAdd m i) < p y then (1 : ℤˣ) else -1) =
      ∏ j : Fin m, if (ℓ - 1 - i.val, j.val) ∈ lam then (-1 : ℤˣ) else 1 := by
    rw [show Finset.Ioi (Fin.castAdd m i) = Finset.univ.filter (Fin.castAdd m i < ·)
        from Finset.ext fun _ => by simp, Finset.prod_filter, Fin.prod_univ_add]
    have hLL : ∏ i' : Fin ℓ, (if Fin.castAdd m i < Fin.castAdd m i' then
        if p (Fin.castAdd m i) < p (Fin.castAdd m i') then (1 : ℤˣ) else -1 else 1) = 1 :=
      Finset.prod_eq_one fun i' _ => by
        split_ifs with h₁ h₂ <;> first | rfl | exact absurd (hmono_lt h₁ i'.isLt) h₂
    rw [hLL, one_mul]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hlt : Fin.castAdd m i < Fin.natAdd ℓ j :=
      Fin.lt_def.mpr (i.isLt.trans_le (Nat.le_add_right ℓ j.val))
    have hcross := (mayaFun_cross_iff lam hℓ hm (a := Fin.castAdd m i) (b := Fin.natAdd ℓ j)
      i.isLt (Nat.le_add_right ℓ j.val)).1
    simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_sub_cancel_left] at hcross
    rw [ite_eq_left hlt]
    by_cases hmem : (ℓ - 1 - i.val, j.val) ∈ lam
    · rw [ite_eq_left hmem]
      exact ite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr (hcross.mpr hmem))
    · rw [ite_eq_right hmem]
      exact ite_eq_left_iff.mpr fun h => absurd (not_le.mp (mt hcross.mp hmem)) h
  rw [hright, mul_one, Finset.prod_congr rfl fun i _ => hrow i, Finset.prod_comm,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Equiv.prod_comp Fin.revPerm]
  have hcol_le : lam.colLen j.val ≤ ℓ := (lam.colLen_anti 0 j.val (Nat.zero_le _)).trans hℓ
  rw [Finset.prod_congr rfl
      (g := fun i : Fin ℓ => if i.val < lam.colLen j.val then (-1 : ℤˣ) else 1) fun i _ => by
        have hi := i.isLt
        simp only [Fin.revPerm_apply, Fin.val_rev, show ℓ - 1 - (ℓ - (i.val + 1)) = i.val by omega,
          YoungDiagram.mem_iff_lt_colLen],
    Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, mul_one]
  congr 1
  have hfilt : (Finset.univ.filter fun i : Fin ℓ => i.val < lam.colLen j.val) =
      Finset.univ.map (Fin.castLEEmb hcol_le) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.isLt⟩
  rw [hfilt, Finset.card_map, Finset.card_fin]

/-- **First Jacobi–Trudi Identity** over every `[CommRing R]`, stated on `YoungDiagram` and
Mathlib's `MvPolynomial.hsymm`. -/
theorem schurPoly_eq_det_hsymm (R : Type u) [CommRing R] (n ℓ : ℕ)
    (lam : YoungDiagram) (hℓ : lam.colLen 0 ≤ ℓ) :
    schurPoly R n lam =
      Matrix.det (Matrix.of fun i j : Fin ℓ =>
        if i.val ≤ lam.rowLen i.val + j.val then
          MvPolynomial.hsymm (Fin n) R (lam.rowLen i.val + j.val - i.val)
        else 0) := by
  let m : ℕ := lam.rowLen 0
  let H : Matrix (Fin (ℓ + m)) (Fin (ℓ + m)) (MvPolynomial (Fin n) R) := Matrix.of fun p q =>
    if q.val ≤ p.val then MvPolynomial.hsymm (Fin n) R (p.val - q.val) else 0
  let E : Matrix (Fin (ℓ + m)) (Fin (ℓ + m)) (MvPolynomial (Fin n) R) := Matrix.of fun p q =>
    if q.val ≤ p.val then
      (-1 : MvPolynomial (Fin n) R) ^ (p.val - q.val) * MvPolynomial.esymm (Fin n) R (p.val - q.val)
    else 0
  have ⟨hHE, hHdet⟩ := toeplitz_hsymm_mul_esymm R n (ℓ + m)
  have hEdet : E.det = 1 := by
    simpa only [Matrix.det_mul, hHdet, one_mul, Matrix.det_one] using congrArg Matrix.det hHE
  obtain ⟨p, hp_row, hp_col, hp_sign⟩ := maya_perm_and_sign lam hℓ le_rfl
  have hcomp := Cslib.ForMathlib.Matrix.det_submatrix_mul_eq_smul_compl
    (finSumFinEquiv.trans p) finSumFinEquiv (d := (1 : MvPolynomial (Fin n) R))
    (by rwa [one_smul])
  have hperm : finSumFinEquiv.symm.trans (finSumFinEquiv.trans p) = p :=
    Equiv.ext fun x => by simp
  rw [hEdet, mul_one, one_pow, mul_one, hperm, hp_sign, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one] at hcomp
  have hH_block : (H.submatrix ((finSumFinEquiv.trans p) ∘ Sum.inl)
      (finSumFinEquiv ∘ Sum.inl)).det =
      Matrix.det (Matrix.of fun i j : Fin ℓ =>
        if i.val ≤ lam.rowLen i.val + j.val then
          MvPolynomial.hsymm (Fin n) R (lam.rowLen i.val + j.val - i.val)
        else 0) := by
    rw [← Matrix.det_submatrix_equiv_self (Fin.revPerm (n := ℓ))]
    congr 1
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Function.comp_apply, Equiv.trans_apply,
      finSumFinEquiv_apply_left, Fin.revPerm_apply, Matrix.of_apply, H, Fin.val_castAdd]
    rw [hp_row i.rev]
    simp only [Fin.val_rev]
    have hi := i.isLt
    have hj := j.isLt
    rw [show ℓ - 1 - (ℓ - (i.val + 1)) = i.val by omega]
    have hiff : ℓ - (j.val + 1) ≤ lam.rowLen i.val + (ℓ - (i.val + 1)) ↔
        i.val ≤ lam.rowLen i.val + j.val := by omega
    by_cases hc : i.val ≤ lam.rowLen i.val + j.val
    · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
      exact congrArg (MvPolynomial.hsymm (Fin n) R) (by omega)
    · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
  have hneg_sub : ∀ {a b : ℕ}, b ≤ a →
      (-1 : MvPolynomial (Fin n) R) ^ a * (-1) ^ b = (-1) ^ (a - b) := fun {a b} hba => by
    rw [← pow_add, show a + b = (a - b) + 2 * b by omega, pow_add, pow_mul, neg_one_sq, one_pow,
      mul_one]
  have hE_block : (E.submatrix (finSumFinEquiv ∘ Sum.inr)
      ((finSumFinEquiv.trans p) ∘ Sum.inr)).det =
      (-1 : MvPolynomial (Fin n) R) ^ (∑ j : Fin m, lam.colLen j.val) * schurPoly R n lam := by
    let D₁ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) R) :=
      Matrix.diagonal fun i => (-1 : MvPolynomial (Fin n) R) ^ (ℓ + i.val)
    let D₂ : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) R) :=
      Matrix.diagonal fun j => (-1 : MvPolynomial (Fin n) R) ^ (ℓ + j.val - lam.colLen j.val)
    let E_jt : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) R) := Matrix.of fun i j =>
      if i.val ≤ lam.colLen i.val + j.val then
        MvPolynomial.esymm (Fin n) R (lam.colLen i.val + j.val - i.val)
      else 0
    have hfact : E.submatrix (finSumFinEquiv ∘ Sum.inr) ((finSumFinEquiv.trans p) ∘ Sum.inr) =
        D₁ * E_jt.transpose * D₂ := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply,
        Function.comp_apply, Equiv.trans_apply, finSumFinEquiv_apply_right, Matrix.of_apply,
        Matrix.transpose_apply, D₁, D₂, E, E_jt, Fin.val_natAdd]
      rw [hp_col j]
      have hc := (lam.colLen_anti 0 j.val (Nat.zero_le _)).trans hℓ
      have hiff : ℓ + j.val - lam.colLen j.val ≤ ℓ + i.val ↔
          j.val ≤ lam.colLen j.val + i.val := by omega
      by_cases h : j.val ≤ lam.colLen j.val + i.val
      · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, ← hneg_sub (hiff.mpr h),
          show ℓ + i.val - (ℓ + j.val - lam.colLen j.val) = lam.colLen j.val + i.val - j.val by
            omega]
        ring
      · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, mul_zero, zero_mul]
    rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
      Matrix.det_transpose, ← schurPoly_eq_det_esymm R n m lam le_rfl]
    have hsign_prod : (∏ i : Fin m, (-1 : MvPolynomial (Fin n) R) ^ (ℓ + i.val)) *
        (∏ j : Fin m, (-1 : MvPolynomial (Fin n) R) ^ (ℓ + j.val - lam.colLen j.val)) =
        (-1 : MvPolynomial (Fin n) R) ^ (∑ j : Fin m, lam.colLen j.val) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hc := (lam.colLen_anti 0 j.val (Nat.zero_le _)).trans hℓ
      exact (hneg_sub (by omega)).trans (congrArg _ (by omega))
    rw [mul_right_comm, hsign_prod]
  rw [hH_block, hE_block, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
    one_mul] at hcomp
  exact hcomp.symm

/-! ### 3. Single-row/column Schur specializations & Cauchy bialternant identity -/

/-- Single-row (`s_{(d)} = h_d`) and single-column (`s_{(1^d)} = e_d`) Schur specializations. -/
theorem schurPoly_singleRow_and_singleCol (R : Type u) [CommRing R] (n d : ℕ) :
    schurPoly R n (ofAntitone (fun (_ _ : Fin 1) _ => le_rfl : Antitone fun _ : Fin 1 => d)) =
      MvPolynomial.hsymm (Fin n) R d ∧
    schurPoly R n (ofAntitone (fun (_ _ : Fin d) _ => le_rfl : Antitone fun _ : Fin d => 1)) =
      MvPolynomial.esymm (Fin n) R d := by
  let hrow : Antitone (fun _ : Fin 1 => d) := fun _ _ _ => le_rfl
  let hcol : Antitone (fun _ : Fin d => 1) := fun _ _ _ => le_rfl
  constructor
  · have h1 := schurPoly_eq_det_hsymm R n 1 (ofAntitone hrow) (colLen_ofAntitone_le hrow)
    rw [h1, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      rowLen_ofAntitone hrow ⟨0, Nat.zero_lt_one⟩]
  · have hm : (ofAntitone hcol).rowLen 0 ≤ 1 := by
      cases d with
      | zero =>
        rw [rowLen_ofAntitone_of_ge hcol le_rfl]
        exact Nat.zero_le 1
      | succ d' => rw [rowLen_ofAntitone hcol ⟨0, Nat.succ_pos d'⟩]
    have h2 := schurPoly_eq_det_esymm R n 1 (ofAntitone hcol) hm
    rw [h2, Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, add_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero,
      colLen_ofAntitone_eq hcol 0, Nat.zero_lt_one, Finset.filter_true, Finset.card_fin]

private noncomputable def elemSymOmit (R : Type u) [CommRing R] (n : ℕ) (j : Fin n) (r : ℕ) :
    MvPolynomial (Fin n) R :=
  ∑ S ∈ (Finset.univ.erase j).powersetCard r, ∏ i ∈ S, MvPolynomial.X i

private theorem sum_alt_elemSymOmit_mul_hsymm (R : Type u) [CommRing R] {n : ℕ}
    (j : Fin n) (M : ℕ) :
    ∑ r ∈ Finset.range n,
      (-1 : MvPolynomial (Fin n) R) ^ r * elemSymOmit R n j r *
        (if r ≤ M then MvPolynomial.hsymm (Fin n) R (M - r) else 0) =
      (MvPolynomial.X j : MvPolynomial (Fin n) R) ^ M := by
  ext μ
  have hcard : (Finset.univ.erase j).card < n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    have := j.isLt
    omega
  simp_rw [elemSymOmit]
  rw [coeff_sum_alt_powersetCard_mul_hsymm R (Finset.univ.erase j) M n
    (Or.inl hcard) μ, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
  have hiff : (∑ i : Fin n, μ i = M ∧ ∀ i ∈ Finset.univ.erase j, μ i = 0) ↔
      Finsupp.single j M = μ := by
    constructor
    · rintro ⟨hsum, hzero⟩
      ext i
      by_cases hij : i = j
      · subst hij
        rw [Finsupp.single_eq_same]
        have hsp := Finset.add_sum_erase Finset.univ (fun k => μ k) (Finset.mem_univ i)
        rw [Finset.sum_eq_zero fun k hk => hzero k hk, add_zero] at hsp
        omega
      · simp only [Finsupp.single_apply, hij, ↓reduceIte]
        exact (hzero i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)).symm
    · rintro rfl
      refine ⟨by simp, fun i hi => ?_⟩
      simp [Ne.symm (Finset.mem_erase.mp hi).1]
  by_cases h : Finsupp.single j M = μ
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h.symm]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right (Ne.symm h)]

/-- **Cauchy's Bialternant Identity** over every `[CommRing R]` on `YoungDiagram`. -/
theorem det_alternant_eq_schurPoly_mul_det_vandermonde (R : Type u) [CommRing R] {n : ℕ}
    (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n) :
    Matrix.det (Matrix.of fun i j : Fin n =>
        (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (lam.rowLen j.val + (n - 1 - j.val))) =
      schurPoly R n lam *
        Matrix.det (Matrix.of fun i j : Fin n =>
          (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (n - 1 - j.val)) := by
  let U : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) := Matrix.of fun k j =>
    (-1 : MvPolynomial (Fin n) R) ^ (n - 1 - k.val) * elemSymOmit R n j (n - 1 - k.val)
  let H (μ : Fin n → ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) := Matrix.of fun i k =>
    if i.val ≤ μ i + k.val then MvPolynomial.hsymm (Fin n) R (μ i + k.val - i.val) else 0
  let A (μ : Fin n → ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R) := Matrix.of fun i j =>
    (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (μ j + (n - 1 - j.val))
  have hmul : ∀ μ : Fin n → ℕ, H μ * U = (A μ).transpose := by
    intro μ
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.transpose_apply]
    simp only [H, U, A, Matrix.of_apply]
    set M := μ i + (n - 1 - i.val)
    rw [← sum_alt_elemSymOmit_mul_hsymm R j M]
    refine Finset.sum_bij (fun k _ => n - 1 - k.val)
      (fun k _ => Finset.mem_range.mpr (by have := k.isLt; omega))
      (fun k₁ _ k₂ _ h => Fin.ext (by have := k₁.isLt; have := k₂.isLt; omega))
      (fun r hr => ⟨⟨n - 1 - r, by have := Finset.mem_range.mp hr; omega⟩,
        Finset.mem_univ _, by have := Finset.mem_range.mp hr; dsimp; omega⟩)
      (fun k _ => ?_)
    have hk := k.isLt
    have hi := i.isLt
    have hiff : i.val ≤ μ i + k.val ↔ n - 1 - k.val ≤ M := by
      dsimp [M]
      omega
    by_cases hc : i.val ≤ μ i + k.val
    · have hc' : n - 1 - k.val ≤ M := hiff.mp hc
      have hsub : μ i + k.val - i.val = M - (n - 1 - k.val) := by
        dsimp [M]
        omega
      simp only [hc, hc', ↓reduceIte, hsub]
      ring
    · have hc' : ¬ (n - 1 - k.val ≤ M) := fun h => hc (hiff.mpr h)
      simp only [hc, hc', ↓reduceIte, zero_mul, mul_zero]
  have hH0_det : Matrix.det (H fun _ => 0) = 1 := by
    have htri : (H fun _ => 0).BlockTriangular id := fun i k hik => by
      change k.val < i.val at hik
      simp only [H, Matrix.of_apply, zero_add]
      exact ite_eq_right (by omega)
    rw [Matrix.det_of_isUpperTriangular htri]
    refine Finset.prod_eq_one fun i _ => by simp [H]
  have hdet_A : Matrix.det (A fun i => lam.rowLen i.val) = schurPoly R n lam * Matrix.det U := by
    rw [← Matrix.det_transpose, ← hmul (fun i => lam.rowLen i.val), Matrix.det_mul,
      ← schurPoly_eq_det_hsymm R n n lam hn]
  have hU_eq : Matrix.det U = Matrix.det (A fun _ => 0) := by
    calc Matrix.det U = Matrix.det (H fun _ => 0) * Matrix.det U := by rw [hH0_det, one_mul]
      _ = Matrix.det ((H fun _ => 0) * U) := (Matrix.det_mul _ _).symm
      _ = Matrix.det (A fun _ => 0) := by rw [hmul, Matrix.det_transpose]
  have hA0 : A (fun _ => 0) = Matrix.of fun i j : Fin n =>
      (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (n - 1 - j.val) := by
    ext i j
    simp [A]
  rw [hdet_A, hU_eq, hA0]

/-! ### 4. Weyl's `GL_n` dimension formula -/

private theorem prod_X_pow_sub_eq_linFac_mul {n : ℕ} (e : Fin n → ℕ)
    (he : ∀ s : Fin n, ∀ t ∈ Finset.Ioi s, e t ≤ e s) :
    (∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
        ((Polynomial.X : Polynomial ℚ) ^ e t - (Polynomial.X : Polynomial ℚ) ^ e s)) =
      (∏ s : Fin n, ∏ _t ∈ Finset.Ioi s, (-((Polynomial.X : Polynomial ℚ) - 1))) *
        ∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
          ((Polynomial.X : Polynomial ℚ) ^ e t *
            ∑ u ∈ Finset.range (e s - e t), (Polynomial.X : Polynomial ℚ) ^ u) := by
  have hgeom : ∀ (a b : ℕ), a ≤ b →
      (Polynomial.X : Polynomial ℚ) ^ a - (Polynomial.X : Polynomial ℚ) ^ b =
        (-((Polynomial.X : Polynomial ℚ) - 1)) *
          ((Polynomial.X : Polynomial ℚ) ^ a *
            ∑ u ∈ Finset.range (b - a), (Polynomial.X : Polynomial ℚ) ^ u) := fun a b hab => by
    calc (Polynomial.X : Polynomial ℚ) ^ a - (Polynomial.X : Polynomial ℚ) ^ b
        = -((Polynomial.X : Polynomial ℚ) ^ a * ((Polynomial.X : Polynomial ℚ) ^ (b - a) - 1)) := by
            rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hab]
            ring
      _ = -((Polynomial.X : Polynomial ℚ) ^ a * (((Polynomial.X : Polynomial ℚ) - 1) *
            ∑ u ∈ Finset.range (b - a), (Polynomial.X : Polynomial ℚ) ^ u)) := by
            rw [mul_geom_sum]
      _ = (-((Polynomial.X : Polynomial ℚ) - 1)) *
            ((Polynomial.X : Polynomial ℚ) ^ a *
              ∑ u ∈ Finset.range (b - a), (Polynomial.X : Polynomial ℚ) ^ u) := by ring
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t ht => hgeom (e t) (e s) (he s t ht)

/-- **Weyl's `GL_n` Dimension Formula** (exact cleared-denominator `ℕ` identity on
`boundedSSYTFinset lam n`). -/
theorem card_boundedSSYTFinset_mul_prod_diff {n : ℕ}
    (lam : YoungDiagram) (hn : lam.colLen 0 ≤ n) :
    (boundedSSYTFinset lam n).card *
        (∏ s : Fin n, ∏ t ∈ Finset.Ioi s, (t.val - s.val)) =
      ∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
        ((lam.rowLen s.val + (n - 1 - s.val)) - (lam.rowLen t.val + (n - 1 - t.val))) := by
  let ev : MvPolynomial (Fin n) (Polynomial ℚ) →+* Polynomial ℚ :=
    MvPolynomial.eval fun i : Fin n => (Polynomial.X : Polynomial ℚ) ^ i.val
  have hbialt := congrArg ev
    (det_alternant_eq_schurPoly_mul_det_vandermonde (Polynomial ℚ) lam hn)
  rw [map_mul, RingHom.map_det, RingHom.map_det] at hbialt
  let μ : Fin n → ℕ := fun j => lam.rowLen j.val + (n - 1 - j.val)
  let δ : Fin n → ℕ := fun j => n - 1 - j.val
  have hvand : ∀ (e : Fin n → ℕ),
      Matrix.det (ev.mapMatrix (Matrix.of fun i j : Fin n =>
          (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial ℚ)) ^ e j)) =
        ∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
          ((Polynomial.X : Polynomial ℚ) ^ e t - (Polynomial.X : Polynomial ℚ) ^ e s) := by
    intro e
    have hmat : ev.mapMatrix (Matrix.of fun i j : Fin n =>
          (MvPolynomial.X i : MvPolynomial (Fin n) (Polynomial ℚ)) ^ e j) =
        (Matrix.vandermonde fun j : Fin n => (Polynomial.X : Polynomial ℚ) ^ e j).transpose := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
        Matrix.vandermonde_apply, map_pow, ev, MvPolynomial.eval_X, ← pow_mul, mul_comm]
    rw [hmat, Matrix.det_transpose, Matrix.det_vandermonde]
  have hμ_dec : ∀ (s : Fin n), ∀ t ∈ Finset.Ioi s, μ t ≤ μ s := fun s t ht => by
    have hlt : s < t := Finset.mem_Ioi.mp ht
    have hlam_le := lam.rowLen_anti _ _ hlt.le
    have := s.isLt
    have := t.isLt
    have : s.val < t.val := hlt
    dsimp only [μ]
    omega
  have hδ_dec : ∀ (s : Fin n), ∀ t ∈ Finset.Ioi s, δ t ≤ δ s := fun s t ht => by
    have hlt : s < t := Finset.mem_Ioi.mp ht
    have := s.isLt
    have := t.isLt
    have : s.val < t.val := hlt
    dsimp only [δ]
    omega
  rw [hvand μ, hvand δ, prod_X_pow_sub_eq_linFac_mul μ hμ_dec,
    prod_X_pow_sub_eq_linFac_mul δ hδ_dec] at hbialt
  have hlin_ne :
      (∏ s : Fin n, ∏ _t ∈ Finset.Ioi s, (-((Polynomial.X : Polynomial ℚ) - 1))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun s _ => Finset.prod_ne_zero_iff.mpr fun _ _ h0 => ?_
    have hval := congrArg (Polynomial.eval 0) h0
    simp at hval
  have hcancel : (∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
        ((Polynomial.X : Polynomial ℚ) ^ μ t *
          ∑ u ∈ Finset.range (μ s - μ t), (Polynomial.X : Polynomial ℚ) ^ u)) =
      ev (schurPoly (Polynomial ℚ) n lam) *
        ∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
          ((Polynomial.X : Polynomial ℚ) ^ δ t *
            ∑ u ∈ Finset.range (δ s - δ t), (Polynomial.X : Polynomial ℚ) ^ u) :=
    mul_left_cancel₀ hlin_ne (by rw [hbialt]; ring)
  let ev1 : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (1 : ℚ)
  have hev1 := congrArg ev1 hcancel
  have hschur1 : ev1 (ev (schurPoly (Polynomial ℚ) n lam)) =
      ((boundedSSYTFinset lam n).card : ℚ) := by
    rw [schurPoly_eq_sum_monomial, map_sum, map_sum]
    simp [ev, ev1, MvPolynomial.eval_monomial, card_boundedSSYTFinset_eq_card_finSSYT]
  have hprod1 : ∀ (e : Fin n → ℕ),
      ev1 (∏ s : Fin n, ∏ t ∈ Finset.Ioi s,
        ((Polynomial.X : Polynomial ℚ) ^ e t *
          ∑ u ∈ Finset.range (e s - e t), (Polynomial.X : Polynomial ℚ) ^ u)) =
        ((∏ s : Fin n, ∏ t ∈ Finset.Ioi s, (e s - e t) : ℕ) : ℚ) := fun e => by
    rw [map_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [map_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun t _ => by
      rw [map_mul, map_pow, map_sum]
      simp [ev1]
  rw [map_mul, hschur1, hprod1 μ, hprod1 δ] at hev1
  have hδ_prod : (∏ s : Fin n, ∏ t ∈ Finset.Ioi s, (δ s - δ t)) =
      ∏ s : Fin n, ∏ t ∈ Finset.Ioi s, (t.val - s.val) :=
    Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun t ht => by
      have hlt : s < t := Finset.mem_Ioi.mp ht
      have : s.val < t.val := hlt
      have := s.isLt
      have := t.isLt
      dsimp only [δ]
      omega
  rw [hδ_prod, ← Nat.cast_mul] at hev1
  exact (Nat.cast_injective (R := ℚ) hev1).symm

end Cslib.Combinatorics.LGV
