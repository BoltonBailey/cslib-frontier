/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate (Mathlib, polynomial approximation)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.SignLabelPolynomial
public import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1
public import Mathlib.Data.Nat.Size
import CslibFrontier.Foundations.Algebra.Polynomial.DyadicSignProductBounds
import CslibFrontier.Tactic.NatDegree

/-!
# Uniform size bounds for integer sign labels

The degree and coefficient norm of the label depend only on the width and
the degree and coefficient norm budgets of the individual tests. Each
denominator and each cleared error term inherits the bounds on the two
compositions of the sign product.

Adapted from `ClearedSignTestBounds`, `RootLabelPolynomialBounds`, and
`FingerprintLabelBounds` in lean-canny at commit `970f28a5ecefc1327402ade16c068aa4b1b2c183`.
-/

public section

namespace Polynomial

open Finset

private theorem coeffNorm1_sq_le_two_pow {q : ℤ[X]} {k : ℕ} (hq : q.coeffNorm1 ≤ 2 ^ k) :
    (q ^ 2).coeffNorm1 ≤ 2 ^ (2 * k) :=
  (coeffNorm1_pow_le q 2).trans
    ((Nat.pow_le_pow_left hq 2).trans_eq (by rw [← pow_mul, Nat.mul_comm]))

private theorem coeffNorm1_add_le_two_pow {p q : ℤ[X]} {a b k : ℕ}
    (hp : p.coeffNorm1 ≤ 2 ^ a) (hq : q.coeffNorm1 ≤ 2 ^ b) (ha : a ≤ k) (hb : b ≤ k) :
    (p + q).coeffNorm1 ≤ 2 ^ (k + 1) :=
  (coeffNorm1_add_le p q).trans <| (Nat.add_le_add (hp.trans (Nat.pow_le_pow_right (by decide) ha))
    (hq.trans (Nat.pow_le_pow_right (by decide) hb))).trans_eq (by rw [pow_succ, Nat.mul_two])

private theorem coeffNorm1_sub_le_two_pow {p q : ℤ[X]} {a b k : ℕ}
    (hp : p.coeffNorm1 ≤ 2 ^ a) (hq : q.coeffNorm1 ≤ 2 ^ b) (ha : a ≤ k) (hb : b ≤ k) :
    (p - q).coeffNorm1 ≤ 2 ^ (k + 1) :=
  sub_eq_add_neg p q ▸ coeffNorm1_add_le_two_pow hp (by rwa [coeffNorm1_neg]) ha hb

private theorem prod_bounds {k K H : ℕ} (f : Fin k → ℤ[X])
    (hf : ∀ i, (f i).natDegree ≤ K ∧ (f i).coeffNorm1 ≤ 2 ^ H) :
    (∏ i, f i).natDegree ≤ k * K ∧ (∏ i, f i).coeffNorm1 ≤ 2 ^ (k * H) := by
  have hdeg (i) := (hf i).1
  exact ⟨by nat_degree, (coeffNorm1_prod_le univ f).trans <|
    (prod_le_prod fun i _ => (hf i).2).trans_eq
      (by rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm])⟩

private theorem mul_prod_erase_bounds {k K H : ℕ} (i : Fin k) (q : ℤ[X]) (d : Fin k → ℤ[X])
    (hq : q.natDegree ≤ K ∧ q.coeffNorm1 ≤ 2 ^ H)
    (hd : ∀ j, (d j).natDegree ≤ K ∧ (d j).coeffNorm1 ≤ 2 ^ H) :
    (q * ∏ j ∈ univ.erase i, d j).natDegree ≤ k * K ∧
      (q * ∏ j ∈ univ.erase i, d j).coeffNorm1 ≤ 2 ^ (k * H) := by
  simpa only [prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase] using
    prod_bounds (Function.update d i q) fun j => by
      rcases eq_or_ne j i with rfl | h
      · simpa only [Function.update_self] using hq
      · simpa only [Function.update_of_ne h] using hd j

private theorem sq_sub_four_mul_bounds {P Q : ℤ[X]} {D a c : ℕ}
    (hPD : P.natDegree ≤ D) (hQD : Q.natDegree ≤ 2 * D)
    (hPN : P.coeffNorm1 ≤ 2 ^ a) (hQN : Q.coeffNorm1 ≤ 2 ^ c) (hac : 2 * a ≤ c + 2) :
    (P ^ 2 - C (4 : ℤ) * Q).natDegree ≤ 2 * D ∧
      (P ^ 2 - C (4 : ℤ) * Q).coeffNorm1 ≤ 2 ^ (c + 3) :=
  ⟨by nat_degree, coeffNorm1_sub_le_two_pow (coeffNorm1_sq_le_two_pow hPN)
    ((coeffNorm1_C_mul_le 4 Q).trans <| (Nat.mul_le_mul_left 4 hQN).trans_eq
      (by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add, Nat.add_comm 2])) hac le_rfl⟩

private theorem dyadicSignProduct_family_bounds {k D b : ℕ} (B s : ℕ) (g : Fin k → ℤ[X])
    (hD : ∀ i, (g i).natDegree ≤ D) (hb : ∀ i, (g i).coeffNorm1 ≤ 2 ^ b) :
    let p := dyadicSignProduct B s
    let d (i : Fin k) := p.comp (g i) + p.comp (-g i)
    let n := 2 * s * (2 * B + 1)
    let K := n * D
    let H := n * (2 * B + 1 + b)
    (∀ i, ((d i).natDegree ≤ K ∧ (d i).coeffNorm1 ≤ 2 ^ (H + 1)) ∧
      ((p.comp (g i) - p.comp (-g i)).natDegree ≤ K ∧
        (p.comp (g i) - p.comp (-g i)).coeffNorm1 ≤ 2 ^ (H + 1))) ∧
    ((∏ i, d i).natDegree ≤ k * K ∧ (∏ i, d i).coeffNorm1 ≤ 2 ^ (k * (H + 1))) := by
  intro p d n K H
  have hF (i : Fin k) : ((d i).natDegree ≤ K ∧ (d i).coeffNorm1 ≤ 2 ^ (H + 1)) ∧
      ((p.comp (g i) - p.comp (-g i)).natDegree ≤ K ∧
        (p.comp (g i) - p.comp (-g i)).coeffNorm1 ≤ 2 ^ (H + 1)) := by
    have ⟨hpD, hpN⟩ := dyadicSignProduct_comp_bounds B s (g i) (hD i) (hb i)
    have ⟨hnD, hnN⟩ := dyadicSignProduct_comp_bounds B s (-g i) (D := D) (b := b)
      (by simpa only [natDegree_neg] using hD i) (by simpa only [coeffNorm1_neg] using hb i)
    exact ⟨⟨by nat_degree, coeffNorm1_add_le_two_pow hpN hnN le_rfl le_rfl⟩,
      ⟨by nat_degree, coeffNorm1_sub_le_two_pow hpN hnN le_rfl le_rfl⟩⟩
  exact ⟨hF, prod_bounds d fun i => (hF i).1⟩

/-- A degree bound for the integer label of `m` tests of degree at most `D`. -/
@[expose] def signLabelDegreeBound (m B D : ℕ) : ℕ :=
  2 * ((m + 1) * ((2 * (m + 1) * (2 * B + 1)) * D))

/-- A base-two coefficient norm exponent for the integer label of `m` tests
whose individual norms are at most `2 ^ b`. -/
@[expose] def signLabelNormExponent (m B b : ℕ) : ℕ :=
  m.size + 2 * ((m + 1) * ((2 * (m + 1) * (2 * B + 1)) * (2 * B + 1 + b) + 2)) + 3

/-- The degree and coefficient budgets hold uniformly for every target sign assignment. -/
theorem signLabelPolynomial_bounds {m : ℕ} (B : ℕ) (g : Fin m → ℤ[X])
    (target : Fin m → SignType) {D b : ℕ}
    (hD : ∀ i, (g i).natDegree ≤ D) (hb : ∀ i, (g i).coeffNorm1 ≤ 2 ^ b) :
    (signLabelPolynomial B g target).natDegree ≤ signLabelDegreeBound m B D ∧
      (signLabelPolynomial B g target).coeffNorm1 ≤ 2 ^ signLabelNormExponent m B b := by
  let K := 2 * (m + 1) * (2 * B + 1) * D
  let H := 2 * (m + 1) * (2 * B + 1) * (2 * B + 1 + b)
  let p := dyadicSignProduct B (m + 1)
  let d (i : Fin m) := p.comp (g i) + p.comp (-g i)
  let e (i : Fin m) :=
    (p.comp (g i) - p.comp (-g i) - C (target i : ℤ) * d i) * ∏ j ∈ univ.erase i, d j
  obtain ⟨hF, hP⟩ := dyadicSignProduct_family_bounds B (m + 1) g hD hb
  have hDev (i : Fin m) :
      (p.comp (g i) - p.comp (-g i) - C (target i : ℤ) * d i).natDegree ≤ K ∧
        (p.comp (g i) - p.comp (-g i) - C (target i : ℤ) * d i).coeffNorm1 ≤ 2 ^ (H + 2) :=
    have ⟨⟨hdD, hdN⟩, ⟨hsD, hsN⟩⟩ := hF i
    ⟨by nat_degree, coeffNorm1_sub_le_two_pow hsN ((coeffNorm1_C_mul_le _ _).trans <|
      (Nat.mul_le_mul (by cases target i <;> decide) hdN).trans_eq (Nat.one_mul _)) le_rfl le_rfl⟩
  have hE (i : Fin m) := mul_prod_erase_bounds i _ d (hDev i) fun j =>
    ⟨(hF j).1.1, (hF j).1.2.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))⟩
  have (i : Fin m) : (e i).natDegree ≤ (m + 1) * K :=
    (hE i).1.trans (Nat.mul_le_mul_right K (Nat.le_succ m))
  have hSnorm : (∑ i, (e i) ^ 2).coeffNorm1 ≤ 2 ^ (m.size + 2 * ((m + 1) * (H + 2))) :=
    (coeffNorm1_sum_le _ _).trans <| (sum_le_sum fun i _ =>
      (coeffNorm1_sq_le_two_pow (hE i).2).trans <| Nat.pow_le_pow_right (by decide) <|
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_add_right m 1))).trans <| by
      simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, pow_add] using
        Nat.mul_le_mul_right _ m.lt_size_self.le
  have hmL : m * (H + 1) ≤ (m + 1) * (H + 2) := Nat.mul_le_mul (Nat.le_succ m) (Nat.le_succ _)
  change ((∏ i, d i) ^ 2 - C 4 * ∑ i, (e i) ^ 2).natDegree ≤ 2 * ((m + 1) * K) ∧
    ((∏ i, d i) ^ 2 - C 4 * ∑ i, (e i) ^ 2).coeffNorm1 ≤
      2 ^ (m.size + 2 * ((m + 1) * (H + 2)) + 3)
  exact sq_sub_four_mul_bounds (a := m * (H + 1))
    (hP.1.trans (Nat.mul_le_mul_right K (Nat.le_succ m))) (by nat_degree) hP.2 hSnorm (by omega)

/-- A degree bound for a weighted fingerprint label with `m` weighted tests and one
qualifying test of degree at most `D`, using a total weight budget `M`. -/
@[expose] def fingerprintLabelDegreeBound (m B M D : ℕ) : ℕ :=
  2 * ((m + 1) * ((2 * (M + 1) * (2 * B + 1)) * D))

/-- A base-two coefficient norm exponent for a weighted fingerprint label with
`m` weighted tests and one qualifying test of norm at most `2 ^ b`, when the
total weight and the absolute value of the target are at most `M`. -/
@[expose] def fingerprintLabelNormExponent (m B M b : ℕ) : ℕ :=
  2 * (M.size + (m + 1) * ((2 * (M + 1) * (2 * B + 1)) * (2 * B + 1 + b) + 1) + 1) + 4

/-- Uniform degree and coefficient-norm bounds for the denominator-cleared fingerprint label. -/
theorem fingerprintLabelPolynomial_bounds {m : ℕ} (B M : ℕ) (g : Fin (m + 1) → ℤ[X])
    (w : Fin m → ℕ) (target : ℤ) {D b : ℕ}
    (hD : ∀ i, (g i).natDegree ≤ D) (hb : ∀ i, (g i).coeffNorm1 ≤ 2 ^ b)
    (hw : ∑ i, w i ≤ M) (ht : target.natAbs ≤ M) :
    (fingerprintLabelPolynomial B M g w target).natDegree ≤ fingerprintLabelDegreeBound m B M D ∧
      (fingerprintLabelPolynomial B M g w target).coeffNorm1 ≤
        2 ^ fingerprintLabelNormExponent m B M b := by
  let K := 2 * (M + 1) * (2 * B + 1) * D
  let L := (m + 1) * (2 * (M + 1) * (2 * B + 1) * (2 * B + 1 + b) + 1)
  let U := M.size + L + 1
  let p := dyadicSignProduct B (M + 1)
  let d (i : Fin (m + 1)) := p.comp (g i) + p.comp (-g i)
  let P := ∏ i, d i
  let T (i : Fin (m + 1)) := (p.comp (g i) - p.comp (-g i)) * ∏ j ∈ univ.erase i, d j
  let Q := ((∑ i, C (w i : ℤ) * T i.succ) - C target * P) ^ 2 + (T 0 - P) ^ 2
  obtain ⟨hF, hP⟩ := dyadicSignProduct_family_bounds B (M + 1) g hD hb
  have hT (i : Fin (m + 1)) := mul_prod_erase_bounds i _ d (hF i).2 fun j => (hF j).1
  have : P.natDegree ≤ (m + 1) * K := hP.1
  have (i : Fin (m + 1)) : (T i).natDegree ≤ (m + 1) * K := (hT i).1
  have : (∑ i : Fin m, C (w i : ℤ) * T i.succ).natDegree ≤ (m + 1) * K := by nat_degree
  have hS : (∑ i : Fin m, C (w i : ℤ) * T i.succ).coeffNorm1 ≤ 2 ^ (M.size + L) :=
    (coeffNorm1_sum_le _ _).trans <| (sum_le_sum fun i _ => (coeffNorm1_C_mul_le _ _).trans <| by
      simpa only [Int.natAbs_natCast] using Nat.mul_le_mul_left (w i) (hT i.succ).2).trans <|
    (sum_mul _ _ _).symm.trans_le <|
      (Nat.mul_le_mul_right _ (hw.trans M.lt_size_self.le)).trans_eq (pow_add 2 _ _).symm
  have hQ : Q.coeffNorm1 ≤ 2 ^ (2 * U + 1) := coeffNorm1_add_le_two_pow
    (coeffNorm1_sq_le_two_pow <| coeffNorm1_sub_le_two_pow hS ((coeffNorm1_C_mul_le _ _).trans <|
      (Nat.mul_le_mul (ht.trans M.lt_size_self.le) hP.2).trans_eq (pow_add 2 _ _).symm)
      le_rfl le_rfl)
    (coeffNorm1_sq_le_two_pow <| coeffNorm1_sub_le_two_pow (hT 0).2 hP.2 (by omega) (by omega))
    le_rfl le_rfl
  change (P ^ 2 - C 4 * Q).natDegree ≤ 2 * ((m + 1) * K) ∧
    (P ^ 2 - C 4 * Q).coeffNorm1 ≤ 2 ^ (2 * U + 1 + 3)
  exact sq_sub_four_mul_bounds hP.1 (by nat_degree) hP.2 hQ (by omega)

end Polynomial
