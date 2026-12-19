/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.NonscalarCost
public import CslibFrontier.Computability.Circuit.Arithmetic.VP
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.Internal
import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.Internal.ArtinBasis
import CslibFrontier.Computability.Circuit.Arithmetic.BaurStrassenDegreeBound.NonscalarGradient
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Nat.Factorial
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.SumRing
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-!
# Strassen and Baur–Strassen lower bounds for symmetric polynomials and multipoint evaluation

Uses Artin's symmetric staircase basis (`Internal.ArtinBasis`) to establish
`n! ≤ 2 ^ c.nonscalarMulCost` for computing `(e_1, …, e_n)` or multipoint evaluations of
`∏ i, (a j - X i)` [Strassen1973], then combines nonscalar reverse-mode differentiation
(`NonscalarGradient`) and projection specialization to derive standalone division-free
`Ω(m log m)` lower bounds for a single elementary symmetric polynomial `esymm (Fin n) K k`
(`1 ≤ k < n`, `m = min k (n - k)`) [BaurStrassen1983].

## Main results

* `Cslib.Circuits.Circuit.factorial_le_two_pow_nonscalarMulCost_of_esymmTuple`: `n! ≤ 2 ^
  c.nonscalarMulCost` for computing `(e_1, …, e_n)` simultaneously over any integral domain.
* `Cslib.Circuits.Circuit.factorial_le_two_pow_nonscalarMulCost_of_prodSubEval`: `n! ≤ 2 ^
  c.nonscalarMulCost` for evaluating `∏ i, (a j - X i)` at `n` distinct points.
* `Cslib.Circuits.Circuit.factorial_min_le_two_pow_three_mul_nonscalarMulCost_of_esymm`,
  `Cslib.Circuits.Circuit.factorial_min_le_two_pow_three_mul_mulCost_of_esymm`:
  `m! ≤ 2 ^ (3 * cost)` for `esymm (Fin n) K k` (`1 ≤ k < n`, `m = min k (n - k)`).
* `Cslib.Circuits.Circuit.half_min_mul_log_le_three_mul_nonscalarMulCost_of_esymm`,
  `Cslib.Circuits.Circuit.half_min_mul_log_le_three_mul_mulCost_of_esymm`:
  `(m / 2) * Nat.log 2 (m / 2) ≤ 3 * cost` for `esymm (Fin n) K k`.

## References

* [V. Strassen, *Die Berechnungskomplexität von elementarsymmetrischen Funktionen und von
  Interpolationskoeffizienten*][Strassen1973]
* [W. Baur and V. Strassen, *The complexity of partial derivatives*][BaurStrassen1983]
-/

public section

open MvPolynomial

namespace Cslib.Circuits

open BaurStrassenDegreeBound.Internal

section SymmetricTupleAndMultipoint

/-- **Strassen's `n! ≤ 2 ^ nonscalarMulCost` bound for elementary symmetric polynomials**: any
arithmetic circuit over an integral domain `K` computing `(e_1, …, e_n)` simultaneously uses at
least `log₂(n!)` nonscalar multiplications. -/
theorem Circuit.factorial_le_two_pow_nonscalarMulCost_of_esymmTuple {K : Type*} [CommRing K]
    [IsDomain K] {n m : ℕ} (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (hc : ∀ j, c.polynomial (f j) = esymm (Fin n) K (j + 1)) :
    Nat.factorial n ≤ 2 ^ c.nonscalarMulCost :=
  factorial_le_two_pow_nonscalarMulCost_of_esymm_mem c fun j =>
    hc j ▸ c.polynomial_mem_graphPiece_one (f j)

private theorem prod_C_sub_X_eq_sum_esymm {L : Type*} [CommRing L] {n : ℕ} (c : L) :
    (∏ i : Fin n, (C c - X i)) - C (c ^ n) =
      ∑ r : Fin n, ((-1 : L) ^ (r.val + 1) * c ^ (n - 1 - r.val)) •
        esymm (Fin n) L (r.val + 1) := by
  let S := MvPolynomial (Fin n) L
  let s : Multiset S := Finset.univ.val.map fun i : Fin n => (X i : S)
  have hpoly : ∏ i : Fin n, (Polynomial.X - Polynomial.C (X i : S)) =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : Polynomial S) ^ k *
          (Polynomial.C (esymm (Fin n) L k) * Polynomial.X ^ (n - k)) := by
    have hp := Multiset.prod_X_sub_X_eq_sum_esymm s
    rw [show Multiset.card s = n by simp [s]] at hp
    simp_rw [MvPolynomial.esymm_eq_multiset_esymm]
    rw [Finset.prod_eq_multiset_prod, ← hp]
    simp only [s, Multiset.map_map, Function.comp_def]
  have heval := congrArg (Polynomial.eval (C c : S)) hpoly
  rw [Polynomial.eval_prod, ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_range_succ'] at heval
  simp only [pow_zero, esymm_zero, map_one, one_mul, Nat.sub_zero, Polynomial.coe_evalRingHom,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one] at heval
  rw [← map_pow C c n, add_comm, ← Fin.sum_univ_eq_sum_range] at heval
  refine sub_eq_iff_eq_add'.mpr (heval.trans (congrArg (C (c ^ n) + ·)
    (Finset.sum_congr rfl fun r _ => ?_)))
  have hsub : n - (r.val + 1) = n - 1 - r.val := by omega
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, hsub, map_mul, map_pow, map_neg, map_one]
  ring

private theorem prodSubEvalMatrix_det_ne_zero {L : Type*} [Field L] {n : ℕ} (hn : 0 < n)
    (b : Fin n → L) (hb : Function.Injective b) :
    (Matrix.of fun j r : Fin n => (-1 : L) ^ (r.val + 1) * b j ^ (n - 1 - r.val)).det ≠ 0 := by
  classical
  let M : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun j r => (-1 : L) ^ (r.val + 1) * b j ^ (n - 1 - r.val)
  rw [← Matrix.det_transpose]
  intro hdet0
  obtain ⟨ν, hν_ne, hν⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  let Q : Polynomial L :=
    ∑ r : Fin n, Polynomial.C ((-1 : L) ^ (r.val + 1) * ν r) * Polynomial.X ^ (n - 1 - r.val)
  have hQ_eval (j : Fin n) : Q.eval (b j) = 0 := by
    have hj0 : ∑ r : Fin n, ν r * ((-1 : L) ^ (r.val + 1) * b j ^ (n - 1 - r.val)) = 0 := by
      simpa [Matrix.vecMul, dotProduct, M] using congrFun hν j
    rw [← hj0, ← Polynomial.coe_evalRingHom, map_sum (Polynomial.evalRingHom (b j))]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hQ0 : Q = 0 := by
    by_contra hne
    have hcard := Polynomial.card_le_natDegree_of_injOn_eval_eq_zero (s := Finset.univ)
      hne hb.injOn fun j _ => hQ_eval j
    have hdeg : Q.natDegree < n := by nat_degree
    rw [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  apply hν_ne
  ext r
  have hcoeff := congrArg (fun f : Polynomial L => f.coeff (n - 1 - r.val)) hQ0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single r] at hcoeff
  · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hcoeff
    exact (mul_eq_zero.mp hcoeff).resolve_left (pow_ne_zero _ (by simp))
  · intro r' _ hr'
    rw [Polynomial.coeff_C_mul_X_pow,
      ite_eq_right (show n - 1 - r.val ≠ n - 1 - r'.val from fun heq => hr' (Fin.ext (by omega)))]
  · exact fun hmem => absurd (Finset.mem_univ r) hmem

/-- **Strassen's `n! ≤ 2 ^ nonscalarMulCost` bound for multipoint polynomial evaluation**: any
arithmetic circuit over an integral domain `K` evaluating `∏ i, (a j - X i)` at `n` distinct
points `a 0, …, a (n - 1)` uses at least `log₂(n!)` nonscalar multiplications. -/
theorem Circuit.factorial_le_two_pow_nonscalarMulCost_of_prodSubEval {K : Type*} [CommRing K]
    [IsDomain K] {n m : ℕ} (c : Circuit (arithSignature K) n m) (f : Fin n → Fin m)
    (a : Fin n → K) (ha : Function.Injective a)
    (hc : ∀ j, c.polynomial (f j) = ∏ i : Fin n, (C (a j) - X i)) :
    Nat.factorial n ≤ 2 ^ c.nonscalarMulCost := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.one_le_two_pow
  let L := FractionRing K
  let φ : K →+* L := algebraMap K L
  let cL := c.mapOp (ArithOp.map φ)
  have hp_eq (j : Fin n) : cL.polynomial (f j) = ∏ i : Fin n, (C (φ (a j)) - X i) := by
    rw [c.polynomial_mapOp_ringHom φ (f j), hc j, map_prod]
    exact Finset.prod_congr rfl fun _ _ => by simp
  let M : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun j r => (-1 : L) ^ (r.val + 1) * φ (a j) ^ (n - 1 - r.val)
  have hmem : ∀ r : Fin n, esymm (Fin n) L (r.val + 1) ∈ cL.program.graphPiece 1 :=
    esymm_mem_graphPiece_one_of_matrix_eq cL (fun j => cL.polynomial (f j) - C (φ (a j) ^ n))
      (fun j => Submodule.sub_mem _ (cL.polynomial_mem_graphPiece_one (f j))
        (MvPolynomial.restrictTotalDegree_le_graphPiece cL.program 1
          ((MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <| by
            rw [MvPolynomial.totalDegree_C]
            exact Nat.zero_le _)))
      M (prodSubEvalMatrix_det_ne_zero hn (φ ∘ a) ((IsFractionRing.injective K L).comp ha))
      (fun j => by
        rw [hp_eq j, prod_C_sub_X_eq_sum_esymm]
        rfl)
  exact (factorial_le_two_pow_nonscalarMulCost_of_esymm_mem cL hmem).trans
    (Nat.pow_le_pow_right (by omega) (c.nonscalarMulCost_mapOp_le φ))

end SymmetricTupleAndMultipoint

section SingleEsymmLowerBounds

private theorem aeval_pderiv_esymm {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n) (i : Fin n) (f : Fin n → S) :
    aeval f (pderiv i (esymm (Fin n) R k)) =
      (∏ r ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C (f r))).coeff (n - k) := by
  let P (u : Finset (Fin n)) : Polynomial (MvPolynomial (Fin n) R) :=
    ∏ r ∈ u, (Polynomial.X + Polynomial.C (X r))
  have hpd_zero : ∀ (u : Finset (Fin n)), i ∉ u → ∀ d, pderiv i ((P u).coeff d) = 0 := by
    intro u hu
    induction u using Finset.induction_on with
    | empty =>
      intro d
      simp only [P, Finset.prod_empty, Polynomial.coeff_one]
      split_ifs <;> simp
    | @insert a u hau ih =>
      rw [Finset.mem_insert, not_or] at hu
      intro d
      rw [show P (insert a u) = (Polynomial.X + Polynomial.C (X a)) * P u from
        Finset.prod_insert hau, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, map_add,
        pderiv_mul, pderiv_X_of_ne (Ne.symm hu.1), ih hu.2, zero_mul, mul_zero, add_zero]
      cases d with
      | zero => simp
      | succ d => rw [Polynomial.coeff_X_mul, ih hu.2 d, add_zero]
  have hfull : (P Finset.univ).coeff (n - k) = esymm (Fin n) R k := by
    have hp := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n))
      (fun r => (X r : MvPolynomial (Fin n) R)) (k := n - k)
      ((Finset.card_fin n).symm ▸ Nat.sub_le n k)
    rw [Finset.card_fin, show n - (n - k) = k by omega] at hp
    exact hp
  have hmul : P Finset.univ = (Polynomial.X + Polynomial.C (X i)) * P (Finset.univ.erase i) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hpd : pderiv i (esymm (Fin n) R k) = (P (Finset.univ.erase i)).coeff (n - k) := by
    rw [← hfull, hmul, add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, map_add, pderiv_mul,
      pderiv_X_self, one_mul, hpd_zero _ (Finset.notMem_erase i _), mul_zero, add_zero]
    cases hd : n - k with
    | zero => simp
    | succ d => rw [Polynomial.coeff_X_mul, hpd_zero _ (Finset.notMem_erase i _), zero_add]
  rw [hpd]
  change (aeval f : MvPolynomial (Fin n) R →ₐ[R] S).toRingHom
    ((P (Finset.univ.erase i)).coeff (n - k)) = _
  rw [← Polynomial.coeff_map]
  congr 1
  simp [P, Polynomial.map_prod]

private def esymmSpecRho {L : Type*} [Zero L] [One L] {n k : ℕ}
    (a : Fin (min k (n - k)) → L) : Fin n → Fin (min k (n - k)) ⊕ L := fun i =>
  let m0 := min k (n - k)
  if hi : i.val < m0 then .inl ⟨i.val, hi⟩
  else if k ≤ n - k then
    if hi2 : i.val < 2 * m0 - 1 then .inr (a ⟨i.val - m0, by omega⟩)
    else .inr 0
  else
    if hi2 : i.val < 2 * m0 then .inr (a ⟨i.val - m0, by omega⟩)
    else if i.val = 2 * m0 then .inr 0
    else .inr 1

private def esymmSpecPick {n k : ℕ} (hk2 : k < n) : Fin (min k (n - k)) → Fin (n + 1) := fun b =>
  let m0 := min k (n - k)
  have hm0_k : m0 ≤ k := min_le_left _ _
  have hm0_nk : m0 ≤ n - k := min_le_right _ _
  if k ≤ n - k then
    if b.val = 0 then 0
    else (⟨m0 + (b.val - 1), by omega⟩ : Fin n).succ
  else (⟨m0 + b.val, by omega⟩ : Fin n).succ

private noncomputable def esymmSpecG {L : Type*} [CommRing L] {n k : ℕ}
    (a : Fin (min k (n - k)) → L) (b : Fin (min k (n - k))) : Polynomial L :=
  let m0 := min k (n - k)
  if k ≤ n - k then
    if hb0 : b.val = 0 then
      ∏ u : Fin (m0 - 1), (Polynomial.X + Polynomial.C (a ⟨u.val, by omega⟩))
    else
      ∏ u ∈ Finset.univ.erase (⟨b.val - 1, by omega⟩ : Fin (m0 - 1)),
        (Polynomial.X + Polynomial.C (a ⟨u.val, by omega⟩))
  else
    Polynomial.X * (Polynomial.X + 1) ^ (n - (2 * m0 + 1)) *
      ∏ u ∈ Finset.univ.erase b, (Polynomial.X + Polynomial.C (a u))

private noncomputable def esymmSpecMatrix {L : Type*} [CommRing L] {n k : ℕ}
    (a : Fin (min k (n - k)) → L) : Matrix (Fin (min k (n - k))) (Fin (min k (n - k))) L :=
  Matrix.of fun b r =>
    if k ≤ n - k then (esymmSpecG (n := n) (k := k) a b).coeff r.val
    else (esymmSpecG (n := n) (k := k) a b).coeff (r.val + 1)

private theorem esymmSpecRho_lt {L : Type*} [Zero L] [One L] {n k : ℕ}
    (a : Fin (min k (n - k)) → L) (r : Fin (min k (n - k))) (hrn : r.val < n) :
    esymmSpecRho (n := n) (k := k) a ⟨r.val, hrn⟩ = .inl r := by
  dsimp only [esymmSpecRho]
  rw [dite_eq_left r.isLt]

private theorem esymmSpecRho_mid_le {L : Type*} [Zero L] [One L] {n k : ℕ} (hk_le : k ≤ n - k)
    (a : Fin (min k (n - k)) → L) (u : Fin (min k (n - k) - 1))
    (hun : min k (n - k) + u.val < n) :
    esymmSpecRho (n := n) (k := k) a ⟨min k (n - k) + u.val, hun⟩ =
      .inr (a ⟨u.val, by omega⟩) := by
  dsimp only [esymmSpecRho]
  rw [dite_eq_right (by omega : ¬ min k (n - k) + u.val < min k (n - k)), ite_eq_left hk_le,
    dite_eq_left (by omega : min k (n - k) + u.val < 2 * min k (n - k) - 1)]
  simp

private theorem esymmSpecRho_mid_gt {L : Type*} [Zero L] [One L] {n k : ℕ} (hk_gt : ¬ k ≤ n - k)
    (a : Fin (min k (n - k)) → L) (u : Fin (min k (n - k)))
    (hun : min k (n - k) + u.val < n) :
    esymmSpecRho (n := n) (k := k) a ⟨min k (n - k) + u.val, hun⟩ = .inr (a u) := by
  dsimp only [esymmSpecRho]
  rw [dite_eq_right (by omega : ¬ min k (n - k) + u.val < min k (n - k)), ite_eq_right hk_gt,
    dite_eq_left (by omega : min k (n - k) + u.val < 2 * min k (n - k))]
  simp

private theorem esymmSpec_prod_univ_le {L : Type*} [Field L] {n k : ℕ}
    (hk2 : k < n) (hk_le : k ≤ n - k) (a : Fin (min k (n - k)) → L) :
    let m0 := min k (n - k)
    let S := MvPolynomial (Fin m0) L
    let evalY : Fin n → S := fun i => Sum.elim X C (esymmSpecRho (n := n) (k := k) a i)
    ∏ i : Fin n, (Polynomial.X + Polynomial.C (evalY i)) =
      (∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : S))) *
        Polynomial.map (C : L →+* S)
          (∏ u : Fin (m0 - 1), (Polynomial.X + Polynomial.C (a ⟨u.val, by omega⟩))) *
        Polynomial.X ^ (n - (2 * m0 - 1)) := by
  intro m0 S evalY
  have hm0_eq : m0 = k := min_eq_left hk_le
  let f (t : ℕ) : Polynomial S :=
    if h : t < n then Polynomial.X + Polynomial.C (evalY ⟨t, h⟩) else 1
  have hfull : ∏ i : Fin n, (Polynomial.X + Polynomial.C (evalY i)) = ∏ t ∈ Finset.range n, f t :=
    (Fin.prod_univ_eq_prod_range f n).symm ▸ Finset.prod_congr rfl fun i _ => by simp [f, i.isLt]
  rw [hfull]
  conv_lhs => rw [show n = m0 + (m0 - 1) + (n - (2 * m0 - 1)) by omega]
  rw [Finset.prod_range_add, Finset.prod_range_add]
  congr 1
  · congr 1
    · rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun r _ => ?_
      dsimp only [f, evalY]
      rw [dite_eq_left (by omega : r.val < n), esymmSpecRho_lt a r]
      rfl
    · rw [Polynomial.map_prod, ← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun u _ => ?_
      dsimp only [f, evalY]
      rw [dite_eq_left (by omega : m0 + u.val < n), esymmSpecRho_mid_le hk_le a u]
      simp
  · have hterm : ∀ t ∈ Finset.range (n - (2 * m0 - 1)),
        f (m0 + (m0 - 1) + t) = Polynomial.X := fun t ht => by
      have htn : m0 + (m0 - 1) + t < n := by
        have := Finset.mem_range.mp ht
        omega
      have hrho : esymmSpecRho (n := n) (k := k) a ⟨m0 + (m0 - 1) + t, htn⟩ = .inr 0 := by
        dsimp only [esymmSpecRho]
        rw [dite_eq_right (by omega : ¬ m0 + (m0 - 1) + t < m0), ite_eq_left hk_le,
          dite_eq_right (by omega : ¬ m0 + (m0 - 1) + t < 2 * m0 - 1)]
      simp [f, htn, evalY, hrho]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

private theorem esymmSpec_prod_univ_gt {L : Type*} [Field L] {n k : ℕ}
    (hk2 : k < n) (hk_gt : ¬ k ≤ n - k) (a : Fin (min k (n - k)) → L) :
    let m0 := min k (n - k)
    let S := MvPolynomial (Fin m0) L
    let evalY : Fin n → S := fun i => Sum.elim X C (esymmSpecRho (n := n) (k := k) a i)
    ∏ i : Fin n, (Polynomial.X + Polynomial.C (evalY i)) =
      (∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : S))) *
        Polynomial.map (C : L →+* S) (∏ u : Fin m0, (Polynomial.X + Polynomial.C (a u))) *
        Polynomial.X * Polynomial.map (C : L →+* S) ((Polynomial.X + 1) ^ (n - (2 * m0 + 1))) := by
  intro m0 S evalY
  have hm0_eq : m0 = n - k := min_eq_right (le_of_not_ge hk_gt)
  let f (t : ℕ) : Polynomial S :=
    if h : t < n then Polynomial.X + Polynomial.C (evalY ⟨t, h⟩) else 1
  have hfull : ∏ i : Fin n, (Polynomial.X + Polynomial.C (evalY i)) = ∏ t ∈ Finset.range n, f t :=
    (Fin.prod_univ_eq_prod_range f n).symm ▸ Finset.prod_congr rfl fun i _ => by simp [f, i.isLt]
  rw [hfull]
  conv_lhs => rw [show n = m0 + m0 + 1 + (n - (2 * m0 + 1)) by omega]
  rw [Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add]
  congr 1
  · congr 1
    · congr 1
      · rw [← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun r _ => ?_
        dsimp only [f, evalY]
        rw [dite_eq_left (by omega : r.val < n), esymmSpecRho_lt a r]
        rfl
      · rw [Polynomial.map_prod, ← Fin.prod_univ_eq_prod_range]
        refine Finset.prod_congr rfl fun u _ => ?_
        dsimp only [f, evalY]
        rw [dite_eq_left (by omega : m0 + u.val < n), esymmSpecRho_mid_gt hk_gt a u]
        simp
    · have hz : m0 + m0 < n := by omega
      have hrho : esymmSpecRho (n := n) (k := k) a ⟨m0 + m0, hz⟩ = .inr 0 := by
        dsimp only [esymmSpecRho]
        rw [dite_eq_right (by omega : ¬ m0 + m0 < m0), ite_eq_right hk_gt,
          dite_eq_right (by omega : ¬ m0 + m0 < 2 * m0), ite_eq_left (by omega)]
      simp [f, hz, evalY, hrho]
  · have hterm : ∀ t ∈ Finset.range (n - (2 * m0 + 1)),
        f (m0 + m0 + 1 + t) = Polynomial.X + 1 := fun t ht => by
      have htn : m0 + m0 + 1 + t < n := by
        have := Finset.mem_range.mp ht
        omega
      have hrho : esymmSpecRho (n := n) (k := k) a ⟨m0 + m0 + 1 + t, htn⟩ = .inr 1 := by
        dsimp only [esymmSpecRho]
        rw [dite_eq_right (by omega : ¬ m0 + m0 + 1 + t < m0), ite_eq_right hk_gt,
          dite_eq_right (by omega : ¬ m0 + m0 + 1 + t < 2 * m0),
          ite_eq_right (by omega : ¬ m0 + m0 + 1 + t = 2 * m0)]
      simp [f, htn, evalY, hrho]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range,
      Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]

private theorem esymmSpec_coeff_eq_le {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (hk_le : k ≤ n - k) (a : Fin (min k (n - k)) → L)
    (d : Circuit (arithSignature L) n (n + 1))
    (hd0 : d.polynomial 0 = esymm (Fin n) L k)
    (hds : ∀ i : Fin n, d.polynomial i.succ = pderiv i (esymm (Fin n) L k))
    (b : Fin (min k (n - k))) :
    let m0 := min k (n - k)
    let c' := (d.comapOutputs (esymmSpecPick hk2)).comp
      (Arithmetic.projectionCircuit (esymmSpecRho (n := n) (k := k) a))
    c'.polynomial b =
      ((∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : MvPolynomial (Fin m0) L))) *
        Polynomial.map (C : L →+* MvPolynomial (Fin m0) L)
          (esymmSpecG (n := n) (k := k) a b)).coeff (m0 - 1) := by
  intro m0 c'
  let S := MvPolynomial (Fin m0) L
  let evalY : Fin n → S := fun i => Sum.elim X C (esymmSpecRho (n := n) (k := k) a i)
  have hm0_eq : m0 = k := min_eq_left hk_le
  have hdeg_split : n - k = (m0 - 1) + (n - (2 * m0 - 1)) := by omega
  have hc'_poly : c'.polynomial b = aeval evalY (d.polynomial (esymmSpecPick hk2 b)) :=
    Arithmetic.polynomial_comp_projectionCircuit (d.comapOutputs (esymmSpecPick hk2)) _ b
  by_cases hb0 : b.val = 0
  · have hpick : esymmSpecPick hk2 b = 0 := by simp [esymmSpecPick, hk_le, hb0]
    rw [hc'_poly, hpick, hd0]
    have hev : aeval evalY (esymm (Fin n) L k) =
        (∏ i : Fin n, (Polynomial.X + Polynomial.C (evalY i))).coeff (n - k) := by
      have hp := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin n)) evalY (k := n - k)
        ((Finset.card_fin n).symm ▸ Nat.sub_le n k)
      rw [Finset.card_fin, show n - (n - k) = k by omega] at hp
      rw [hp, esymm, map_sum]
      simp_rw [map_prod, aeval_X]
    rw [hev, esymmSpec_prod_univ_le hk2 hk_le a]
    refine (congrArg _ hdeg_split).trans ?_
    rw [Polynomial.coeff_mul_X_pow]
    simp only [esymmSpecG, ite_eq_left hk_le, dite_eq_left hb0]
    rfl
  · let u0 : Fin (m0 - 1) := ⟨b.val - 1, by omega⟩
    let bidx : Fin n := ⟨m0 + u0.val, by omega⟩
    have hpick : esymmSpecPick hk2 b = bidx.succ := by
      dsimp only [esymmSpecPick, bidx, u0]
      rw [ite_eq_left hk_le, ite_eq_right hb0]
    have heval_bidx : evalY bidx = C (a ⟨u0.val, by omega⟩) := by
      dsimp only [evalY, bidx]
      rw [esymmSpecRho_mid_le hk_le a u0 (by omega)]
      rfl
    have herase : ∏ i ∈ Finset.univ.erase bidx, (Polynomial.X + Polynomial.C (evalY i)) =
        (∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : S))) *
          Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b) *
          Polynomial.X ^ (n - (2 * m0 - 1)) := by
      refine mul_right_cancel₀ (Polynomial.monic_X_add_C (C (a ⟨u0.val, by omega⟩) : S)).ne_zero ?_
      rw [← heval_bidx, Finset.prod_erase_mul _ _ (Finset.mem_univ bidx),
        esymmSpec_prod_univ_le hk2 hk_le a, heval_bidx]
      have hG : Polynomial.map (C : L →+* S)
          (∏ u : Fin (m0 - 1), (Polynomial.X + Polynomial.C (a ⟨u.val, by omega⟩))) =
          Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b) *
            (Polynomial.X + Polynomial.C (C (a ⟨u0.val, by omega⟩) : S)) := by
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ u0), Polynomial.map_mul,
          Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
        simp only [esymmSpecG, ite_eq_left hk_le, dite_eq_right hb0, u0]
        rfl
      rw [hG]
      ring
    rw [hc'_poly, hpick, hds, aeval_pderiv_esymm hk1 hk2.le, herase]
    conv_lhs => rw [hdeg_split]
    rw [Polynomial.coeff_mul_X_pow]

private theorem esymmSpec_coeff_eq_gt {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (hk_gt : ¬ k ≤ n - k) (a : Fin (min k (n - k)) → L)
    (d : Circuit (arithSignature L) n (n + 1))
    (hds : ∀ i : Fin n, d.polynomial i.succ = pderiv i (esymm (Fin n) L k))
    (b : Fin (min k (n - k))) :
    let m0 := min k (n - k)
    let c' := (d.comapOutputs (esymmSpecPick hk2)).comp
      (Arithmetic.projectionCircuit (esymmSpecRho (n := n) (k := k) a))
    c'.polynomial b =
      ((∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : MvPolynomial (Fin m0) L))) *
        Polynomial.map (C : L →+* MvPolynomial (Fin m0) L)
          (esymmSpecG (n := n) (k := k) a b)).coeff m0 := by
  intro m0 c'
  let S := MvPolynomial (Fin m0) L
  let evalY : Fin n → S := fun i => Sum.elim X C (esymmSpecRho (n := n) (k := k) a i)
  have hm0_eq : m0 = n - k := min_eq_right (le_of_not_ge hk_gt)
  let bidx : Fin n := ⟨m0 + b.val, by omega⟩
  have hpick : esymmSpecPick hk2 b = bidx.succ := by
    dsimp only [esymmSpecPick, bidx]
    rw [ite_eq_right hk_gt]
  have heval_bidx : evalY bidx = C (a b) := by
    dsimp only [evalY, bidx]
    rw [esymmSpecRho_mid_gt hk_gt a b (by omega)]
    rfl
  have herase : ∏ i ∈ Finset.univ.erase bidx, (Polynomial.X + Polynomial.C (evalY i)) =
      (∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : S))) *
        Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b) := by
    refine mul_right_cancel₀ (Polynomial.monic_X_add_C (C (a b) : S)).ne_zero ?_
    rw [← heval_bidx, Finset.prod_erase_mul _ _ (Finset.mem_univ bidx),
      esymmSpec_prod_univ_gt hk2 hk_gt a, heval_bidx]
    have hG : Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b) *
        (Polynomial.X + Polynomial.C (C (a b) : S)) =
        Polynomial.map (C : L →+* S) (∏ u : Fin m0, (Polynomial.X + Polynomial.C (a u))) *
          Polynomial.X *
          Polynomial.map (C : L →+* S) ((Polynomial.X + 1) ^ (n - (2 * m0 + 1))) := by
      dsimp only [esymmSpecG]
      rw [ite_eq_right hk_gt, ← Finset.prod_erase_mul _ _ (Finset.mem_univ b),
        Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_X,
        Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
      ring
    conv_rhs => rw [mul_assoc, hG]
    ring
  have hc'_poly : c'.polynomial b = aeval evalY (d.polynomial (esymmSpecPick hk2 b)) :=
    Arithmetic.polynomial_comp_projectionCircuit (d.comapOutputs (esymmSpecPick hk2)) _ b
  rw [hc'_poly, hpick, hds, aeval_pderiv_esymm hk1 hk2.le, herase]
  conv_lhs => rw [← hm0_eq]

private theorem esymmSpec_linear_comb {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (a : Fin (min k (n - k)) → L)
    (d : Circuit (arithSignature L) n (n + 1))
    (hd0 : d.polynomial 0 = esymm (Fin n) L k)
    (hds : ∀ i : Fin n, d.polynomial i.succ = pderiv i (esymm (Fin n) L k))
    (b : Fin (min k (n - k))) :
    let m0 := min k (n - k)
    let c' := (d.comapOutputs (esymmSpecPick hk2)).comp
      (Arithmetic.projectionCircuit (esymmSpecRho (n := n) (k := k) a))
    c'.polynomial b =
      ∑ r : Fin m0, esymmSpecMatrix (n := n) (k := k) a b r • esymm (Fin m0) L (r.val + 1) := by
  intro m0 c'
  let S := MvPolynomial (Fin m0) L
  let t_target : ℕ := if k ≤ n - k then m0 - 1 else m0
  have hm0_pos : 1 ≤ m0 := le_min hk1 (Nat.sub_pos_of_lt hk2)
  have hc'_coeff : c'.polynomial b =
      ((∏ r : Fin m0, (Polynomial.X + Polynomial.C (X r : S))) *
        Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b)).coeff t_target := by
    by_cases hk_le : k ≤ n - k
    · simpa only [t_target, hk_le, ↓reduceIte] using
        esymmSpec_coeff_eq_le hk1 hk2 hk_le a d hd0 hds b
    · simpa only [t_target, hk_le, ↓reduceIte] using
        esymmSpec_coeff_eq_gt hk1 hk2 hk_le a d hds b
  rw [hc'_coeff, MvPolynomial.prod_C_add_X_eq_sum_esymm, Fintype.card_fin, Finset.sum_mul,
    Polynomial.finsetSum_coeff]
  have hterm (t : ℕ) :
      (Polynomial.C (esymm (Fin m0) L t) * Polynomial.X ^ (m0 - t) *
        Polynomial.map (C : L →+* S) (esymmSpecG (n := n) (k := k) a b)).coeff t_target =
      if m0 - t ≤ t_target then
        ((esymmSpecG (n := n) (k := k) a b).coeff (t_target - (m0 - t))) • esymm (Fin m0) L t
      else 0 := by
    rw [mul_assoc, Polynomial.coeff_C_mul, mul_comm (Polynomial.X ^ (m0 - t)),
      Polynomial.coeff_mul_X_pow']
    split_ifs
    · rw [Polynomial.coeff_map, mul_comm, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    · simp
  rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_range_succ']
  have ht0 : (if m0 - 0 ≤ t_target then
      ((esymmSpecG (n := n) (k := k) a b).coeff (t_target - (m0 - 0))) • esymm (Fin m0) L 0
      else 0) = 0 := by
    by_cases hk_le : k ≤ n - k
    · simp [t_target, hk_le, show ¬ m0 ≤ m0 - 1 by omega]
    · have hcoeff0 : (esymmSpecG (n := n) (k := k) a b).coeff 0 = 0 := by
        dsimp only [esymmSpecG]
        rw [ite_eq_right hk_le, mul_assoc, Polynomial.coeff_X_mul_zero]
      simp [t_target, hk_le, hcoeff0]
  rw [ht0, add_zero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hle : m0 - (r.val + 1) ≤ t_target := by
    dsimp only [t_target]
    split_ifs <;> omega
  simp only [hle, ↓reduceIte]
  congr 1
  dsimp only [esymmSpecMatrix, Matrix.of_apply, t_target]
  split_ifs
  · congr 1
    omega
  · congr 1
    omega

private theorem poly_eq_zero_of_coeff_zero_lt {L : Type*} [CommRing L] {P : Polynomial L} {m : ℕ}
    (hdeg : P.natDegree < m) (hcoeff : ∀ t < m, P.coeff t = 0) : P = 0 := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun t => ?_)
  change P.coeff t = (0 : Polynomial L).coeff t
  rw [Polynomial.coeff_zero]
  by_cases ht : t < m
  · exact hcoeff t ht
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (not_lt.mp ht))

private theorem eq_zero_of_sum_C_mul_prod_erase_eq_zero {L : Type*} [Field L] {r : ℕ}
    (a : Fin r → L) (ha : Function.Injective a) (c : Fin r → L)
    (hsum : ∑ u : Fin r,
      Polynomial.C (c u) * ∏ v ∈ Finset.univ.erase u, (Polynomial.X + Polynomial.C (a v)) = 0) :
    ∀ u : Fin r, c u = 0 := by
  intro u
  have hev := congrArg (Polynomial.eval (-a u)) hsum
  rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom,
    map_sum (Polynomial.evalRingHom (-a u)), Finset.sum_eq_single u] at hev
  · simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod] at hev
    have hne0 : ∏ v ∈ Finset.univ.erase u,
        Polynomial.eval (-a u) (Polynomial.X + Polynomial.C (a v)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      intro hzero
      exact (Finset.mem_erase.mp hv).1 (ha (by
        have := eq_neg_of_add_eq_zero_right hzero
        rwa [neg_neg] at this))
    exact (mul_eq_zero.mp hev).resolve_right hne0
  · intro u' _ hu'
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hu'.symm, Finset.mem_univ u⟩) (by simp),
      mul_zero]
  · exact fun hmem => absurd (Finset.mem_univ u) hmem

private theorem esymmSpecG_zero_coeff_top {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (hk_le : k ≤ n - k)
    (a : Fin (min k (n - k)) → L) (μ : Fin (min k (n - k)) → L)
    (hR0 : ∑ b : Fin (min k (n - k)),
      Polynomial.C (μ b) * esymmSpecG (n := n) (k := k) a b = 0) :
    μ ⟨0, le_min hk1 (Nat.sub_pos_of_lt hk2)⟩ = 0 := by
  let m0 := min k (n - k)
  let b0 : Fin m0 := ⟨0, le_min hk1 (Nat.sub_pos_of_lt hk2)⟩
  have hc_top := congrArg (fun f : Polynomial L => f.coeff (m0 - 1)) hR0
  rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_eq_single b0] at hc_top
  · have hG0 : esymmSpecG (n := n) (k := k) a b0 =
        ∏ u : Fin (m0 - 1), (Polynomial.X + Polynomial.C (a ⟨u.val, by omega⟩)) := by
      dsimp only [esymmSpecG, b0]
      rw [ite_eq_left hk_le, dite_eq_left rfl]
    have hG0_mon : (esymmSpecG (n := n) (k := k) a b0).Monic :=
      hG0 ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _
    have hG0_deg : (esymmSpecG (n := n) (k := k) a b0).natDegree = m0 - 1 := by
      rw [hG0, Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _]
      simp
    rw [Polynomial.coeff_C_mul, ← hG0_deg, hG0_mon.coeff_natDegree, mul_one] at hc_top
    exact hc_top
  · intro b _ hb_ne
    have hb_deg : (esymmSpecG (n := n) (k := k) a b).natDegree < m0 - 1 := by
      dsimp only [esymmSpecG]
      rw [ite_eq_left hk_le, dite_eq_right (fun h => hb_ne (Fin.ext h))]
      nat_degree
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hb_deg, mul_zero]
  · exact fun hmem => absurd (Finset.mem_univ b0) hmem

private theorem esymmSpecMatrix_det_ne_zero_le {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (hk_le : k ≤ n - k)
    (a : Fin (min k (n - k)) → L) (ha : Function.Injective a) :
    (esymmSpecMatrix (n := n) (k := k) a).det ≠ 0 := by
  let m0 := min k (n - k)
  have hm0_pos : 1 ≤ m0 := le_min hk1 (Nat.sub_pos_of_lt hk2)
  intro hdet0
  obtain ⟨μ, hμ_ne, hμ⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  let Rpoly : Polynomial L := ∑ b : Fin m0, Polynomial.C (μ b) * esymmSpecG (n := n) (k := k) a b
  have hG_deg (b : Fin m0) : (esymmSpecG (n := n) (k := k) a b).natDegree ≤ m0 - 1 := by
    dsimp only [esymmSpecG]
    rw [ite_eq_left hk_le]
    split_ifs <;> nat_degree
  have hR_deg : Rpoly.natDegree < m0 := by nat_degree
  have hR0 : Rpoly = 0 := poly_eq_zero_of_coeff_zero_lt hR_deg fun t ht => by
    dsimp only [Rpoly]
    rw [Polynomial.finsetSum_coeff]
    simpa [esymmSpecMatrix, hk_le, Matrix.vecMul, dotProduct] using congrFun hμ ⟨t, ht⟩
  let b0 : Fin m0 := ⟨0, hm0_pos⟩
  have hμ0 : μ b0 = 0 := esymmSpecG_zero_coeff_top hk1 hk2 hk_le a μ hR0
  let a' : Fin (m0 - 1) → L := fun u => a ⟨u.val, by omega⟩
  have ha' : Function.Injective a' := fun u₁ u₂ h =>
    Fin.ext (congrArg (fun x : Fin m0 => x.val) (ha h))
  let c' : Fin (m0 - 1) → L := fun u => μ ⟨u.val + 1, by omega⟩
  let g (t : ℕ) : Polynomial L :=
    if ht : t < m0 then Polynomial.C (μ ⟨t, ht⟩) * esymmSpecG (n := n) (k := k) a ⟨t, ht⟩ else 0
  have hsum' : ∑ u : Fin (m0 - 1),
      Polynomial.C (c' u) * ∏ v ∈ Finset.univ.erase u,
        (Polynomial.X + Polynomial.C (a' v)) = 0 := by
    have h1 : Rpoly = ∑ t ∈ Finset.range m0, g t := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun b _ => by simp [g, b.isLt]
    rw [h1, show m0 = (m0 - 1) + 1 by omega, Finset.sum_range_succ'] at hR0
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [dite_eq_left (by omega : 0 < m0), show (⟨0, by omega⟩ : Fin m0) = b0 from rfl, hμ0,
        map_zero, zero_mul]
    rw [hg0, add_zero, ← Fin.sum_univ_eq_sum_range] at hR0
    rw [← hR0]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [g]
    rw [dite_eq_left (by omega : u.val + 1 < m0)]
    dsimp only [esymmSpecG, c', a']
    rw [ite_eq_left hk_le, dite_eq_right (by omega : u.val + 1 ≠ 0)]
    rfl
  have hc'0 := eq_zero_of_sum_C_mul_prod_erase_eq_zero a' ha' c' hsum'
  apply hμ_ne
  ext b
  by_cases hb0 : b.val = 0
  · rw [show b = b0 from Fin.ext hb0, hμ0]
    rfl
  · simpa [c', show b.val - 1 + 1 = b.val by omega] using hc'0 ⟨b.val - 1, by omega⟩

private theorem esymmSpecMatrix_det_ne_zero_gt {L : Type*} [Field L] {n k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < n) (hk_gt : ¬ k ≤ n - k)
    (a : Fin (min k (n - k)) → L) (ha : Function.Injective a) :
    (esymmSpecMatrix (n := n) (k := k) a).det ≠ 0 := by
  let m0 := min k (n - k)
  have hm0_pos : 1 ≤ m0 := le_min hk1 (Nat.sub_pos_of_lt hk2)
  intro hdet0
  obtain ⟨μ, hμ_ne, hμ⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
  let Q1 : Polynomial L := (Polynomial.X + 1) ^ (n - (2 * m0 + 1))
  let H_b (b : Fin m0) : Polynomial L :=
    ∏ u ∈ Finset.univ.erase b, (Polynomial.X + Polynomial.C (a u))
  let H_sum : Polynomial L := ∑ b : Fin m0, Polynomial.C (μ b) * H_b b
  have hQH (r : Fin m0) : (Q1 * H_sum).coeff r.val = 0 := by
    have hr := congrFun hμ r
    dsimp only [esymmSpecMatrix, Matrix.vecMul, dotProduct, Matrix.of_apply] at hr
    simp only [hk_gt, ↓reduceIte] at hr
    have hG_eq (b : Fin m0) :
        (esymmSpecG (n := n) (k := k) a b).coeff (r.val + 1) = (Q1 * H_b b).coeff r.val := by
      dsimp only [esymmSpecG, Q1, H_b]
      rw [ite_eq_right hk_gt, mul_assoc, Polynomial.coeff_X_mul]
    have heq2 : Q1 * H_sum = ∑ b : Fin m0, Polynomial.C (μ b) * (Q1 * H_b b) := by
      sum_ring [H_sum]
    rw [heq2, Polynomial.finsetSum_coeff]
    simpa [Polynomial.coeff_C_mul, hG_eq] using hr
  have hQ1_0 : Q1.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp [Q1]
  have hH_coeff : ∀ t < m0, H_sum.coeff t = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      intro htm
      have hq := hQH ⟨t, htm⟩
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, t)] at hq
      · simpa [hQ1_0] using hq
      · intro ij hij hne
        have hsum : ij.1 + ij.2 = t := Finset.mem_antidiagonal.mp hij
        have hij1 : ij.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by omega))
        rw [ih ij.2 (by omega) (by omega), mul_zero]
      · exact fun hmem => absurd (Finset.mem_antidiagonal.mpr (zero_add t)) hmem
  exact hμ_ne (funext (eq_zero_of_sum_C_mul_prod_erase_eq_zero a ha μ
    (poly_eq_zero_of_coeff_zero_lt (by nat_degree) hH_coeff)))

/-- Standalone division-free `Ω(m log m)` nonscalar multiplication lower bound for a single
elementary symmetric polynomial, where `m = min k (n - k)`. Over any integral domain `K` of
arbitrary characteristic and any `1 ≤ k < n`, any arithmetic circuit computing `esymm (Fin n) K k`
satisfies `(min k (n - k))! ≤ 2 ^ (3 * c.nonscalarMulCost)`. Note that for fixed `k` (such as
`k = 3`, where [BaurStrassen1983] eq. (16) gives `(n - 2) / 3`) this yields only a constant bound
(trivial `1 ≤ 2 ^ (3 * cost)` at `k = 1`); Corollary 2's `Ω(n log m)` bound is out of scope. -/
theorem Circuit.factorial_min_le_two_pow_three_mul_nonscalarMulCost_of_esymm {K : Type*}
    [CommRing K] [IsDomain K] {n m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = esymm (Fin n) K k) :
    Nat.factorial (min k (n - k)) ≤ 2 ^ (3 * c.nonscalarMulCost) := by
  classical
  let K0 := FractionRing K
  let L := AlgebraicClosure K0
  let φ : K →+* L := (algebraMap K0 L).comp (algebraMap K K0)
  let cL := c.mapOp (ArithOp.map φ)
  have hcL_poly : cL.polynomial j = esymm (Fin n) L k := by
    rw [c.polynomial_mapOp_ringHom φ j, hc, map_esymm]
  obtain ⟨d, -, hd_ns, -, hd0, hds⟩ := cL.exists_gradient_nonscalarMulCost j
  rw [hcL_poly] at hd0 hds
  let m0 := min k (n - k)
  let a : Fin m0 → L := fun i => Infinite.natEmbedding L i
  have ha : Function.Injective a := (Infinite.natEmbedding L).injective.comp Fin.val_injective
  let c' : Circuit (arithSignature L) m0 m0 :=
    (d.comapOutputs (esymmSpecPick hk2)).comp
      (Arithmetic.projectionCircuit (esymmSpecRho (n := n) (k := k) a))
  have hc'_ns : c'.nonscalarMulCost ≤ 3 * c.nonscalarMulCost :=
    ((d.comapOutputs (esymmSpecPick hk2)).nonscalarMulCost_comp_projectionCircuit_le _).trans
      (hd_ns.trans (Nat.mul_le_mul_left 3 (c.nonscalarMulCost_mapOp_le φ)))
  have hM_det : (esymmSpecMatrix (n := n) (k := k) a).det ≠ 0 := by
    by_cases hk_le : k ≤ n - k
    · exact esymmSpecMatrix_det_ne_zero_le hk1 hk2 hk_le a ha
    · exact esymmSpecMatrix_det_ne_zero_gt hk1 hk2 hk_le a ha
  have hmem : ∀ r : Fin m0, esymm (Fin m0) L (r.val + 1) ∈ c'.program.graphPiece 1 :=
    esymm_mem_graphPiece_one_of_matrix_eq c' c'.polynomial
      (fun b => c'.polynomial_mem_graphPiece_one b) (esymmSpecMatrix (n := n) (k := k) a) hM_det
      (esymmSpec_linear_comb hk1 hk2 a d hd0 hds)
  exact (factorial_le_two_pow_nonscalarMulCost_of_esymm_mem c' hmem).trans
    (Nat.pow_le_pow_right (by omega) hc'_ns)

/-- Standalone division-free `Ω(m log m)` lower bound on total multiplications (`ArithOp.mulCost`)
for a single elementary symmetric polynomial `esymm (Fin n) K k` (`1 ≤ k < n`), where
`m = min k (n - k)`. For fixed `k` this is a constant bound (trivial at `k = 1`); Corollary 2 of
[BaurStrassen1983] (`Ω(n log m)`) is out of scope. -/
theorem Circuit.factorial_min_le_two_pow_three_mul_mulCost_of_esymm {K : Type*} [CommRing K]
    [IsDomain K] {n m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = esymm (Fin n) K k) :
    Nat.factorial (min k (n - k)) ≤ 2 ^ (3 * c.program.cost ArithOp.mulCost) :=
  (c.factorial_min_le_two_pow_three_mul_nonscalarMulCost_of_esymm hk1 hk2 j hc).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left 3 c.nonscalarMulCost_le_mulCost))

/-- Standalone division-free `Ω(m log m)` nonscalar multiplication lower bound for
`esymm (Fin n) K k`: `(m / 2) * Nat.log 2 (m / 2) ≤ 3 * c.nonscalarMulCost`, where
`m = min k (n - k)`. This evaluates to `0` for `m ≤ 3` (including `k = 3`, where
[BaurStrassen1983] eq. (16) gives `(n - 2) / 3`); Corollary 2 (`Ω(n log m)`) is out of scope. -/
theorem Circuit.half_min_mul_log_le_three_mul_nonscalarMulCost_of_esymm {K : Type*} [CommRing K]
    [IsDomain K] {n m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = esymm (Fin n) K k) :
    (min k (n - k) / 2) * Nat.log 2 (min k (n - k) / 2) ≤ 3 * c.nonscalarMulCost :=
  mul_log_le_of_pow_le_two_pow
    ((Nat.half_pow_half_le_factorial (min k (n - k))).trans
      (c.factorial_min_le_two_pow_three_mul_nonscalarMulCost_of_esymm hk1 hk2 j hc))

/-- Standalone division-free `Ω(m log m)` total-multiplication lower bound for `esymm (Fin n) K k`:
`(m / 2) * Nat.log 2 (m / 2) ≤ 3 * c.program.cost ArithOp.mulCost`, where `m = min k (n - k)`.
This evaluates to `0` for `m ≤ 3`; Corollary 2 of [BaurStrassen1983] (`Ω(n log m)`) is out of
scope. -/
theorem Circuit.half_min_mul_log_le_three_mul_mulCost_of_esymm {K : Type*} [CommRing K]
    [IsDomain K] {n m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < n)
    (c : Circuit (arithSignature K) n m) (j : Fin m)
    (hc : c.polynomial j = esymm (Fin n) K k) :
    (min k (n - k) / 2) * Nat.log 2 (min k (n - k) / 2) ≤ 3 * c.program.cost ArithOp.mulCost :=
  (c.half_min_mul_log_le_three_mul_nonscalarMulCost_of_esymm hk1 hk2 j hc).trans
    (Nat.mul_le_mul_left 3 c.nonscalarMulCost_le_mulCost)

end SingleEsymmLowerBounds

end Cslib.Circuits
