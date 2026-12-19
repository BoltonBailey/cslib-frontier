/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Binary
public import Mathlib.Computability.Language
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Berkowitz–Samuelson recurrences, determinant bounds, and two's-complement languages

Proves Samuelson's characteristic-polynomial recurrence and the one-step Toeplitz column-0
factorization identity over an arbitrary commutative ring `K` (assembled into Berkowitz's Toeplitz
product theorems in `BerkowitzDeterminant`), establishes the Leibniz determinant bound and exact
`ZMod (2 ^ W)` two's-complement recovery/sign-extension arithmetic, and defines the six canonical
Boolean and signed integer determinant decision languages [Berkowitz1984].
-/

public section

namespace Cslib.Circuits.Boolean.Berkowitz

open Cslib.Circuits Cslib.Circuits.Boolean Polynomial Matrix

section Algebraic

variable {K : Type*} [CommRing K]

/-- Trailing principal submatrix of `A : Matrix (Fin n) (Fin n) K` after row/column `k`. -/
@[expose] def trailingSubMat {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    Matrix (Fin (n - 1 - k.val)) (Fin (n - 1 - k.val)) K :=
  Matrix.of fun i j => A ⟨k.val + 1 + i.val, by omega⟩ ⟨k.val + 1 + j.val, by omega⟩

omit [CommRing K] in
private theorem trailingSubMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (k : Fin n) (i j : Fin (n - 1 - k.val)) :
    trailingSubMat A k i j = A ⟨k.val + 1 + i.val, by omega⟩ ⟨k.val + 1 + j.val, by omega⟩ :=
  rfl

/-- The `d`-th Berkowitz Toeplitz coefficient of `A` at stage `k : Fin n`:
`c_0 = 1`, `c_1 = -A k k`, and `c_{m+2} = -R_k M_k^m S_k`. -/
@[expose] def berkowitzCoeff {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) : ℕ → K
  | 0 => 1
  | 1 => -A k k
  | m + 2 =>
    - ∑ i : Fin (n - 1 - k.val), ∑ j : Fin (n - 1 - k.val),
        A k ⟨k.val + 1 + i.val, by omega⟩ *
          ((trailingSubMat A k) ^ m) i j *
          A ⟨k.val + 1 + j.val, by omega⟩ k

/-- The degree-0 Berkowitz Toeplitz coefficient is `1`. -/
@[simp] theorem berkowitzCoeff_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (k : Fin n) : berkowitzCoeff A k 0 = 1 :=
  rfl

/-- The degree-1 Berkowitz Toeplitz coefficient is `-A k k`. -/
@[simp] theorem berkowitzCoeff_one {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (k : Fin n) : berkowitzCoeff A k 1 = -A k k :=
  rfl

/-- Uniform `(n + 1) × (n + 1)` padded lower-triangular Berkowitz Toeplitz matrix at stage `k`,
nonzero only on rows `i ≤ n - k` and columns `j < n - k` with `j ≤ i`. -/
@[expose] def berkowitzMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of fun i j =>
    if j.val ≤ i.val ∧ i.val ≤ n - k.val ∧ j.val < n - k.val then
      berkowitzCoeff A k (i.val - j.val)
    else 0

/-- Entrywise evaluation of `berkowitzMatrix`. -/
@[simp] theorem berkowitzMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (k : Fin n) (i j : Fin (n + 1)) :
    berkowitzMatrix A k i j =
      if j.val ≤ i.val ∧ i.val ≤ n - k.val ∧ j.val < n - k.val then
        berkowitzCoeff A k (i.val - j.val)
      else 0 :=
  rfl

/-- Zero-padded `n × n` copy of `trailingSubMat A k`, supported strictly below row/column `k`. -/
def subMatPad {K : Type*} [Zero K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun u v => if k.val < u.val ∧ k.val < v.val then A u v else 0

/-- Entrywise evaluation of `subMatPad`. -/
theorem subMatPad_apply {K : Type*} [Zero K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (k u v : Fin n) :
    subMatPad A k u v = if k.val < u.val ∧ k.val < v.val then A u v else 0 := by
  rfl

/-! ### Contiguous block-zero embedding algebra -/

private theorem sum_fin_shift {p q : ℕ} (off : ℕ) (h : off + p ≤ q) (f : Fin q → K)
    (hf : ∀ x : Fin q, ¬ (off ≤ x.val ∧ x.val < off + p) → f x = 0) :
    ∑ x : Fin q, f x = ∑ a : Fin p, f ⟨off + a.val, by omega⟩ :=
  (Finset.sum_of_injOn (fun a : Fin p => (⟨off + a.val, by omega⟩ : Fin q))
    (fun _ _ _ _ heq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val heq)))
    (fun _ _ => Finset.mem_univ _)
    (fun x _ hx => hf x fun hxr => hx ⟨⟨x.val - off, by omega⟩, Finset.mem_univ _,
      Fin.ext (Nat.add_sub_of_le hxr.1)⟩)
    (fun _ _ => rfl)).symm

private def shiftMat {p q : ℕ} (off : ℕ) (_h : off + p ≤ q) (X : Matrix (Fin p) (Fin p) K) :
    Matrix (Fin q) (Fin q) K :=
  Matrix.of fun r c =>
    if hr : off ≤ r.val ∧ r.val < off + p then
      if hc : off ≤ c.val ∧ c.val < off + p then
        X ⟨r.val - off, by omega⟩ ⟨c.val - off, by omega⟩
      else 0
    else 0

private theorem shiftMat_apply_add {p q : ℕ} (off : ℕ) (h : off + p ≤ q)
    (X : Matrix (Fin p) (Fin p) K) (a b : Fin p) :
    shiftMat off h X ⟨off + a.val, by omega⟩ ⟨off + b.val, by omega⟩ = X a b := by
  rw [shiftMat, Matrix.of_apply,
    dite_eq_left ⟨Nat.le_add_right off a.val, Nat.add_lt_add_left a.isLt off⟩,
    dite_eq_left ⟨Nat.le_add_right off b.val, Nat.add_lt_add_left b.isLt off⟩]
  congr 1 <;> exact Fin.ext (Nat.add_sub_cancel_left ..)

private theorem shiftMat_mul {p q : ℕ} (off : ℕ) (h : off + p ≤ q)
    (X Y : Matrix (Fin p) (Fin p) K) :
    shiftMat off h (X * Y) = shiftMat off h X * shiftMat off h Y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : off ≤ r.val ∧ r.val < off + p
  · by_cases hc : off ≤ c.val ∧ c.val < off + p
    · rw [shiftMat, Matrix.of_apply, dite_eq_left hr, dite_eq_left hc, Matrix.mul_apply,
        Matrix.mul_apply, sum_fin_shift off h _ fun x hx => by
          simp only [shiftMat, Matrix.of_apply, dite_eq_right hx, mul_zero]]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [shiftMat, Matrix.of_apply, dite_eq_left hr, dite_eq_left (by simp only; omega),
        shiftMat, Matrix.of_apply, dite_eq_left (by simp only; omega), dite_eq_left hc]
      simp only [Nat.add_sub_cancel_left]
    · simp [shiftMat, hc, Matrix.mul_apply]
  · simp [shiftMat, hr, Matrix.mul_apply]

private theorem shiftMat_prod {p q : ℕ} (off : ℕ) (h : off + p ≤ q) :
    ∀ (L : List (Matrix (Fin p) (Fin p) K)), L ≠ [] →
      (L.map (shiftMat off h)).prod = shiftMat off h L.prod
  | [], hL => absurd rfl hL
  | [_], _ => by simp
  | _ :: Y :: ys, _ => by
    rw [List.map_cons, List.prod_cons, List.prod_cons,
      shiftMat_prod off h (Y :: ys) (List.cons_ne_nil _ _), ← shiftMat_mul]

private theorem shiftMat_pow {p q : ℕ} (off : ℕ) (h : off + p ≤ q)
    (X : Matrix (Fin p) (Fin p) K) :
    ∀ m, (shiftMat off h X) ^ (m + 1) = shiftMat off h (X ^ (m + 1))
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ (shiftMat off h X) (m + 1), pow_succ X (m + 1), shiftMat_pow off h X m,
      ← shiftMat_mul]

/-- Fixed-dimension padded-matrix identity for `berkowitzCoeff A k (m + 2)`: powering the `n × n`
zero-padded trailing submatrix `subMatPad A k` recovers the exact Berkowitz bilinear form. -/
theorem subMatPad_pow_mul {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (k : Fin n) (m : ℕ) :
    ∑ j : Fin n,
      ((Matrix.of fun (_ : Fin 1) (p : Fin n) => if k.val < p.val then A k p else 0) *
        (subMatPad A k) ^ m) 0 j * (if k.val < j.val then -A j k else 0) =
      berkowitzCoeff A k (m + 2) := by
  have hoff : k.val + 1 + (n - 1 - k.val) ≤ n := by omega
  have hiff (u : Fin n) : k.val < u.val ↔ k.val + 1 ≤ u.val ∧ u.val < k.val + 1 + (n - 1 - k.val) :=
    by omega
  have hlt (a : Fin (n - 1 - k.val)) : k.val < (⟨k.val + 1 + a.val, by omega⟩ : Fin n).val := by
    simp only
    omega
  cases m with
  | zero =>
    rw [pow_zero, Matrix.mul_one, berkowitzCoeff,
      sum_fin_shift (k.val + 1) hoff _ fun x hx => by
        rw [ite_eq_right (mt (hiff x).mp hx), mul_zero]]
    simp [Matrix.one_apply, -Fin.val_fin_lt, hlt]
  | succ m =>
    have hsub : subMatPad A k = shiftMat (k.val + 1) hoff (trailingSubMat A k) :=
      Matrix.ext fun u v => by
        simp only [subMatPad_apply, shiftMat, Matrix.of_apply, trailingSubMat_apply, ← hiff]
        split_ifs
        · congr 1 <;> exact Fin.ext (by dsimp only; omega)
        all_goals first | rfl | tauto
    rw [hsub, shiftMat_pow, berkowitzCoeff,
      sum_fin_shift (k.val + 1) hoff _ fun x hx => by
        rw [ite_eq_right (mt (hiff x).mp hx), mul_zero]]
    simp only [Matrix.mul_apply, Matrix.of_apply, hlt, ↓reduceIte, mul_neg, Finset.sum_neg_distrib]
    refine congrArg (-·) ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_fin_shift (k.val + 1) hoff _ fun x hx => by
      rw [ite_eq_right (mt (hiff x).mp hx), zero_mul], Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by
      rw [ite_eq_left (hlt a), shiftMat_apply_add]

/-! ### Cayley–Hamilton geometric adjugate series and Samuelson recurrence -/

private noncomputable def geomMat {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    Matrix (Fin m) (Fin m) K[X] :=
  ∑ j ∈ Finset.range k, (X : K[X]) ^ (k - 1 - j) • (M ^ j).map C

private theorem charmatrix_mul_geomMat {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (k : ℕ) :
    M.charmatrix * geomMat M k =
      (X : K[X]) ^ k • (1 : Matrix (Fin m) (Fin m) K[X]) - (M ^ k).map C := by
  induction k with
  | zero => simp [geomMat]
  | succ k ih =>
    have hsplit : geomMat M (k + 1) = (X : K[X]) • geomMat M k + (M ^ k).map C := by
      rw [geomMat, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_smul,
        geomMat, Finset.smul_sum]
      refine congrArg (· + _) (Finset.sum_congr rfl fun j hj => ?_)
      have := Finset.mem_range.mp hj
      rw [smul_smul, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
    have hch : M.charmatrix = (X : K[X]) • (1 : Matrix (Fin m) (Fin m) K[X]) - M.map C :=
      Matrix.ext fun _ _ => by simp [Matrix.charmatrix, Matrix.diagonal, Matrix.one_apply]
    have hpow : M.map C * (M ^ k).map C = (M ^ (k + 1)).map C :=
      pow_succ' M k ▸ (RingHom.mapMatrix (C : K →+* K[X]) |>.map_mul M (M ^ k)).symm
    rw [hsplit, Matrix.mul_add, Matrix.mul_smul, ih, hch, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.one_mul, hpow]
    simp only [smul_sub, smul_smul, ← pow_succ']
    exact sub_add_sub_cancel ..

private theorem adjugate_charmatrix_eq {m : ℕ} (M : Matrix (Fin m) (Fin m) K) :
    M.charmatrix.adjugate = ∑ k ∈ Finset.range (m + 1), C (M.charpoly.coeff k) • geomMat M k := by
  nontriviality K
  set S := ∑ k ∈ Finset.range (m + 1), C (M.charpoly.coeff k) • geomMat M k
  have hdeg : M.charpoly.natDegree = m := by
    simpa only [Fintype.card_fin] using M.charpoly_natDegree_eq_dim
  have hmul : M.charmatrix * S = M.charpoly • (1 : Matrix (Fin m) (Fin m) K[X]) := by
    rw [show S = _ from rfl, Matrix.mul_sum]
    simp_rw [Matrix.mul_smul, charmatrix_mul_geomMat, smul_sub, Finset.sum_sub_distrib,
      smul_smul, ← Finset.sum_smul]
    have hpoly : ∑ k ∈ Finset.range (m + 1), C (M.charpoly.coeff k) * X ^ k = M.charpoly :=
      (Polynomial.as_sum_range_C_mul_X_pow' (p := M.charpoly) (n := m + 1) (by omega)).symm
    have hCH : ∑ k ∈ Finset.range (m + 1), C (M.charpoly.coeff k) • (M ^ k).map C = 0 := by
      have hae := M.aeval_self_charpoly
      rw [Polynomial.aeval_eq_sum_range' (n := m + 1) (by omega)] at hae
      exact Matrix.ext fun i j => by
        simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.zero_apply,
          smul_eq_mul, map_sum, map_mul, map_zero] using congrArg C (congrFun (congrFun hae i) j)
    rw [hpoly, hCH, sub_zero]
  have hsmul : M.charpoly • S = M.charpoly • M.charmatrix.adjugate := by
    calc M.charpoly • S
        = (M.charmatrix.adjugate * M.charmatrix) * S := by
          rw [Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
          rfl
      _ = M.charmatrix.adjugate * (M.charpoly • 1) := by rw [Matrix.mul_assoc, hmul]
      _ = M.charpoly • M.charmatrix.adjugate := by rw [Matrix.mul_smul, Matrix.mul_one]
  exact (Matrix.ext fun i j => M.charpoly_monic.isRegular.left (congrFun (congrFun hsmul i) j)).symm

private theorem charpoly_block_eq {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    A.charpoly = (X - C (A 0 0)) * M.charpoly -
      ∑ k : Fin m, ∑ j : Fin m,
        C (A 0 k.succ) * M.charmatrix.adjugate k j * C (A j.succ 0) := by
  intro M
  let e : Fin 1 ⊕ Fin m ≃ Fin (m + 1) := finSumFinEquiv.trans (finCongr (Nat.add_comm 1 m))
  have he0 : e (Sum.inl 0) = 0 := Fin.ext (by simp [e])
  have hes (j : Fin m) : e (Sum.inr j) = j.succ := Fin.ext (by simp [e])
  let R : Matrix (Fin 1) (Fin m) K[X] := Matrix.of fun _ j => C (A 0 j.succ)
  let S : Matrix (Fin m) (Fin 1) K[X] := Matrix.of fun i _ => C (A i.succ 0)
  let D₁₁ : Matrix (Fin 1) (Fin 1) K[X] := Matrix.of fun _ _ => X - C (A 0 0)
  let Cblk := Matrix.fromBlocks D₁₁ (-R) (-S) M.charmatrix
  let L₁₁ : Matrix (Fin 1) (Fin 1) K[X] := M.charpoly • 1
  let L₁₂ : Matrix (Fin 1) (Fin m) K[X] := R * M.charmatrix.adjugate
  let L := Matrix.fromBlocks L₁₁ L₁₂ 0 (1 : Matrix (Fin m) (Fin m) K[X])
  have hdetC : Cblk.det = A.charpoly := by
    have hch : A.charmatrix.submatrix e e = Cblk := Matrix.ext fun a b => by
      rcases a with a | a <;> rcases b with b | b <;>
        simp [Cblk, D₁₁, R, S, M, Matrix.charmatrix, he0, hes, Matrix.diagonal,
          Fin.eq_zero, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
    rw [← hch, Matrix.charpoly]
    exact Matrix.det_reindex_self e.symm A.charmatrix
  have h12 : L₁₁ * (-R) + L₁₂ * M.charmatrix = 0 := by
    have h2 : L₁₂ * M.charmatrix = M.charpoly • R := by
      dsimp only [L₁₂]
      rw [Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
      rfl
    rw [h2, Matrix.mul_neg]
    simp [L₁₁]
  have hdet_prod : M.charpoly * A.charpoly = M.charpoly * (L₁₁ * D₁₁ + L₁₂ * (-S)) 0 0 := by
    have hprod : L * Cblk = Matrix.fromBlocks (L₁₁ * D₁₁ + L₁₂ * (-S)) 0 (-S) M.charmatrix := by
      rw [show L * Cblk = _ from Matrix.fromBlocks_multiply .., h12]
      simp
    have hdetL : L.det = M.charpoly := by simp [L, L₁₁, Matrix.det_fromBlocks_zero₂₁]
    conv_lhs =>
      rw [← hdetL, ← hdetC, ← Matrix.det_mul, hprod, Matrix.det_fromBlocks_zero₁₂,
        Matrix.det_fin_one, mul_comm]
    rfl
  have h11 : (L₁₁ * D₁₁ + L₁₂ * (-S)) 0 0 = (X - C (A 0 0)) * M.charpoly -
      ∑ k : Fin m, ∑ j : Fin m, C (A 0 k.succ) * M.charmatrix.adjugate k j * C (A j.succ 0) := by
    simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_apply, Matrix.mul_apply,
      L₁₁, L₁₂, D₁₁, R, S, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.of_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      sub_eq_add_neg, Finset.sum_mul]
    rw [mul_comm M.charpoly, Finset.sum_comm]
  exact M.charpoly_monic.isRegular.left (h11 ▸ hdet_prod)

/-- Samuelson's characteristic-polynomial coefficient recurrence for an `(m + 1) × (m + 1)` matrix
`A` in terms of its trailing `m × m` principal submatrix `A.submatrix Fin.succ Fin.succ` and
`berkowitzCoeff A 0`. -/
theorem samuelson_charpoly_coeff {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    {i : ℕ} (hi : i ≤ m + 1) :
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    A.charpoly.coeff (m + 1 - i) =
      ∑ j : Fin (m + 1),
        (if j.val ≤ i then berkowitzCoeff A 0 (i - j.val) else 0) *
          M.charpoly.coeff (m - j.val) := by
  nontriviality K
  intro M
  have hdegM : M.charpoly.natDegree = m := by
    simpa only [Fintype.card_fin] using M.charpoly_natDegree_eq_dim
  have hsub_eq : trailingSubMat A 0 = M := Matrix.ext fun _ _ => by
    simp only [trailingSubMat_apply, M]
    congr 1 <;> exact Fin.ext (by simp [Fin.succ, Nat.add_comm])
  have hpoly : A.charpoly = ∑ k ∈ Finset.range (m + 1), ∑ d ∈ Finset.range (k + 2),
      C (M.charpoly.coeff k * berkowitzCoeff A 0 d) * X ^ (k + 1 - d) := by
    have hM := (Polynomial.as_sum_range_C_mul_X_pow' (p := M.charpoly) (n := m + 1) (by omega)).symm
    have hbil : ∑ a : Fin m, ∑ b : Fin m,
        C (A 0 a.succ) * M.charmatrix.adjugate a b * C (A b.succ 0) =
        ∑ k ∈ Finset.range (m + 1), C (M.charpoly.coeff k) *
          ∑ j ∈ Finset.range k, C (-berkowitzCoeff A 0 (j + 2)) * X ^ (k - 1 - j) := by
      have hfi (x : Fin m) :
          (⟨(0 : Fin (m + 1)).val + 1 + x.val, by simp only [Fin.val_zero]; omega⟩ : Fin (m + 1)) =
            x.succ := Fin.ext (Nat.add_comm 1 x.val)
      rw [adjugate_charmatrix_eq M]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, geomMat, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [berkowitzCoeff, neg_neg, hsub_eq]
      simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [hfi, Matrix.map_apply, M]
      ac_rfl
    rw [charpoly_block_eq A, hbil]
    conv_lhs => arg 1; rw [← hM]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.sub_zero, Nat.add_sub_cancel,
      Nat.zero_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [berkowitzCoeff_zero, berkowitzCoeff_one, map_mul, map_neg, map_one, neg_mul,
      mul_neg, neg_neg, pow_succ']
    have htail : ∑ x ∈ Finset.range k,
        C (M.charpoly.coeff k) * C (berkowitzCoeff A 0 (x + 2)) * X ^ (k + 1 - (x + 2)) =
        ∑ j ∈ Finset.range k,
          C (M.charpoly.coeff k) * (C (berkowitzCoeff A 0 (j + 2)) * X ^ (k - 1 - j)) :=
      Finset.sum_congr rfl fun j _ => by
        rw [show k + 1 - (j + 2) = k - 1 - j by omega, mul_assoc]
    rw [htail]
    ring
  rw [hpoly, ← Polynomial.lcoeff_apply, map_sum, ← Finset.sum_range_reflect,
    Fin.sum_univ_eq_sum_range fun j =>
      (if j ≤ i then berkowitzCoeff A 0 (i - j) else 0) * M.charpoly.coeff (m - j)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [show m + 1 - 1 - j = m - j by omega, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  by_cases hle : j ≤ i
  · rw [ite_eq_left hle, Finset.sum_eq_single (i - j)]
    · rw [ite_eq_left (by omega), mul_comm]
    · exact fun d hd _ => ite_eq_right (by have := Finset.mem_range.mp hd; omega)
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  · rw [ite_eq_right hle, zero_mul]
    exact Finset.sum_eq_zero fun d hd =>
      ite_eq_right (by have := Finset.mem_range.mp hd; omega)

private theorem berkowitzCoeff_succ_eq {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (k : Fin m) :
    ∀ d, berkowitzCoeff A k.succ d = berkowitzCoeff (A.submatrix Fin.succ Fin.succ) k d
  | 0 => rfl
  | 1 => rfl
  | r + 2 => by
    let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
    have hdim : m + 1 - 1 - k.succ.val = m - 1 - k.val := by
      simp only [Fin.val_succ]
      omega
    have hpow : (trailingSubMat A k.succ) ^ r =
        ((trailingSubMat M k) ^ r).submatrix (finCongr hdim) (finCongr hdim) := by
      have hsub : trailingSubMat A k.succ =
          Matrix.reindexRingEquiv K (finCongr hdim).symm (trailingSubMat M k) :=
        Matrix.ext fun _ _ => by
          simp only [trailingSubMat_apply, Matrix.reindexRingEquiv, M]
          congr 1 <;> exact Fin.ext (by simp [Fin.succ]; omega)
      rw [hsub, ← map_pow]
      rfl
    have hidx (x : Fin (m + 1 - 1 - k.succ.val)) :
        (⟨k.succ.val + 1 + x.val, by omega⟩ : Fin (m + 1)) =
          (⟨k.val + 1 + (finCongr hdim x).val, by omega⟩ : Fin m).succ :=
      Fin.ext (by simp [Fin.succ]; omega)
    dsimp only [berkowitzCoeff]
    refine congrArg (-·) (Fintype.sum_equiv (finCongr hdim) _ _ fun a =>
      Fintype.sum_equiv (finCongr hdim) _ _ fun b => ?_)
    simp only [hpow, Matrix.submatrix_apply, M, hidx]

private theorem berkowitzMatrix_succ_eq_shiftMat {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (k : Fin m) :
    berkowitzMatrix A k.succ =
      shiftMat 0 (by omega : 0 + (m + 1) ≤ m + 2)
        (berkowitzMatrix (A.submatrix Fin.succ Fin.succ) k) := by
  refine Matrix.ext fun r c => ?_
  simp only [berkowitzMatrix_apply, shiftMat, Matrix.of_apply, Nat.zero_le, Nat.zero_add,
    true_and, Nat.sub_zero, show m + 1 - k.succ.val = m - k.val by simp [Fin.val_succ]]
  split_ifs <;> try exact berkowitzCoeff_succ_eq A k (r.val - c.val)
  all_goals first | rfl | omega

/-- Recursive column-0 Toeplitz block-product identity: for an `(m + 1) × (m + 1)` matrix `A`,
column `0` of `∏_{k = 0}^m berkowitzMatrix A k` convolves stage `0` against the trailing `m × m`
submatrix product. -/
theorem berkowitz_prod_succ_apply_zero {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (i : Fin (m + 2)) :
    ((List.ofFn (berkowitzMatrix A)).prod) i 0 =
      ∑ j : Fin (m + 1),
        (if j.val ≤ i.val then berkowitzCoeff A 0 (i.val - j.val) else 0) *
          ((List.ofFn (berkowitzMatrix (A.submatrix Fin.succ Fin.succ))).prod) j 0 := by
  let M : Matrix (Fin m) (Fin m) K := A.submatrix Fin.succ Fin.succ
  rw [List.ofFn_succ, List.prod_cons,
    show List.ofFn (fun k : Fin m => berkowitzMatrix A k.succ) =
      (List.ofFn (berkowitzMatrix M)).map (shiftMat 0 (by omega : 0 + (m + 1) ≤ m + 2)) by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun k => berkowitzMatrix_succ_eq_shiftMat A k)]
  cases m with
  | zero => simp [show i.val ≤ 1 by omega]
  | succ m' =>
    rw [shiftMat_prod 0 _ _ (by simp [List.ofFn_succ]), Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [shiftMat, Matrix.of_apply, Nat.zero_le, Nat.zero_add, true_and, Fin.val_last,
      lt_irrefl, ↓reduceDIte, mul_zero, add_zero, Fin.val_castSucc, Fin.is_lt, Fin.val_zero,
      Nat.zero_lt_succ, Nat.sub_zero, Fin.eta, Fin.mk_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [berkowitzMatrix_apply]
    simp [show i.val ≤ m' + 2 by omega, j.isLt, M]

end Algebraic

/-! ### Leibniz determinant magnitude bounds -/

/-- **Leibniz entry bound on integer determinants**: if `|A i j| ≤ M` for all `i, j`, then
`|A.det| ≤ (n * M) ^ n`. -/
theorem abs_det_le_pow_of_entries_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {M : ℕ}
    (hA : ∀ i j, |A i j| ≤ M) : |A.det| ≤ (n * M : ℤ) ^ n := by
  rw [Matrix.det_apply']
  calc |∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, A (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |(Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (M : ℤ) ^ n := Finset.sum_le_sum fun σ _ => by
        rw [abs_mul, Finset.abs_prod,
          show |(Equiv.Perm.sign σ : ℤ)| = 1 by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], one_mul]
        simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_prod, Nat.cast_pow,
          Int.natCast_natAbs] using (Nat.cast_le (α := ℤ)).mpr <|
          Finset.prod_le_pow_card Finset.univ (fun i => (A (σ i) i).natAbs) M fun i _ =>
            Int.ofNat_le.mp (by simpa only [Int.natCast_natAbs] using hA (σ i) i)
    _ = (n.factorial : ℤ) * (M : ℤ) ^ n := by
        simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]
    _ ≤ (n : ℤ) ^ n * (M : ℤ) ^ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow n)
          (pow_nonneg (Nat.cast_nonneg M) n)
    _ = (n * M : ℤ) ^ n := (mul_pow (n : ℤ) (M : ℤ) n).symm

/-- Exact two's-complement bit-width sufficient to hold `A.det` for every `n × n` matrix with
`b`-bit signed entries (`|A i j| ≤ 2 ^ b`): `W = n * (b + Nat.size (n + 1)) + 2`. -/
@[expose] def detWordWidth (n b : ℕ) : ℕ :=
  n * (b + Nat.size (n + 1)) + 2

/-- `detWordWidth n b ≥ 2` for all `n, b`. -/
theorem two_le_detWordWidth (n b : ℕ) : 2 ≤ detWordWidth n b := by
  dsimp only [detWordWidth]
  omega

scoped grind_pattern two_le_detWordWidth => detWordWidth n b

/-- For `1 ≤ n`, `b + 1 ≤ detWordWidth n b`. -/
theorem succ_le_detWordWidth {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : b + 1 ≤ detWordWidth n b := by
  have := Nat.size_pos.mpr (Nat.succ_pos n)
  dsimp only [detWordWidth]
  nlinarith

/-- For every `n × n` integer matrix with `|A i j| ≤ 2 ^ b`,
`|A.det| < 2 ^ (detWordWidth n b - 1)`. -/
theorem abs_det_lt_two_pow_detWordWidth {n b : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, |A i j| ≤ (2 ^ b : ℕ)) :
    |A.det| < (2 : ℤ) ^ (detWordWidth n b - 1) :=
  (abs_det_le_pow_of_entries_le hA).trans_lt (by
    exact_mod_cast (by
      have : n ≤ n + 1 := Nat.le_succ n
      have : ((n + 1).size + b) * n = n * (b + (n + 1).size) := by ring
      dsimp only [detWordWidth]
      nat_log : (n * 2 ^ b) ^ n < 2 ^ (detWordWidth n b - 1)))

/-! ### Two's-complement `ZMod (2 ^ W)` arithmetic -/

private def wordSum (f : ℕ → Bool) (W : ℕ) : ℕ :=
  ∑ l ∈ Finset.range W, (f l).toNat * 2 ^ l

/-- Signed two's-complement integer value of a `W`-bit little-endian function `f : ℕ → Bool`
(bit `W - 1` has weight `-2 ^ (W - 1)`). -/
@[expose] def signedVal (f : ℕ → Bool) (W : ℕ) : ℤ :=
  if W = 0 then 0
  else if f (W - 1) then ((∑ l ∈ Finset.range W, (f l).toNat * 2 ^ l : ℕ) : ℤ) - (2 : ℤ) ^ W
  else ((∑ l ∈ Finset.range W, (f l).toNat * 2 ^ l : ℕ) : ℤ)

/-- Signed two's-complement integer value of a `BitString W`. -/
@[expose] def twoComplementVal {W : ℕ} (v : BitString W) : ℤ :=
  signedVal (fun l => if hl : l < W then v ⟨l, hl⟩ else false) W

private theorem signedVal_eq_wordSum (f : ℕ → Bool) (W : ℕ) :
    signedVal f W =
      if W = 0 then 0
      else if f (W - 1) then (wordSum f W : ℤ) - (2 : ℤ) ^ W else (wordSum f W : ℤ) :=
  rfl

private theorem wordSum_succ (f : ℕ → Bool) (W : ℕ) :
    wordSum f (W + 1) = wordSum f W + (f W).toNat * 2 ^ W :=
  Finset.sum_range_succ ..

private theorem wordSum_congr {f g : ℕ → Bool} {W : ℕ} (h : ∀ l < W, f l = g l) :
    wordSum f W = wordSum g W :=
  Finset.sum_congr rfl fun l hl => by rw [h l (Finset.mem_range.mp hl)]

@[local simp] private theorem wordSum_false (W : ℕ) : wordSum (fun _ => false) W = 0 := by
  simp [wordSum]

private theorem wordSum_true (W : ℕ) : wordSum (fun _ => true) W = 2 ^ W - 1 := by
  induction W with
  | zero => simp [wordSum]
  | succ W ih =>
    simp only [wordSum_succ, ih, Bool.toNat_true, one_mul, pow_succ']
    have : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    omega

private theorem wordSum_one_at_zero {W : ℕ} (hW : 1 ≤ W) :
    wordSum (fun l => decide (l = 0)) W = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hW
  rw [show 1 + m = m + 1 by omega, wordSum, Finset.sum_range_succ']
  simp

private theorem wordSum_lt (f : ℕ → Bool) (W : ℕ) : wordSum f W < 2 ^ W := by
  induction W with
  | zero => simp [wordSum]
  | succ W ih =>
    rw [wordSum_succ, pow_succ']
    cases f W <;> simp <;> omega

private theorem wordSum_eq_equivFin {W : ℕ} (v : BitString W) :
    wordSum (fun l => if hl : l < W then v ⟨l, hl⟩ else false) W =
      (BitString.equivFin W v : ℕ) := by
  rw [BitString.val_equivFin_eq_sum, wordSum,
    ← Fin.sum_univ_eq_sum_range (fun l => (if hl : l < W then v ⟨l, hl⟩ else false).toNat * 2 ^ l)]
  exact Finset.sum_congr rfl fun _ _ => by simp

/-- `signedVal` depends only on bits strictly below `W`. -/
theorem signedVal_congr {f g : ℕ → Bool} {W : ℕ} (h : ∀ l < W, f l = g l) :
    signedVal f W = signedVal g W := by
  rw [signedVal_eq_wordSum, signedVal_eq_wordSum]
  by_cases hW : W = 0
  · simp [hW]
  · rw [ite_eq_right hW, ite_eq_right hW, h (W - 1) (by omega), wordSum_congr h]

/-- The all-`false` `W`-bit word has signed value `0`. -/
@[simp] theorem signedVal_false (W : ℕ) : signedVal (fun _ => false) W = 0 := by
  simp [signedVal_eq_wordSum]

/-- The `W`-bit word with only bit `0` set has signed value `1` whenever `2 ≤ W`. -/
theorem signedVal_one_at_zero {W : ℕ} (hW : 2 ≤ W) :
    signedVal (fun l => decide (l = 0)) W = 1 := by
  rw [signedVal_eq_wordSum, ite_eq_right (by omega),
    ite_eq_right (by simp only [decide_eq_true_eq]; omega), wordSum_one_at_zero (by omega)]
  rfl

/-- The all-`true` `W`-bit word has signed value `-1` whenever `1 ≤ W`. -/
theorem signedVal_true {W : ℕ} (hW : 1 ≤ W) :
    signedVal (fun _ => true) W = -1 := by
  rw [signedVal_eq_wordSum, ite_eq_right (by omega), ite_eq_left rfl, wordSum_true,
    Nat.cast_sub (Nat.one_le_two_pow (n := W))]
  push_cast
  ring

/-- Range bounds of a `W`-bit two's-complement integer for `1 ≤ W`:
`-2 ^ (W - 1) ≤ signedVal f W < 2 ^ (W - 1)`. -/
theorem signedVal_bounds (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    -((2 : ℤ) ^ (W - 1)) ≤ signedVal f W ∧ signedVal f W < (2 : ℤ) ^ (W - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hW
  rw [show 1 + m = m + 1 by omega]
  have hltZ : (wordSum f m : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast wordSum_lt f m
  rw [signedVal_eq_wordSum, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel, wordSum_succ,
    pow_succ']
  cases f m <;> simp <;> omega

private theorem signedVal_zmod_eq (f : ℕ → Bool) (W : ℕ) :
    (signedVal f W : ZMod (2 ^ W)) = (wordSum f W : ZMod (2 ^ W)) := by
  rw [signedVal_eq_wordSum]
  by_cases hW : W = 0
  · subst hW
    simp [wordSum]
  · rw [ite_eq_right hW]
    split_ifs
    · push_cast
      rw [show ((2 : ZMod (2 ^ W)) ^ W) = 0 by exact_mod_cast ZMod.natCast_self (2 ^ W), sub_zero]
    · simp

/-- **Exact two's-complement recovery from `ZMod (2 ^ W)`**: if `|z| < 2 ^ (W - 1)` and
`BitString.equivFin W v ≡ z (mod 2 ^ W)`, then `twoComplementVal v = z`. -/
theorem twoComplementVal_eq_of_zmod_eq {W : ℕ} {v : BitString W} {z : ℤ} (hW : 1 ≤ W)
    (hz : |z| < (2 : ℤ) ^ (W - 1))
    (hmod : ((BitString.equivFin W v : ℕ) : ZMod (2 ^ W)) = (z : ZMod (2 ^ W))) :
    twoComplementVal v = z := by
  dsimp only [twoComplementVal]
  rw [← wordSum_eq_equivFin v] at hmod
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ z (2 ^ W)).mp
    ((signedVal_zmod_eq _ W).trans hmod)
  obtain ⟨hlo, hhi⟩ := signedVal_bounds (fun l => if hl : l < W then v ⟨l, hl⟩ else false) hW
  obtain ⟨hzlo, hzhi⟩ := abs_lt.mp hz
  have hpow : ((2 ^ W : ℕ) : ℤ) = 2 * (2 : ℤ) ^ (W - 1) := by
    push_cast
    rw [← pow_succ', Nat.sub_add_cancel hW]
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (W - 1) := by positivity
  rw [hpow] at hk
  have : k = 0 := by nlinarith
  nlinarith

/-- Sign-extending a `(b + 1)`-bit two's-complement word `x` to `W ≥ b + 1` bits preserves its value
in `ZMod (2 ^ W)`. -/
theorem equivFin_signExt_zmod (x : ℕ → Bool) {b W : ℕ} (hbW : b + 1 ≤ W) :
    ((BitString.equivFin W (fun l : Fin W => x (min l.val b)) : ℕ) : ZMod (2 ^ W)) =
      (signedVal x (b + 1) : ZMod (2 ^ W)) := by
  rw [← wordSum_eq_equivFin, wordSum_congr (g := fun l => x (min l b)) fun l hl => by simp [hl],
    ← signedVal_zmod_eq]
  congr 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hbW
  clear hbW
  induction k with
  | zero => exact signedVal_congr fun l hl => by rw [Nat.min_eq_left (by omega)]
  | succ k ih =>
    rw [← ih, show b + 1 + (k + 1) = (b + 1 + k) + 1 by omega]
    simp only [signedVal_eq_wordSum, Nat.succ_ne_zero, show b + 1 + k ≠ 0 by omega, ↓reduceIte,
      Nat.add_sub_cancel, wordSum_succ, pow_succ', show min (b + 1 + k) b = b by omega,
      show min (b + 1 + k - 1) b = b by omega]
    cases x b
    · simp
    · simp
      ring

/-- The `BitString W` with only bit `0` set evaluates to `1` in `ZMod (2 ^ W)` for `1 ≤ W`. -/
theorem equivFin_one_zmod {W : ℕ} (hW : 1 ≤ W) :
    ((BitString.equivFin W (fun l : Fin W => decide (l.val = 0)) : ℕ) : ZMod (2 ^ W)) = 1 := by
  rw [← wordSum_eq_equivFin,
    wordSum_congr (g := fun l => decide (l = 0)) (fun l hl => by simp [hl]),
    wordSum_one_at_zero hW, Nat.cast_one]

/-- Signed `W`-bit zero test: `signedVal f W = 0 ↔ ∀ l < W, f l = false` when `1 ≤ W`. -/
theorem signedVal_eq_zero_iff (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    signedVal f W = 0 ↔ ∀ l < W, f l = false := by
  have hltZ : (wordSum f W : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast wordSum_lt f W
  have hw0 : wordSum f W = 0 ↔ ∀ l < W, f l = false := by
    rw [wordSum, Finset.sum_eq_zero_iff]
    refine ⟨fun h l hl => ?_, fun h l hl => by rw [h l (Finset.mem_range.mp hl)]; simp⟩
    have hb := (Nat.mul_eq_zero.mp (h l (Finset.mem_range.mpr hl))).resolve_right
      (pow_ne_zero l two_ne_zero)
    cases hf : f l <;> simp [hf] at hb ⊢
  rw [signedVal_eq_wordSum, ite_eq_right (by omega : W ≠ 0)]
  cases htop : f (W - 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_eq_zero, hw0]
  · simp only [↓reduceIte]
    exact ⟨fun _ => by omega, fun hall => by have := hall (W - 1) (by omega); simp [htop] at this⟩

/-- Signed `W`-bit parity test: `signedVal f W % 2 ≠ 0 ↔ f 0 = true` when `1 ≤ W`. -/
theorem signedVal_mod_two_ne_zero_iff (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    signedVal f W % 2 ≠ 0 ↔ f 0 = true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hW
  obtain ⟨q, hq⟩ : 2 ∣ ∑ k ∈ Finset.range m, (f (k + 1)).toNat * 2 ^ (k + 1) :=
    Finset.dvd_sum fun k _ => by
      rw [pow_succ']
      exact dvd_mul_of_dvd_right (dvd_mul_right 2 _) _
  rw [show 1 + m = m + 1 by omega, signedVal_eq_wordSum, ite_eq_right (Nat.succ_ne_zero m),
    wordSum, Finset.sum_range_succ', hq, pow_zero, mul_one, pow_succ']
  split_ifs <;> push_cast <;> cases f 0 <;> simp

/-- Signed `W`-bit nonnegativity test: `0 ≤ signedVal f W ↔ f (W - 1) = false` when `1 ≤ W`. -/
theorem signedVal_nonneg_iff (f : ℕ → Bool) {W : ℕ} (hW : 1 ≤ W) :
    0 ≤ signedVal f W ↔ f (W - 1) = false := by
  have hltZ : (wordSum f W : ℤ) < (2 : ℤ) ^ W := by exact_mod_cast wordSum_lt f W
  rw [signedVal_eq_wordSum, ite_eq_right (by omega : W ≠ 0)]
  cases f (W - 1)
  · simp [Nat.cast_nonneg]
  · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
    omega

/-! ### Matrix decoders and canonical determinant decision languages -/

/-- Decode an `n × n` `{0, 1}` matrix over `ℤ` from a row-major bitstring `w` (defaulting
out-of-range bits to `false`). -/
@[expose] def decodeBoolMat (n : ℕ) (w : List Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if w.getD (i.val * n + j.val) false then 1 else 0

/-- Entrywise evaluation of `decodeBoolMat`. -/
theorem decodeBoolMat_apply (n : ℕ) (w : List Bool) (i j : Fin n) :
    decodeBoolMat n w i j = if w.getD (i.val * n + j.val) false then 1 else 0 :=
  rfl

/-- Decode an `n × n` signed integer matrix with `(b + 1)`-bit two's-complement entries
(`[-2^b, 2^b - 1]`) from a row-major bitstring `w` of length `n * n * (b + 1)`. -/
@[expose] def decodeSignedMat (n b : ℕ) (w : List Bool) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    signedVal (fun l => w.getD ((i.val * n + j.val) * (b + 1) + l) false) (b + 1)

/-- Entrywise evaluation of `decodeSignedMat`. -/
theorem decodeSignedMat_apply (n b : ℕ) (w : List Bool) (i j : Fin n) :
    decodeSignedMat n b w i j =
      signedVal (fun l => w.getD ((i.val * n + j.val) * (b + 1) + l) false) (b + 1) :=
  rfl

/-- Dimension extractor for `n * n * (n + 1)`-bit integer matrices: returns the largest `n` with
`n * n * (n + 1) ≤ L`. -/
@[expose] def intMatDim (L : ℕ) : ℕ :=
  (List.range L).countP fun i => decide ((i + 1) * (i + 1) * (i + 2) ≤ L)

/-- Upper bound `intMatDim L ≤ L + 1`. -/
theorem intMatDim_le_succ (L : ℕ) : intMatDim L ≤ L + 1 :=
  (List.countP_le_length.trans_eq (List.length_range (n := L))).trans (Nat.le_succ L)

/-- Exact recovery `intMatDim (N * N * (N + 1)) = N`. -/
theorem intMatDim_exact (N : ℕ) : intMatDim (N * N * (N + 1)) = N := by
  set L := N * N * (N + 1)
  have hNL : N ≤ L := by
    cases N with
    | zero => exact le_rfl
    | succ _ =>
      dsimp only [L]
      nlinarith
  rw [intMatDim, show List.range L = List.range N ++ (List.range (L - N)).map (N + ·) by
    conv_lhs => rw [show L = N + (L - N) by omega]
    exact List.range_add, List.countP_append,
    List.countP_eq_length.mpr fun i hi => by
      have := List.mem_range.mp hi
      exact decide_eq_true (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)),
    List.countP_eq_zero.mpr fun i hi => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      have hlt : L < (N + j + 1) * (N + j + 1) * (N + j + 2) :=
        (Nat.mul_le_mul_right (N + 1) (Nat.mul_le_mul (by omega) (by omega))).trans_lt
          (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
      exact fun h => not_le_of_gt hlt (of_decide_eq_true h),
    List.length_range, Nat.add_zero]

/-- **Boolean `{0, 1}` matrix singularity language** (`L = n * n` slices): accepts a length-`L`
bitstring iff `L = n * n` and the decoded `{0, 1}` integer matrix has determinant `0`. -/
@[expose] def boolMatDetZero : Language Bool :=
  {w | Nat.sqrt w.length * Nat.sqrt w.length = w.length ∧
    (decodeBoolMat (Nat.sqrt w.length) w).det = 0}

/-- **Boolean `{0, 1}` matrix determinant parity language** (`L = n * n` slices): accepts iff
`L = n * n` and `(decodeBoolMat n w).det` is odd. -/
@[expose] def boolMatDetOdd : Language Bool :=
  {w | Nat.sqrt w.length * Nat.sqrt w.length = w.length ∧
    (decodeBoolMat (Nat.sqrt w.length) w).det % 2 ≠ 0}

/-- **Fixed-width `b`-bit signed integer matrix singularity language** (`L = n * n * (b + 1)`
slices): accepts iff `L = n * n * (b + 1)` and `(decodeSignedMat n b w).det = 0`. -/
@[expose] def signedMatDetZero (b : ℕ) : Language Bool :=
  {w | let q := w.length / (b + 1)
       let n := Nat.sqrt q
       n * n * (b + 1) = w.length ∧ (decodeSignedMat n b w).det = 0}

/-- **Fixed-width `b`-bit signed integer matrix nonnegativity language** (`L = n * n * (b + 1)`
slices): accepts iff `L = n * n * (b + 1)` and `0 ≤ (decodeSignedMat n b w).det`. -/
@[expose] def signedMatDetNonneg (b : ℕ) : Language Bool :=
  {w | let q := w.length / (b + 1)
       let n := Nat.sqrt q
       n * n * (b + 1) = w.length ∧ 0 ≤ (decodeSignedMat n b w).det}

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix singularity language**
(`L = n * n * (n + 1)` slices): accepts iff `L = n * n * (n + 1)` and
`(decodeSignedMat n n w).det = 0`. -/
@[expose] def intMatDetZero : Language Bool :=
  {w | let n := intMatDim w.length
       n * n * (n + 1) = w.length ∧ (decodeSignedMat n n w).det = 0}

/-- **Full polynomial-bitwidth (`n`-bit entries) signed integer matrix determinant sign language**
(`L = n * n * (n + 1)` slices): accepts iff `L = n * n * (n + 1)` and
`0 ≤ (decodeSignedMat n n w).det`. -/
@[expose] def intMatDetNonneg : Language Bool :=
  {w | let n := intMatDim w.length
       n * n * (n + 1) = w.length ∧ 0 ≤ (decodeSignedMat n n w).det}

end Cslib.Circuits.Boolean.Berkowitz
