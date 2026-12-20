/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.Projection
public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import Mathlib.LinearAlgebra.Matrix.Permanent
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaOps
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Tactic.FinIndex

/-!
# Characteristic-free projections of `IMM`, the determinant, and the permanent

This module provides four algebraic projection bridges that work over every commutative ring or
semiring `K` (in particular over fields of every positive characteristic `p > 0`, including `p = 2`
and odd primes, as well as characteristic `0`):

1. **Branching programs as permanents
   (`Matrix.eq_permanent_submatrix_add_one_of_eq_single_add_vecMul`,
   `Cslib.Circuits.Arithmetic.IsSubstABP.isProjection_permanent`)**: the permanent analogue of
   `Cslib.ForMathlib.Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul`. For any strictly
   upper-triangular matrix `N` on `Fin (m + 1)` with path-sum vector `q = Pi.single 0 1 + q ᵥ* N`,
   the last entry `q (Fin.last m)` equals the permanent of the upper-Hessenberg matrix
   `(N + 1).submatrix Fin.castSucc Fin.succ`, with `1`s on the subdiagonal and no sign factors.
2. **Identity-matrix `0/1` truncation of `IMM` (`Cslib.Circuits.Arithmetic.immTruncSubst`,
   `Cslib.Circuits.Arithmetic.projection_immTruncSubst`,
   `Cslib.Circuits.Arithmetic.isProjection_imm_of_le`)**: for any `d' ≤ d`, setting the trailing
   `d - d'` generic `n × n` matrices to the identity matrix `I_n` projects `IMM_{n,d}` onto
   `IMM_{n,d'}`.
3. **Layered ABP realization of `IMM_{n,d}` (`Cslib.Circuits.Arithmetic.isSubstABP_imm`,
   `Cslib.Circuits.Arithmetic.isProjection_imm_det`,
   `Cslib.Circuits.Arithmetic.isProjection_imm_permanent`)**: for `1 ≤ d` and `[NeZero n]`,
   `IMM_{n,d}` is computed by a specialization branching program on `(d - 1) * n + 2` vertices and
   is therefore a projection of both `(genericMatrix K ((d - 1) * n + 1)).det` and
   `(genericMatrix K ((d - 1) * n + 1)).permanent`.
4. **Formula projection pullback (`Cslib.Circuits.Arithmetic.SPFormula.exists_of_isProjection`)**:
   any projection `Q` of a polynomial computed by `F : SPFormula K N` is computed by a formula of
   no larger `nodeCount` and no larger `productDepth`.

## Main definitions

* `Cslib.Circuits.Arithmetic.immTruncSubst`: the `0/1` substitution sending the last `d - d'`
  matrices of `IMM_{n,d}` to the identity matrix.

## Main results

* `Matrix.eq_permanent_submatrix_add_one_of_eq_single_add_vecMul`: path-sum value of an acyclic
  branching program as a permanent over any commutative semiring.
* `Cslib.Circuits.Arithmetic.IsSubstABP.isProjection_permanent`: specialization branching programs
  give projections of the generic permanent in every characteristic (including `2`).
* `Cslib.Circuits.Arithmetic.projection_immTruncSubst`,
  `Cslib.Circuits.Arithmetic.isProjection_imm_of_le`: `0/1` truncation of `IMM_{n,d}` to
  `IMM_{n,d'}`.
* `Cslib.Circuits.Arithmetic.isSubstABP_imm`,
  `Cslib.Circuits.Arithmetic.isProjection_imm_det`,
  `Cslib.Circuits.Arithmetic.isProjection_imm_permanent`: `IMM_{n,d}` as a projection of the
  `((d - 1) * n + 1) × ((d - 1) * n + 1)` generic determinant and permanent.
* `Cslib.Circuits.Arithmetic.SPFormula.exists_of_isProjection`: projection pullback for
  `SPFormula` preserving `nodeCount` and `productDepth`.

## References

* [N. Limaye, S. Srinivasan, S. Tavenas, *Superpolynomial lower bounds against low-depth algebraic
  circuits*][LimayeSrinivasanTavenas2021]
* [L. G. Valiant, *Completeness classes in algebra*][Valiant1979Algebra]
-/

public section

open MvPolynomial
open scoped Matrix

/-! ### Branching programs as permanents -/

namespace Matrix

variable {R : Type*} [CommSemiring R]

/-- Restricting a strictly upper-triangular path-sum recurrence to any leading prefix
`Fin (k + 1)`. -/
private theorem prefix_eq_single_add_vecMul {m k : ℕ} (hk : k ≤ m)
    (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (hN : ∀ i j, j ≤ i → N i j = 0)
    {q : Fin (m + 1) → R} (hq : q = Pi.single 0 1 + q ᵥ* N) :
    (q ∘ Fin.castLE (Nat.succ_le_succ hk)) =
      Pi.single 0 1 + (q ∘ Fin.castLE (Nat.succ_le_succ hk)) ᵥ*
        N.submatrix (Fin.castLE (Nat.succ_le_succ hk)) (Fin.castLE (Nat.succ_le_succ hk)) := by
  induction m, hk using Nat.le_induction with
  | base => exact hq
  | succ m hk ih =>
    refine ih (N.submatrix Fin.castSucc Fin.castSucc) (fun _ _ hba => hN _ _ hba)
      (q := q ∘ Fin.castSucc) (funext fun x => ?_)
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, Pi.single_apply,
      hN (Fin.last (m + 1)) x.castSucc (Fin.le_last _)] using congrFun hq x.castSucc

/-- Deleting row `i` and the last column from the upper-Hessenberg matrix
`(N + 1).submatrix Fin.castSucc Fin.succ` leaves the same permanent as the leading `i × i`
upper-Hessenberg block. -/
private theorem permanent_hessenberg_minor :
    ∀ {m : ℕ} (N : Matrix (Fin (m + 2)) (Fin (m + 2)) R) (_hN : ∀ a b, b ≤ a → N a b = 0)
      (i : Fin (m + 1)),
      (((N + 1).submatrix Fin.castSucc Fin.succ).submatrix i.succAbove Fin.castSucc).permanent =
        ((N.submatrix (Fin.castLE (by omega : i.val + 1 ≤ m + 2))
          (Fin.castLE (by omega : i.val + 1 ≤ m + 2)) + 1).submatrix
          Fin.castSucc Fin.succ).permanent
  | m, N, hN, i => i.lastCases (congrArg Matrix.permanent <| Matrix.ext fun _ _ => by
      simp only [submatrix_apply, Fin.succAbove_last, Matrix.add_apply]
      exact congrArg (N _ _ + ·) (by simp [Matrix.one_apply, Fin.ext_iff])) fun j => by
    cases m with
    | zero => exact j.elim0
    | succ m' =>
      set M := ((N + 1).submatrix Fin.castSucc Fin.succ).submatrix j.castSucc.succAbove Fin.castSucc
      have hlast (c : Fin (m' + 1)) : M (Fin.last m') c = if c = Fin.last m' then 1 else 0 := by
        simp [M, show j.castSucc.succAbove (Fin.last m') = Fin.last (m' + 1) by
            fin_index [Fin.succAbove],
          hN _ _ (show c.castSucc.succ ≤ (Fin.last (m' + 1)).castSucc by fin_index),
          Matrix.one_apply, Fin.ext_iff, eq_comm]
      rw [permanent_succ_row M (Fin.last m')]
      simp only [hlast, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, Fin.succAbove_last]
      rw [show M.submatrix Fin.castSucc Fin.castSucc =
          (((N.submatrix Fin.castSucc Fin.castSucc) + 1).submatrix Fin.castSucc Fin.succ).submatrix
            j.succAbove Fin.castSucc from Matrix.ext fun r c => by
          simp [M, show j.castSucc.succAbove r.castSucc = (j.succAbove r).castSucc by
            fin_index [Fin.succAbove], Matrix.one_apply, Fin.ext_iff]]
      exact permanent_hessenberg_minor
        (N.submatrix Fin.castSucc Fin.castSucc) (fun _ _ hba => hN _ _ hba) j

/-- **Branching programs as permanents.** Let `N` be a strictly upper-triangular matrix on
`Fin (m + 1)` over any commutative semiring `R`, with path-sum vector `q = Pi.single 0 1 + q ᵥ* N`.
Then `q (Fin.last m)` equals the permanent of `(N + 1).submatrix Fin.castSucc Fin.succ`. -/
theorem eq_permanent_submatrix_add_one_of_eq_single_add_vecMul :
    ∀ {m : ℕ} (N : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (_hN : ∀ i j, j ≤ i → N i j = 0)
      {q : Fin (m + 1) → R} (_hq : q = Pi.single 0 1 + q ᵥ* N),
      q (Fin.last m) = ((N + 1).submatrix Fin.castSucc Fin.succ).permanent
  | 0, N, hN, q, hq => by
    simpa [Matrix.vecMul, dotProduct, hN 0 0 le_rfl, permanent_isEmpty] using congrFun hq 0
  | m + 1, N, hN, q, hq => by
    rw [show q (Fin.last (m + 1)) =
          ∑ i : Fin (m + 1), q i.castSucc * N i.castSucc (Fin.last (m + 1)) by
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_castSucc, hN _ _ le_rfl,
          Pi.single_eq_of_ne (show (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 by fin_index)] using
          congrFun hq (Fin.last (m + 1)),
      Cslib.ForMathlib.Matrix.permanent_succ_column _ (Fin.last m)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show q i.castSucc =
          (q ∘ Fin.castLE (by omega : i.val + 1 ≤ m + 2)) (Fin.last i.val) from rfl,
      eq_permanent_submatrix_add_one_of_eq_single_add_vecMul (m := i.val)
        (N.submatrix (Fin.castLE (by omega)) (Fin.castLE (by omega))) (fun _ _ hba => hN _ _ hba)
        (prefix_eq_single_add_vecMul (by omega : i.val ≤ m + 1) N hN hq),
      ← permanent_hessenberg_minor N hN i]
    simp [mul_comm]

end Matrix

namespace Cslib.Circuits.Arithmetic

/-! ### Permanent projections from specialization branching programs -/

/-- A specialization branching program of size `k + 1` gives a projection of the
`(k + 1) × (k + 1)` generic permanent over every commutative ring `K` (including char `2`). -/
theorem IsSubstABP.isProjection_permanent {K : Type*} [CommRing K] {σ : Type*} {k : ℕ}
    {P : MvPolynomial σ K} (h : IsSubstABP k P) :
    IsProjection P (genericMatrix K (k + 1)).permanent := by
  obtain ⟨N, q, hM, hN, hq, rfl⟩ := isSubstABP_iff.mp h
  refine isProjection_permanent_iff_exists_isSubstMatrix.mpr
    ⟨(N + 1).submatrix Fin.castSucc Fin.succ, fun a b => ?_,
      (Matrix.eq_permanent_submatrix_add_one_of_eq_single_add_vecMul N hN hq).symm⟩
  by_cases hab : a.castSucc = b.succ
  · simp [hab, hN b.succ b.succ le_rfl]
  · simpa [Matrix.one_apply_ne hab] using hM a.castSucc b.succ

/-! ### `0/1` identity-matrix truncation of `IMM_{n,d}` -/

section Truncation

/-- The `0/1` substitution sending the first `d'` generic matrices of `IMM_{n,d}` to the variables
of `IMM_{n,d'}` and the trailing `d - d'` matrices to the identity matrix `I_n`. -/
@[expose] def immTruncSubst (K : Type*) [Zero K] [One K] (n d' d : ℕ) :
    Fin d × Fin n × Fin n → (Fin d' × Fin n × Fin n) ⊕ K
  | (i, a, c) =>
    if h : (i : ℕ) < d' then Sum.inl (⟨i, h⟩, a, c)
    else Sum.inr (if a = c then 1 else 0)

/-- Matrix-product identity for truncating a list of generic matrices padded by identities. -/
private theorem list_prod_ofFn_trunc {K : Type*} [CommSemiring K] {n d' d : ℕ} (hd : d' ≤ d) :
    (List.ofFn fun i : Fin d =>
        if h : (i : ℕ) < d' then immMatrix K n d' ⟨i, h⟩ else 1).prod =
      (List.ofFn (immMatrix K n d')).prod := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ d hd ih =>
    rw [List.ofFn_succ']
    simp [show ¬ d < d' by omega, ih]

/-- **Identity-matrix `0/1` truncation of `IMM`.** Over any commutative semiring `K`, setting the
last `d - d'` matrices of `IMM_{n,d}` to `I_n` yields `IMM_{n,d'}`. -/
theorem projection_immTruncSubst {K : Type*} [CommSemiring K] {n d' d : ℕ} [NeZero n]
    (hd : d' ≤ d) :
    projection (immTruncSubst K n d' d) (imm K n d) = imm K n d' := by
  change ((projection (immTruncSubst K n d' d)).mapMatrix
    (List.ofFn (immMatrix K n d)).prod) 0 0 = _
  rw [map_list_prod, List.map_ofFn, imm, ← list_prod_ofFn_trunc hd]
  refine congrFun (congrFun ?_ 0) 0
  congr 2
  funext i
  ext a c
  by_cases h : (i : ℕ) < d' <;> simp [immMatrix, immTruncSubst, h, Matrix.one_apply, apply_ite]

/-- For `d' ≤ d`, `IMM_{n,d'}` is a `0/1` projection of `IMM_{n,d}` over any commutative
semiring `K`. -/
theorem isProjection_imm_of_le {K : Type*} [CommSemiring K] {n d' d : ℕ} [NeZero n] (hd : d' ≤ d) :
    IsProjection (imm K n d') (imm K n d) :=
  ⟨immTruncSubst K n d' d, projection_immTruncSubst hd⟩

end Truncation

/-! ### Layered specialization branching program for `IMM_{n,d}` -/

section IMMABP

variable {K : Type*} [CommRing K]

/-- Prefix matrix product of the first `L` generic matrices of `IMM_{n, d' + 1}`, padded with
identity matrices for indices `≥ d' + 1`. -/
private noncomputable def immPrefixProd (n d' L : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (d' + 1) × Fin n × Fin n) K) :=
  (List.ofFn fun j : Fin L =>
    if h : j.val < d' + 1 then immMatrix K n (d' + 1) ⟨j.val, h⟩ else 1).prod

private theorem immPrefixProd_succ {n d' L : ℕ} (hL : L < d' + 1) :
    immPrefixProd (K := K) n d' (L + 1) =
      immPrefixProd (K := K) n d' L * immMatrix K n (d' + 1) ⟨L, hL⟩ := by
  simp only [immPrefixProd, List.ofFn_succ', List.prod_concat, Fin.val_last, dite_eq_left hL]
  rfl

/-- Structured vertices of the layered branching program for `IMM_{n, d' + 2}`: source,
`d' + 1` intermediate layers of width `n`, and sink. -/
private abbrev IMMVertex (n d' : ℕ) := Fin 1 ⊕ (Fin (d' + 1) × Fin n) ⊕ Fin 1

/-- Topological numbering of `IMMVertex n d'` into `Fin ((d' + 1) * n + 2)` sending source to `0`,
layer `(l, u)` to `1 + (u + n * l)`, and sink to `Fin.last ((d' + 1) * n + 1)`. -/
private def immVertexEquiv (n d' : ℕ) : IMMVertex n d' ≃ Fin ((d' + 1) * n + 2) :=
  ((Equiv.refl (Fin 1)).sumCongr (finProdFinEquiv.sumCongr (Equiv.refl (Fin 1)))).trans <|
    (Equiv.sumCongr (Equiv.refl (Fin 1)) finSumFinEquiv).trans <|
      finSumFinEquiv.trans (finCongr (by omega))

/-- Adjacency matrix of the layered specialization branching program for `IMM_{n, d' + 2}`. -/
private noncomputable def immVertexMat (K : Type*) [CommRing K] (n d' : ℕ) [NeZero n] :
    Matrix (IMMVertex n d') (IMMVertex n d') (MvPolynomial (Fin (d' + 2) × Fin n × Fin n) K) :=
  Matrix.of fun x y => match x, y with
    | .inl _, .inr (.inl (l, v)) =>
      if l.val = 0 then X (⟨0, Nat.succ_pos _⟩, (0 : Fin n), v) else 0
    | .inr (.inl (l₁, u)), .inr (.inl (l₂, v)) =>
      if l₁.val + 1 = l₂.val then X (⟨l₂.val, by omega⟩, u, v) else 0
    | .inr (.inl (l, u)), .inr (.inr _) =>
      if l.val = d' then X (Fin.last (d' + 1), u, (0 : Fin n)) else 0
    | _, _ => 0

/-- Path-sum vector of the layered branching program for `IMM_{n, d' + 2}`. -/
private noncomputable def immVertexPath (K : Type*) [CommRing K] (n d' : ℕ) [NeZero n] :
    IMMVertex n d' → MvPolynomial (Fin (d' + 2) × Fin n × Fin n) K
  | .inl _ => 1
  | .inr (.inl (l, v)) => immPrefixProd (K := K) n (d' + 1) (l.val + 1) 0 v
  | .inr (.inr _) => imm K n (d' + 2)

private theorem isSubstMatrix_immVertexMat (n d' : ℕ) [NeZero n] :
    IsSubstMatrix (immVertexMat K n d') := by
  rintro (i | ⟨l₁, u⟩ | i) (j | ⟨l₂, v⟩ | j) <;>
    simp only [immVertexMat, Matrix.of_apply] <;>
    (try split_ifs) <;> first | exact .X _ | exact .zero

private theorem immVertexMat_eq_zero_of_le (n d' : ℕ) [NeZero n]
    (x y : IMMVertex n d') (hyx : immVertexEquiv n d' y ≤ immVertexEquiv n d' x) :
    immVertexMat K n d' x y = 0 := by
  have hle : (immVertexEquiv n d' y).val ≤ (immVertexEquiv n d' x).val := hyx
  rcases x with i | ⟨l₁, u⟩ | i <;> rcases y with j | ⟨l₂, v⟩ | j <;>
    simp only [immVertexMat, Matrix.of_apply] <;>
    rw [ite_eq_right] <;> intro _ <;>
    simp [immVertexEquiv, finProdFinEquiv] at hle <;>
    nlinarith [u.isLt]

private theorem immVertexPath_eq (n d' : ℕ) [NeZero n] :
    immVertexPath K n d' =
      Pi.single (.inl 0) 1 + immVertexPath K n d' ᵥ* immVertexMat K n d' := by
  funext y
  simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_one]
  rcases y with i | ⟨l, v⟩ | i
  · rw [Fin.eq_zero i]
    simp [immVertexPath, immVertexMat]
  · refine l.cases (by simp [immVertexPath, immVertexMat, immPrefixProd, immMatrix]) fun l' => ?_
    have hiff (l₁ : Fin (d' + 1)) : l₁.val = l'.val ↔ l₁ = l'.castSucc := by simp [Fin.ext_iff]
    simp [immVertexPath, immVertexMat, mul_ite, hiff,
      immPrefixProd_succ (by omega : l'.val + 1 < d' + 1 + 1), Matrix.mul_apply, immMatrix]
  · have hiff (l : Fin (d' + 1)) : l.val = d' ↔ l = Fin.last d' := by simp [Fin.ext_iff]
    have hfull : imm K n (d' + 2) = immPrefixProd (K := K) n (d' + 1) (d' + 2) 0 0 := by
      rw [immPrefixProd, list_prod_ofFn_trunc le_rfl, imm]
    simp [immVertexPath, immVertexMat, mul_ite, hiff, hfull,
      immPrefixProd_succ (Nat.lt_succ_self (d' + 1)), Matrix.mul_apply, immMatrix, Fin.last]

/-- For `1 ≤ d` and `[NeZero n]`, `IMM_{n,d}` is computed by a specialization branching program of
size `(d - 1) * n + 1` over every commutative ring `K`. -/
theorem isSubstABP_imm {n d : ℕ} [NeZero n] (hd : 1 ≤ d) :
    IsSubstABP ((d - 1) * n) (imm K n d) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel]
  cases d' with
  | zero =>
    simpa [imm, immMatrix] using IsSubstABP.of_isSubstEntry (.X (0, (0 : Fin n), (0 : Fin n)))
  | succ d' =>
    let e := immVertexEquiv n d'
    have he0 : e (.inl 0) = 0 := Fin.ext (by simp [e, immVertexEquiv])
    have heLast : e (.inr (.inr 0)) = Fin.last ((d' + 1) * n + 1) :=
      Fin.ext (by simp [e, immVertexEquiv])
    refine isSubstABP_iff.mpr
      ⟨(immVertexMat K n d').submatrix e.symm e.symm, immVertexPath K n d' ∘ e.symm,
        fun a b => isSubstMatrix_immVertexMat n d' (e.symm a) (e.symm b),
        fun a b hab => immVertexMat_eq_zero_of_le n d' (e.symm a) (e.symm b)
          (by simpa only [e, Equiv.apply_symm_apply] using hab),
        funext fun y => ?_,
        by simp only [Function.comp_apply, ← heLast, Equiv.symm_apply_apply, immVertexPath]⟩
    simpa [Matrix.vecMul, dotProduct, Pi.single_apply, ← he0, e.symm_apply_eq,
      e.symm.sum_comp fun x => immVertexPath K n d' x * immVertexMat K n d' x (e.symm y)]
      using congrFun (immVertexPath_eq (K := K) n d') (e.symm y)

/-- **`IMM_{n,d}` is a projection of the `((d - 1) * n + 1) × ((d - 1) * n + 1)` generic
determinant** over every commutative ring `K` (all characteristics `p ≥ 0`). -/
theorem isProjection_imm_det {n d : ℕ} [NeZero n] (hd : 1 ≤ d) :
    IsProjection (imm K n d) (genericMatrix K ((d - 1) * n + 1)).det :=
  (isSubstABP_imm (K := K) hd).isProjection_det

/-- **`IMM_{n,d}` is a projection of the `((d - 1) * n + 1) × ((d - 1) * n + 1)` generic
permanent** over every commutative ring `K` (all characteristics `p ≥ 0`, including `2`). -/
theorem isProjection_imm_permanent {n d : ℕ} [NeZero n] (hd : 1 ≤ d) :
    IsProjection (imm K n d) (genericMatrix K ((d - 1) * n + 1)).permanent :=
  (isSubstABP_imm (K := K) hd).isProjection_permanent

end IMMABP

/-! ### Projection pullback for `SPFormula` -/

namespace SPFormula

/-- **Projection pullback for unbounded fan-in formulas.** If `Q` is a projection of
`rename e F.polynomial` (for a renaming `e : Fin N → σ` and a bijection `f : Fin M ≃ τ`), then some
formula `G : SPFormula K M` computes `Q` under `f` with `G.nodeCount ≤ F.nodeCount` and
`G.productDepth ≤ F.productDepth`. -/
theorem exists_of_isProjection {K : Type*} [CommSemiring K] {σ τ : Type*} {N M : ℕ}
    (e : Fin N → σ) (f : Fin M ≃ τ) {F : SPFormula K N} {Q : MvPolynomial τ K}
    (hQ : IsProjection Q (rename e F.polynomial)) :
    ∃ G : SPFormula K M, rename f G.polynomial = Q ∧
      G.nodeCount ≤ F.nodeCount ∧ G.productDepth ≤ F.productDepth := by
  obtain ⟨ρ, rfl⟩ := hQ
  let ρ' : Fin N → Fin M ⊕ K := fun v => (ρ (e v)).map f.symm id
  refine ⟨substFormula (constInput ρ') F, ?_,
    by
      simpa using nodeCount_substFormula_le (S := 1)
        (fun v => (nodeCount_constInput ρ' v).le) le_rfl F,
    by
      simpa using productDepth_substFormula_le (B := 0)
        (fun v => (productDepth_constInput ρ' v).le) F⟩
  rw [polynomial_substFormula]
  change ((rename f).comp (aeval fun i => (constInput ρ' i).polynomial)) F.polynomial =
    ((projection ρ).comp (rename e)) F.polynomial
  exact AlgHom.congr_fun (algHom_ext fun v => by
    cases h : ρ (e v) <;> simp [ρ', h, polynomial_constInput]) F.polynomial

end SPFormula

end Cslib.Circuits.Arithmetic
