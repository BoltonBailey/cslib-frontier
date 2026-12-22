/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import CslibFrontier.Foundations.LinearAlgebra.KernelVector
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Roots
import CslibFrontier.Init
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import CslibFrontier.Foundations.Data.Code.SudanInterpolant
import CslibFrontier.Tactic.NatDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Roth–Ruckenstein bivariate root-finding and concatenated Sudan–Hadamard list decoding

This module develops the algebraic specification and correctness, tree-width, and list-size bounds
for Roth–Ruckenstein bivariate root-finding [RothRuckenstein2000], rectangular box interpolation
for Sudan's algorithm [Sudan1997], and concatenated Reed–Solomon ∘ Hadamard list decoding via
Parseval's identity [GoldreichLevin1989]. Parts 1–3 hold over **all** fields `F` of arbitrary
characteristic (including characteristic 2, with arbitrary inseparable root multiplicities), and
Part 5 applies to any finite field `F` equipped with a bit-string encoding `F ≃ BitString w`
(`|F| = 2 ^ w`). The definitions below are mathematical (`noncomputable`) specifications; this
module does not formalize an executable implementation or running-time bound.

1. **Roth–Ruckenstein root-finding (`rrLevels`, `rrRoots`):**
   Given a nonzero bivariate polynomial `Q : F[X][Y]` over a field `F`, an exhaustive list
   `enumF : List F`, and a coefficient bound `k : ℕ`, breadth-first Roth–Ruckenstein (`rrLevels`,
   `rrRoots`) finds every univariate polynomial `P : F[X]` of degree `< k` satisfying
   `Q(X, P(X)) = 0` (`mem_rrRoots_iff`). At every step, stripping the maximum common power
   `X ^ xVal Q` and shifting `Y ↦ β + X * Y₁` drops the `Y`-degree of the constant-`X` slice to at
   most `rootMultiplicity β` (`natDegree_evalZeroPoly_stripX_shiftY_le`), proved without dividing
   by factorials and hence valid in every characteristic. Consequently, the breadth-first frontier
   size at every level `s ≥ 1` and the output list size are unconditionally bounded by `Q.natDegree`
   (`length_rrLevels_le`, `length_rrRoots_le`).
2. **Rectangular Sudan box interpolation (`sudanBoxInterpolant`):**
   Uses `Cslib.LinearAlgebra.kernelVec` on the rectangular monomial box `X^a Y^b`
   (`a < A_X`, `b < B_Y`) to construct a nonzero interpolant `Q` of `Y`-degree `< B_Y` vanishing on
   all points of `pts : List (F × F)` whenever `pts.length < A_X * B_Y`, forcing `Q(X, P(X)) = 0`
   whenever `A_X + d * (B_Y - 1) ≤ #{α | (α, P(α)) ∈ pts}` (`sudanBoxInterpolant_eval_eq_zero`).
3. **Exact integer Parseval Hadamard inner list decoding (`sum_sq_hadamardCorr_eq`,
   `card_hadamardInnerList_le`):**
   Proves the exact integer Parseval identity
   `∑ v : BitString w, (2 * hadamardAgreeCount f v - 2 ^ w : ℤ) ^ 2 = (2 ^ w) ^ 2`, implying that
   at most `M ^ 2` Hadamard codewords agree with `f` on at least `(1 / 2 + 1 / (2 * M)) * 2 ^ w`
   inputs, and combines all layers into the concatenated Reed–Solomon ∘ Hadamard list-decoding
   theorem (`mem_rsHadamardSudanRoots`).

## Main definitions

* `Cslib.Code.RothRuckenstein.xVal`, `Cslib.Code.RothRuckenstein.stripX`,
  `Cslib.Code.RothRuckenstein.evalZeroPoly`, `Cslib.Code.RothRuckenstein.shiftY`: bivariate
  `X`-valuation, `X`-power stripping, `X = 0` specialization, and `Y ↦ β + X * Y₁` shift.
* `Cslib.Code.RothRuckenstein.polyOfCoeffs`: univariate polynomial from ascending coefficients.
* `Cslib.Code.RothRuckenstein.rrLevels`, `Cslib.Code.RothRuckenstein.rrRoots`: breadth-first
  Roth–Ruckenstein frontier and root list.
* `Cslib.Code.RothRuckenstein.sudanBoxInterpolant`: explicit rectangular Sudan box interpolant via
  `Cslib.LinearAlgebra.kernelVec`.
* `Cslib.Code.RothRuckenstein.hadamardAgreeCount`,
  `Cslib.Code.RothRuckenstein.rsHadamardInnerPoints`: exact Hadamard agreement count and inner
  list-decoding point list.

## Main results

* `Cslib.Code.RothRuckenstein.natDegree_evalZeroPoly_stripX_shiftY_le`: characteristic-free
  Roth–Ruckenstein multiplicity-drop inequality.
* `Cslib.Code.RothRuckenstein.length_rrLevels_le`, `Cslib.Code.RothRuckenstein.length_rrRoots_le`,
  `Cslib.Code.RothRuckenstein.mem_rrRoots_iff`: tree-width bound, list-size bound, soundness, and
  completeness of breadth-first Roth–Ruckenstein across all characteristics.
* `Cslib.Code.RothRuckenstein.natDegree_sudanBoxInterpolant_lt`,
  `Cslib.Code.RothRuckenstein.sudanBoxInterpolant_ne_zero`,
  `Cslib.Code.RothRuckenstein.sudanBoxInterpolant_evalEval_eq_zero`,
  `Cslib.Code.RothRuckenstein.sudanBoxInterpolant_eval_eq_zero`: Sudan box interpolation and root
  containment.
* `Cslib.Code.RothRuckenstein.sum_sq_hadamardCorr_eq`,
  `Cslib.Code.RothRuckenstein.card_hadamardInnerList_le`: exact integer Parseval identity and
  Hadamard inner list-size bound.
* `Cslib.Code.RothRuckenstein.length_rsHadamardInnerPoints_le`,
  `Cslib.Code.RothRuckenstein.mem_rsHadamardSudanRoots`: concatenated Reed–Solomon ∘ Hadamard list
  decoding with list size `< 4 * M ^ 3`.

## References

* [R. M. Roth, G. Ruckenstein, *Efficient Decoding of Reed–Solomon Codes Beyond Half the Minimum
  Distance*][RothRuckenstein2000]
* [M. Sudan, *Decoding of Reed Solomon codes beyond the error-correction bound*][Sudan1997]
* [O. Goldreich, L. A. Levin, *A Hard-Core Predicate for All One-Way Functions*][GoldreichLevin1989]
-/

public section

namespace Cslib.Code.RothRuckenstein

open Finset Polynomial Cslib.LinearAlgebra Cslib.BitString
open scoped Polynomial.Bivariate BigOperators

section AlgebraicCore

variable {F : Type*} [Field F]

/-! ### Part 1: Stripping powers of `X` and `Y ↦ β + X * Y₁` shifts -/

/-- Divide a univariate polynomial `p : F[X]` by `X ^ k` via `k` iterations of `Polynomial.divX`. -/
private noncomputable def divXPow (k : ℕ) (p : F[X]) : F[X] :=
  Polynomial.divX^[k] p

private theorem coeff_divXPow (k : ℕ) (p : F[X]) (i : ℕ) :
    (divXPow k p).coeff i = p.coeff (i + k) := by
  induction k generalizing p i with
  | zero => simp [divXPow]
  | succ k ih =>
    rw [divXPow, Function.iterate_succ_apply, ← divXPow, ih, Polynomial.coeff_divX]
    congr 1

private theorem X_pow_mul_divXPow {k : ℕ} {p : F[X]} (hp : ∀ i < k, p.coeff i = 0) :
    Polynomial.X ^ k * divXPow k p = p := by
  ext i
  rw [Polynomial.coeff_X_pow_mul']
  split_ifs with hki
  · rw [coeff_divXPow, Nat.sub_add_cancel hki]
  · exact (hp i (Nat.lt_of_not_ge hki)).symm

/-- Maximum common power of `X` dividing every `Y`-coefficient of `Q : F[X][Y]` (or `0` when
`Q = 0`). -/
noncomputable def xVal (Q : F[X][Y]) : ℕ :=
  open scoped Classical in
  if h : Q.support.Nonempty then
    (Q.support.image fun j => (Q.coeff j).natTrailingDegree).min' (h.image _)
  else 0

@[simp]
theorem xVal_zero : xVal (0 : F[X][Y]) = 0 := by
  classical
  simp [xVal]

private theorem xVal_le_natTrailingDegree {Q : F[X][Y]} {j : ℕ} (hj : Q.coeff j ≠ 0) :
    xVal Q ≤ (Q.coeff j).natTrailingDegree := by
  classical
  have hmem : j ∈ Q.support := Polynomial.mem_support_iff.mpr hj
  have hne : Q.support.Nonempty := ⟨j, hmem⟩
  rw [xVal, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)

/-- Every `X`-coefficient of `Q` strictly below `xVal Q` vanishes in every `Y`-coefficient. -/
theorem coeff_coeff_eq_zero_of_lt_xVal {Q : F[X][Y]} (j : ℕ) {i : ℕ} (hi : i < xVal Q) :
    (Q.coeff j).coeff i = 0 := by
  by_cases hj : Q.coeff j = 0
  · simp [hj]
  · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
      (hi.trans_le (xVal_le_natTrailingDegree hj))

/-- A nonzero `Q` has a nonzero `X ^ xVal Q`-coefficient in some `Y`-coefficient. -/
theorem exists_coeff_coeff_xVal_ne_zero {Q : F[X][Y]} (hQ : Q ≠ 0) :
    ∃ j, (Q.coeff j).coeff (xVal Q) ≠ 0 := by
  classical
  have hne : Q.support.Nonempty := Polynomial.support_nonempty.mpr hQ
  have hmin_mem : xVal Q ∈ Q.support.image fun j => (Q.coeff j).natTrailingDegree := by
    rw [xVal, dite_eq_left hne]
    exact Finset.min'_mem _ _
  obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hmin_mem
  refine ⟨j, ?_⟩
  rw [← hjeq]
  exact Polynomial.trailingCoeff_ne_zero.mpr (Polynomial.mem_support_iff.mp hj)

/-- Divide `Q : F[X][Y]` by `X ^ xVal Q` coefficientwise in `Y`. -/
noncomputable def stripX (Q : F[X][Y]) : F[X][Y] :=
  ∑ j ∈ Q.support, Polynomial.monomial j (divXPow (xVal Q) (Q.coeff j))

private theorem coeff_stripX (Q : F[X][Y]) (j : ℕ) :
    (stripX Q).coeff j = divXPow (xVal Q) (Q.coeff j) := by
  classical
  rw [stripX, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [Finset.sum_ite_eq Q.support j]
  by_cases hj : j ∈ Q.support
  · rw [ite_eq_left hj]
  · rw [ite_eq_right hj, Polynomial.notMem_support_iff.mp hj]
    ext i
    simp [coeff_divXPow]

/-- Dividing `Q` by `X ^ xVal Q` shifts the `X`-coefficients of each `Y`-coefficient down by
`xVal Q`. -/
theorem coeff_coeff_stripX (Q : F[X][Y]) (j i : ℕ) :
    ((stripX Q).coeff j).coeff i = (Q.coeff j).coeff (i + xVal Q) := by
  rw [coeff_stripX, coeff_divXPow]

/-- Multiplying `stripX Q` back by `X ^ xVal Q` recovers `Q`. -/
theorem C_X_pow_mul_stripX (Q : F[X][Y]) :
    Polynomial.C (Polynomial.X ^ xVal Q) * stripX Q = Q := by
  ext j i
  rw [Polynomial.coeff_C_mul, coeff_stripX,
    X_pow_mul_divXPow fun k hk => coeff_coeff_eq_zero_of_lt_xVal j hk]

/-- Stripping common powers of `X` preserves univariate polynomial roots `Q(X, P(X)) = 0`. -/
theorem stripX_eval_eq_zero_iff (Q : F[X][Y]) (P : F[X]) :
    (stripX Q).eval P = 0 ↔ Q.eval P = 0 := by
  conv_rhs => rw [← C_X_pow_mul_stripX Q]
  rw [Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero]
  have hX : (Polynomial.X : F[X]) ^ xVal Q ≠ 0 := pow_ne_zero _ Polynomial.X_ne_zero
  simp [hX]

private theorem natDegree_stripX_le (Q : F[X][Y]) : (stripX Q).natDegree ≤ Q.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
  ext i
  simp [coeff_coeff_stripX, Polynomial.coeff_eq_zero_of_natDegree_lt hj]

/-- Specialization `Q(0, Y) : F[X]` obtained by evaluating every `X`-polynomial coefficient of `Q`
at `0`. -/
noncomputable def evalZeroPoly (Q : F[X][Y]) : F[X] :=
  Q.map (Polynomial.evalRingHom (0 : F))

@[simp]
theorem coeff_evalZeroPoly (Q : F[X][Y]) (j : ℕ) :
    (evalZeroPoly Q).coeff j = (Q.coeff j).coeff 0 := by
  rw [evalZeroPoly, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
    Polynomial.coeff_zero_eq_eval_zero]

/-- Evaluating `evalZeroPoly Q` at `β` agrees with bivariate evaluation `Q.evalEval 0 β`. -/
theorem eval_evalZeroPoly (Q : F[X][Y]) (β : F) :
    (evalZeroPoly Q).eval β = Q.evalEval 0 β :=
  Polynomial.map_evalRingHom_eval 0 β Q

/-- For every nonzero `Q`, `stripX Q` has nonzero specialization at `X = 0`. -/
theorem evalZeroPoly_stripX_ne_zero {Q : F[X][Y]} (hQ : Q ≠ 0) :
    evalZeroPoly (stripX Q) ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_coeff_coeff_xVal_ne_zero hQ
  intro h0
  have hc := congrArg (fun p : F[X] => p.coeff j) h0
  rw [coeff_evalZeroPoly, coeff_coeff_stripX, zero_add, Polynomial.coeff_zero] at hc
  exact hj hc

/-- Roth–Ruckenstein bivariate shift `Q(X, β + X * Y₁)`. -/
noncomputable def shiftY (Q : F[X][Y]) (β : F) : F[X][Y] :=
  Q.comp (Polynomial.C (Polynomial.C β) + Polynomial.C Polynomial.X * Y)

/-- `shiftY Q β` is the substitution `Y ↦ β + X * Y` in `Q`. -/
theorem shiftY_eq_comp (Q : F[X][Y]) (β : F) :
    shiftY Q β = Q.comp (Polynomial.C (Polynomial.C β) + Polynomial.C Polynomial.X * Y) := by
  rw [shiftY]

/-- Evaluating `shiftY Q β` at `P₁` equals evaluating `Q` at `C β + X * P₁`. -/
theorem eval_shiftY (Q : F[X][Y]) (β : F) (P₁ : F[X]) :
    (shiftY Q β).eval P₁ = Q.eval (Polynomial.C β + Polynomial.X * P₁) := by
  rw [shiftY, Polynomial.eval_comp]
  simp

private theorem coeff_shiftY (Q : F[X][Y]) (β : F) (r : ℕ) :
    (shiftY Q β).coeff r =
      (Q.comp (Y + Polynomial.C (Polynomial.C β))).coeff r * Polynomial.X ^ r := by
  have hcomp : shiftY Q β =
      (Q.comp (Y + Polynomial.C (Polynomial.C β))).comp (Polynomial.C Polynomial.X * Y) := by
    rw [shiftY, Polynomial.comp_assoc]
    simp [add_comm]
  rw [hcomp, Polynomial.comp_C_mul_X_coeff]

private theorem coeff_coeff_shiftY_eq_zero_of_lt (Q : F[X][Y]) (β : F) {r i : ℕ} (hi : i < r) :
    ((shiftY Q β).coeff r).coeff i = 0 := by
  rw [coeff_shiftY, mul_comm, Polynomial.coeff_X_pow_mul', ite_eq_right (not_le.mpr hi)]

private theorem coeff_coeff_shiftY_diag (Q : F[X][Y]) (β : F) (r : ℕ) :
    ((shiftY Q β).coeff r).coeff r =
      ((evalZeroPoly Q).comp (Polynomial.X + Polynomial.C β)).coeff r := by
  rw [coeff_shiftY, mul_comm, Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    ← coeff_evalZeroPoly, evalZeroPoly, Polynomial.map_comp]
  simp [evalZeroPoly]

/-- **Roth–Ruckenstein Multiplicity-Drop Lemma** [RothRuckenstein2000]:
Over any field `F` (of any characteristic, including characteristic 2), if `q₀ = Q₀(0, Y) ≠ 0`,
then for every `β : F`, `Q_β = shiftY Q₀ β ≠ 0`, `xVal Q_β ≤ q₀.rootMultiplicity β`, and the
`X = 0` specialization of `stripX Q_β` has `Y`-degree at most `q₀.rootMultiplicity β`. -/
theorem natDegree_evalZeroPoly_stripX_shiftY_le {Q₀ : F[X][Y]} (hQ₀ : evalZeroPoly Q₀ ≠ 0)
    {β : F} :
    shiftY Q₀ β ≠ 0 ∧
      xVal (shiftY Q₀ β) ≤ (evalZeroPoly Q₀).rootMultiplicity β ∧
      (evalZeroPoly (stripX (shiftY Q₀ β))).natDegree ≤ (evalZeroPoly Q₀).rootMultiplicity β := by
  set q₁ := (evalZeroPoly Q₀).comp (Polynomial.X + Polynomial.C β)
  set m := (evalZeroPoly Q₀).rootMultiplicity β
  have hm : m = q₁.natTrailingDegree := Polynomial.rootMultiplicity_eq_natTrailingDegree
  have hq₁ : q₁ ≠ 0 := Polynomial.comp_X_add_C_eq_zero_iff.not.mpr hQ₀
  have hdiag_ne : ((shiftY Q₀ β).coeff m).coeff m ≠ 0 := by
    rw [coeff_coeff_shiftY_diag, hm]
    exact Polynomial.trailingCoeff_ne_zero.mpr hq₁
  have hshift_ne : shiftY Q₀ β ≠ 0 := fun h0 => hdiag_ne (by simp [h0])
  have hxval_le : xVal (shiftY Q₀ β) ≤ m := by
    by_contra hgt
    exact hdiag_ne (coeff_coeff_eq_zero_of_lt_xVal m (Nat.lt_of_not_ge hgt))
  refine ⟨hshift_ne, hxval_le, Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_⟩
  rw [coeff_evalZeroPoly, coeff_coeff_stripX, zero_add]
  exact coeff_coeff_shiftY_eq_zero_of_lt Q₀ β (lt_of_le_of_lt hxval_le hr)

/-! ### Part 2: Breadth-first Roth–Ruckenstein root finder -/

section PolyOfCoeffs

variable {R : Type*} [Semiring R]

/-- Reconstruct a univariate polynomial `P(X) = ∑_{i < cs.length} cs[i] X^i` from ascending
coefficients `cs : List R` via Horner's rule. -/
noncomputable def polyOfCoeffs (cs : List R) : R[X] :=
  cs.foldr (fun c acc => Polynomial.C c + Polynomial.X * acc) 0

@[simp]
theorem polyOfCoeffs_nil : polyOfCoeffs ([] : List R) = 0 := by rfl

@[simp]
theorem polyOfCoeffs_cons (c : R) (cs : List R) :
    polyOfCoeffs (c :: cs) = Polynomial.C c + Polynomial.X * polyOfCoeffs cs := by rfl

/-- `polyOfCoeffs` coincides with `Polynomial.ofCoeffList`. -/
theorem polyOfCoeffs_eq_ofCoeffList (cs : List R) :
    polyOfCoeffs cs = Polynomial.ofCoeffList cs := by
  induction cs <;> simp [Polynomial.ofCoeffList_cons, *]

private theorem polyOfCoeffs_append (cs₁ cs₂ : List R) :
    polyOfCoeffs (cs₁ ++ cs₂) =
      polyOfCoeffs cs₁ + Polynomial.X ^ cs₁.length * polyOfCoeffs cs₂ := by
  induction cs₁ with
  | nil => simp
  | cons c cs ih =>
    simp only [List.cons_append, polyOfCoeffs_cons, ih, List.length_cons, pow_succ',
      mul_add, mul_assoc, add_assoc]

/-- The `i`-th coefficient of `polyOfCoeffs cs` is `cs.getD i 0`. -/
theorem coeff_polyOfCoeffs (cs : List R) (i : ℕ) :
    (polyOfCoeffs cs).coeff i = cs.getD i 0 := by
  induction cs generalizing i with
  | nil => simp
  | cons c cs ih =>
    cases i with
    | zero => simp
    | succ i => simp [ih]

/-- Recover a polynomial `P` of degree `< k` from its length-`k` coefficient list. -/
theorem polyOfCoeffs_ofFn_coeff {P : R[X]} {k : ℕ} (hP : P.degree < k) :
    polyOfCoeffs (List.ofFn fun i : Fin k => P.coeff i.val) = P := by
  ext i
  rw [coeff_polyOfCoeffs]
  by_cases hi : i < k
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have hcoeff0 : P.coeff i = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt (hP.trans_le (by exact_mod_cast hge))
    simp [List.getD_eq_getElem?_getD, hi, hcoeff0]

end PolyOfCoeffs

/-- Every polynomial built from a coefficient list `cs` has degree strictly less than
`cs.length`. -/
theorem degree_polyOfCoeffs_lt (cs : List F) : (polyOfCoeffs cs).degree < cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [polyOfCoeffs_cons, List.length_cons]
    rcases eq_or_ne (polyOfCoeffs cs) 0 with h0 | h0
    · rw [h0, mul_zero, add_zero]
      nat_degree
    have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr ih
    nat_degree

section DecidableF

variable [DecidableEq F]

/-- One breadth-first level expansion of Roth–Ruckenstein: for each `(pref, Q₀)` in the current
frontier, test every `β ∈ enumF` for `Q₀(0, β) = 0` and advance to
`(pref ++ [β], stripX (shiftY Q₀ β))`. -/
private noncomputable def rrStep (enumF : List F) (frontier : List (List F × F[X][Y])) :
    List (List F × F[X][Y]) :=
  frontier.flatMap fun p =>
    (enumF.filter fun β => decide ((evalZeroPoly p.2).eval β = 0)).map fun β =>
      (p.1 ++ [β], stripX (shiftY p.2 β))

/-- Breadth-first Roth–Ruckenstein frontier after `k` coefficient levels. -/
noncomputable def rrLevels (enumF : List F) (Q : F[X][Y]) (k : ℕ) :
    List (List F × F[X][Y]) :=
  if Q = 0 then [] else (rrStep enumF)^[k] [([], stripX Q)]

/-- Base case of `rrLevels`: empty when `Q = 0`, and `[([], stripX Q)]` otherwise. -/
theorem rrLevels_zero (enumF : List F) (Q : F[X][Y]) :
    rrLevels enumF Q 0 = if Q = 0 then [] else [([], stripX Q)] := by
  simp [rrLevels]

/-- One breadth-first expansion step of `rrLevels`. -/
theorem rrLevels_succ (enumF : List F) (Q : F[X][Y]) (k : ℕ) :
    rrLevels enumF Q (k + 1) =
      (rrLevels enumF Q k).flatMap fun p =>
        (enumF.filter fun β => decide ((evalZeroPoly p.2).eval β = 0)).map fun β =>
          (p.1 ++ [β], stripX (shiftY p.2 β)) := by
  by_cases hQ : Q = 0
  · simp [rrLevels, hQ]
  · simp [rrLevels, hQ, Function.iterate_succ_apply', rrStep]

/-- Roth–Ruckenstein root finder: returns all coefficient lists `cs` of length `k` such that
`Q(X, polyOfCoeffs cs) = 0` (when `Q ≠ 0` and `enumF` is exhaustive). -/
noncomputable def rrRoots (enumF : List F) (Q : F[X][Y]) (k : ℕ) : List (List F) :=
  ((rrLevels enumF Q k).filter fun p => decide (p.2.coeff 0 = 0)).map Prod.fst

/-- Equation lemma exposing `rrRoots` as the filtered `Y = 0` projection of `rrLevels`. -/
theorem rrRoots_eq (enumF : List F) (Q : F[X][Y]) (k : ℕ) :
    rrRoots enumF Q k =
      ((rrLevels enumF Q k).filter fun p => decide (p.2.coeff 0 = 0)).map Prod.fst := by
  rfl

private theorem rrStep_invariants {enumF : List F} (hnodup : enumF.Nodup)
    (frontier : List (List F × F[X][Y]))
    (hne : ∀ p ∈ frontier, evalZeroPoly p.2 ≠ 0) :
    (∀ p ∈ rrStep enumF frontier, evalZeroPoly p.2 ≠ 0) ∧
      (rrStep enumF frontier).length ≤
        (frontier.map fun p => (evalZeroPoly p.2).natDegree).sum ∧
      ((rrStep enumF frontier).map fun p => (evalZeroPoly p.2).natDegree).sum ≤
        (frontier.map fun p => (evalZeroPoly p.2).natDegree).sum := by
  induction frontier with
  | nil => simp [rrStep]
  | cons a rest ih =>
    have ha : evalZeroPoly a.2 ≠ 0 := hne a List.mem_cons_self
    obtain ⟨hrest_ne, hrest_len, hrest_sum⟩ := ih fun p hp => hne p (List.mem_cons_of_mem a hp)
    set q := evalZeroPoly a.2
    set roots_a := enumF.filter fun β => decide (q.eval β = 0)
    have hroots_nodup : roots_a.Nodup := hnodup.filter _
    have hdrop : ∀ β ∈ roots_a,
        evalZeroPoly (stripX (shiftY a.2 β)) ≠ 0 ∧
          1 ≤ q.rootMultiplicity β ∧
          (evalZeroPoly (stripX (shiftY a.2 β))).natDegree ≤ q.rootMultiplicity β := by
      intro β hβ
      have hroot : q.IsRoot β := by
        simpa [roots_a, Polynomial.IsRoot] using (List.mem_filter.mp hβ).2
      obtain ⟨hsh_ne, _, hdeg⟩ := natDegree_evalZeroPoly_stripX_shiftY_le ha (β := β)
      exact ⟨evalZeroPoly_stripX_ne_zero hsh_ne,
        (Polynomial.rootMultiplicity_pos ha).mpr hroot, hdeg⟩
    have hmult_sum : ∑ β ∈ roots_a.toFinset, q.rootMultiplicity β ≤ q.natDegree :=
      Cslib.ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree q roots_a.toFinset
    have hlen_a : roots_a.length ≤ q.natDegree := by
      have hcard_eq : #roots_a.toFinset = ∑ _β ∈ roots_a.toFinset, 1 := by simp
      rw [← List.toFinset_card_of_nodup hroots_nodup, hcard_eq]
      exact (Finset.sum_le_sum fun β hβ => by
        obtain ⟨_, h1, _⟩ := hdrop β (List.mem_toFinset.mp hβ)
        exact h1).trans hmult_sum
    have hsum_a :
        ((roots_a.map fun β => (a.1 ++ [β], stripX (shiftY a.2 β))).map
            fun p => (evalZeroPoly p.2).natDegree).sum ≤ q.natDegree := by
      rw [List.map_map, ← List.sum_toFinset _ hroots_nodup]
      exact (Finset.sum_le_sum fun β hβ => by
        obtain ⟨_, _, hdeg⟩ := hdrop β (List.mem_toFinset.mp hβ)
        exact hdeg).trans hmult_sum
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [rrStep, List.flatMap_cons, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨β, hβ, rfl⟩ | hp
      · exact (hdrop β hβ).1
      · exact hrest_ne p hp
    · rw [rrStep, List.flatMap_cons, List.length_append, List.length_map,
        List.map_cons, List.sum_cons]
      exact Nat.add_le_add hlen_a hrest_len
    · rw [rrStep, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons]
      exact Nat.add_le_add hsum_a hrest_sum

/-- **Breadth-first Roth–Ruckenstein tree-width bound** [RothRuckenstein2000]: at every level
`s ≥ 1`, the frontier contains at most `Q.natDegree` nodes. -/
theorem length_rrLevels_le {enumF : List F} (hnodup : enumF.Nodup) (Q : F[X][Y])
    {s : ℕ} (hs : 1 ≤ s) :
    (rrLevels enumF Q s).length ≤ Q.natDegree := by
  by_cases hQ : Q = 0
  · simp [rrLevels, hQ]
  · have hinv : ∀ k : ℕ,
        (∀ p ∈ (rrStep enumF)^[k] [([], stripX Q)], evalZeroPoly p.2 ≠ 0) ∧
        (((rrStep enumF)^[k] [([], stripX Q)]).map fun p => (evalZeroPoly p.2).natDegree).sum ≤
          Q.natDegree := by
      intro k
      induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq, List.mem_singleton, forall_eq, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact ⟨evalZeroPoly_stripX_ne_zero hQ,
          Polynomial.natDegree_map_le.trans (natDegree_stripX_le Q)⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        obtain ⟨h1, _, h3⟩ := rrStep_invariants hnodup _ ih.1
        exact ⟨h1, h3.trans ih.2⟩
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [rrLevels, ite_eq_right hQ, Function.iterate_succ_apply']
    obtain ⟨_, hlen, _⟩ := rrStep_invariants hnodup _ (hinv k).1
    exact hlen.trans (hinv k).2

/-- **Roth–Ruckenstein list-size bound** [RothRuckenstein2000]: for every `k : ℕ`,
`rrRoots enumF Q k` returns at most `Q.natDegree` roots. -/
theorem length_rrRoots_le {enumF : List F} (hnodup : enumF.Nodup) (Q : F[X][Y]) (k : ℕ) :
    (rrRoots enumF Q k).length ≤ Q.natDegree := by
  by_cases hk : 1 ≤ k
  · rw [rrRoots, List.length_map]
    exact (List.length_filter_le _ _).trans (length_rrLevels_le hnodup Q hk)
  · obtain rfl : k = 0 := by omega
    by_cases hQ : Q = 0
    · simp [rrRoots, rrLevels, hQ]
    · by_cases hdeg : Q.natDegree = 0
      · have hstrip0 : (stripX Q).coeff 0 ≠ 0 := by
          have hst_ne : stripX Q ≠ 0 := fun h0 => by
            have := C_X_pow_mul_stripX Q
            rw [h0, mul_zero] at this
            exact hQ this.symm
          have hst_deg : (stripX Q).natDegree = 0 :=
            Nat.eq_zero_of_le_zero ((natDegree_stripX_le Q).trans hdeg.le)
          intro hc0
          apply hst_ne
          rw [Polynomial.eq_C_of_natDegree_eq_zero hst_deg, hc0, map_zero]
        simp only [rrRoots, rrLevels, ite_eq_right hQ, Function.iterate_zero, id_eq,
          List.filter_cons, decide_eq_false hstrip0, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.map_nil, List.length_nil, Nat.zero_le]
      · have hle : (rrRoots enumF Q 0).length ≤ 1 := by
          rw [rrRoots, rrLevels, ite_eq_right hQ, Function.iterate_zero, id_eq, List.length_map]
          exact List.length_filter_le _ _
        omega

omit [DecidableEq F] in
private theorem poly_decomp_at (P : F[X]) (s : ℕ) :
    P = polyOfCoeffs (List.ofFn fun i : Fin s => P.coeff i.val) +
      Polynomial.X ^ s * (Polynomial.C (P.coeff s) + Polynomial.X * divXPow (s + 1) P) := by
  ext i
  rw [Polynomial.coeff_add, coeff_polyOfCoeffs, Polynomial.coeff_X_pow_mul']
  by_cases his : i < s
  · rw [ite_eq_right (not_le.mpr his), add_zero]
    simp [List.getD_eq_getElem?_getD, his]
  · have hge : s ≤ i := Nat.le_of_not_lt his
    rw [ite_eq_left hge]
    have hpref0 : (List.ofFn fun i : Fin s => P.coeff i.val).getD i 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, his]
    rw [hpref0, zero_add, Polynomial.coeff_add, Polynomial.coeff_C]
    cases hdiff : i - s with
    | zero =>
      have his_eq : i = s := by omega
      subst his_eq
      simp
    | succ m =>
      have him : i = m + (s + 1) := by omega
      rw [Polynomial.coeff_X_mul]
      simp [coeff_divXPow, him]

private theorem mem_rrLevels_sound {enumF : List F} {Q : F[X][Y]} (hQ : Q ≠ 0) (s : ℕ)
    {p : List F × F[X][Y]} (hp : p ∈ rrLevels enumF Q s) :
    p.1.length = s ∧
      ∀ P_tail : F[X], p.2.eval P_tail = 0 ↔
        Q.eval (polyOfCoeffs p.1 + Polynomial.X ^ s * P_tail) = 0 := by
  induction s generalizing p with
  | zero =>
    rw [rrLevels, ite_eq_right hQ, Function.iterate_zero, id_eq, List.mem_singleton] at hp
    subst hp
    exact ⟨rfl, fun P_tail => by simp [stripX_eval_eq_zero_iff]⟩
  | succ s ih =>
    rw [rrLevels_succ] at hp
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp
    obtain ⟨q, hq, β, _, rfl⟩ := hp
    obtain ⟨hlen_q, heval_q⟩ := ih hq
    refine ⟨by simp [hlen_q], fun P_tail => ?_⟩
    rw [stripX_eval_eq_zero_iff, eval_shiftY, heval_q, polyOfCoeffs_append, hlen_q]
    have hpoly : polyOfCoeffs q.1 + Polynomial.X ^ s * (Polynomial.C β + Polynomial.X * P_tail) =
        polyOfCoeffs q.1 + Polynomial.X ^ s * polyOfCoeffs [β] +
          Polynomial.X ^ (s + 1) * P_tail := by
      simp only [polyOfCoeffs_cons, polyOfCoeffs_nil, mul_zero, add_zero, pow_succ]
      ring
    rw [hpoly]

private theorem mem_rrLevels_complete {enumF : List F} (hfull : ∀ β : F, β ∈ enumF)
    {Q : F[X][Y]} (hQ : Q ≠ 0) (s : ℕ) (P : F[X]) (hP : Q.eval P = 0) :
    ∃ Q_s, (List.ofFn fun i : Fin s => P.coeff i.val, Q_s) ∈ rrLevels enumF Q s := by
  induction s with
  | zero =>
    rw [rrLevels, ite_eq_right hQ, Function.iterate_zero, id_eq]
    exact ⟨stripX Q, by simp⟩
  | succ s ih =>
    obtain ⟨Q_s, hQs⟩ := ih
    obtain ⟨_, heval_s⟩ := mem_rrLevels_sound hQ s hQs
    let pref : List F := List.ofFn fun i : Fin s => P.coeff i.val
    let β : F := P.coeff s
    let tail : F[X] := divXPow (s + 1) P
    have hQs_root : Q_s.eval (Polynomial.C β + Polynomial.X * tail) = 0 := by
      dsimp only at heval_s
      rw [heval_s]
      change Q.eval
        (polyOfCoeffs pref + Polynomial.X ^ s * (Polynomial.C β + Polynomial.X * tail)) = 0
      rw [← poly_decomp_at P s]
      exact hP
    have hβ_zero : (evalZeroPoly Q_s).eval β = 0 := by
      have h0 := congrArg (Polynomial.eval (0 : F)) hQs_root
      rw [Polynomial.eval_eval_eq_evalEval, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, zero_mul, add_zero, Polynomial.eval_zero] at h0
      rwa [eval_evalZeroPoly]
    rw [rrLevels_succ]
    refine ⟨stripX (shiftY Q_s β), ?_⟩
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    refine ⟨(pref, Q_s), hQs, β, ⟨hfull β, hβ_zero⟩, Prod.ext ?_ rfl⟩
    refine List.ext_getElem (by simp [pref]) fun i hi1 hi2 => ?_
    simp only [List.length_ofFn] at hi2
    by_cases his : i < s
    · rw [List.getElem_append_left (by simp [pref, his])]
      simp only [pref, List.getElem_ofFn]
    · have hi_eq : i = s := by omega
      subst hi_eq
      rw [List.getElem_append_right (by simp [pref])]
      simp only [pref, List.length_ofFn, Nat.sub_self, List.getElem_singleton, List.getElem_ofFn, β]

/-- **Unconditional soundness of Roth–Ruckenstein**: every `cs ∈ rrRoots enumF Q k` has length
`k` and satisfies `Q(X, polyOfCoeffs cs) = 0`, for any `Q` and any candidate list `enumF`. -/
theorem eval_eq_zero_of_mem_rrRoots {enumF : List F} {Q : F[X][Y]} {k : ℕ} {cs : List F}
    (hcs : cs ∈ rrRoots enumF Q k) : cs.length = k ∧ Q.eval (polyOfCoeffs cs) = 0 := by
  by_cases hQ : Q = 0
  · simp [rrRoots, rrLevels, hQ] at hcs
  simp only [rrRoots, List.mem_map, List.mem_filter, decide_eq_true_eq] at hcs
  obtain ⟨⟨pref, Q_k⟩, ⟨hmem, h0⟩, rfl⟩ := hcs
  obtain ⟨hlen, heval⟩ := mem_rrLevels_sound hQ k hmem
  refine ⟨hlen, ?_⟩
  simpa only [mul_zero, add_zero] using
    (heval 0).mp (by rwa [← Polynomial.coeff_zero_eq_eval_zero])

/-- **Soundness and completeness of Roth–Ruckenstein** [RothRuckenstein2000]:
For any nonzero `Q : F[X][Y]` over any field `F` (of any characteristic) and any exhaustive
list `enumF : List F`, `cs ∈ rrRoots enumF Q k` if and only if `cs.length = k` and
`Q(X, polyOfCoeffs cs) = 0`. -/
theorem mem_rrRoots_iff {enumF : List F} (hfull : ∀ β : F, β ∈ enumF)
    {Q : F[X][Y]} (hQ : Q ≠ 0) (k : ℕ) (cs : List F) :
    cs ∈ rrRoots enumF Q k ↔ cs.length = k ∧ Q.eval (polyOfCoeffs cs) = 0 := by
  refine ⟨eval_eq_zero_of_mem_rrRoots, fun ⟨hlen, hQeval⟩ => ?_⟩
  simp only [rrRoots, List.mem_map, List.mem_filter, decide_eq_true_eq]
  obtain ⟨Q_k, hmem⟩ := mem_rrLevels_complete hfull hQ k (polyOfCoeffs cs) hQeval
  have hpref_eq : (List.ofFn fun i : Fin k => (polyOfCoeffs cs).coeff i.val) = cs := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
    rw [List.getElem_ofFn, coeff_polyOfCoeffs, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [hpref_eq] at hmem
  obtain ⟨_, heval⟩ := mem_rrLevels_sound hQ k hmem
  have hQk0 : Q_k.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, heval 0, mul_zero, add_zero]
    exact hQeval
  exact ⟨(cs, Q_k), ⟨hmem, hQk0⟩, rfl⟩

/-! ### Part 3: Rectangular Sudan bivariate interpolation via `kernelVec` -/

private theorem boxIdx_lt {A_X B_Y a b : ℕ} (ha : a < A_X) (hb : b < B_Y) :
    b * A_X + a < A_X * B_Y := by
  have hmul : (b + 1) * A_X ≤ B_Y * A_X := Nat.mul_le_mul_right A_X hb
  rw [Nat.mul_comm B_Y A_X] at hmul
  nlinarith

/-- Interpolation matrix for `pts : List (F × F)` on the monomial box `a < A_X, b < B_Y`,
indexing column `col = b * A_X + a`. -/
private noncomputable def sudanBoxMatrix (pts : List (F × F)) (A_X B_Y : ℕ) :
    Matrix (Fin pts.length) (Fin (A_X * B_Y)) F :=
  fun row col => (pts[row.val]).1 ^ (col.val % A_X) * (pts[row.val]).2 ^ (col.val / A_X)

/-- Reconstruct a bivariate polynomial `Q(X, Y)` of `X`-degree `< A_X` and `Y`-degree `< B_Y`
from a flat coefficient vector `v : Fin (A_X * B_Y) → F`. -/
private noncomputable def bivOfBoxVec (A_X B_Y : ℕ) (v : Fin (A_X * B_Y) → F) : F[X][Y] :=
  Cslib.Code.Sudan.bivariateOf (Finset.range A_X ×ˢ Finset.range B_Y) fun m =>
    if h : m.1 < A_X ∧ m.2 < B_Y then v ⟨m.2 * A_X + m.1, boxIdx_lt h.1 h.2⟩ else 0

omit [DecidableEq F] in
private theorem coeff_coeff_bivOfBoxVec (A_X B_Y : ℕ) (v : Fin (A_X * B_Y) → F) (a b : ℕ) :
    ((bivOfBoxVec A_X B_Y v).coeff b).coeff a =
      if h : a < A_X ∧ b < B_Y then v ⟨b * A_X + a, boxIdx_lt h.1 h.2⟩ else 0 := by
  rw [bivOfBoxVec, Cslib.Code.Sudan.coeff_coeff_bivariateOf]
  by_cases h : a < A_X ∧ b < B_Y
  · simp [h]
  · simp [h]

omit [DecidableEq F] in
private theorem evalEval_bivOfBoxVec (A_X B_Y : ℕ) (v : Fin (A_X * B_Y) → F) (x y : F) :
    (bivOfBoxVec A_X B_Y v).evalEval x y =
      ∑ col : Fin (A_X * B_Y), (x ^ (col.val % A_X) * y ^ (col.val / A_X)) * v col := by
  by_cases hA : A_X = 0
  · subst hA
    simp [bivOfBoxVec, Cslib.Code.Sudan.evalEval_bivariateOf]
  · have hA_pos : 0 < A_X := Nat.pos_of_ne_zero hA
    rw [bivOfBoxVec, Cslib.Code.Sudan.evalEval_bivariateOf, Finset.sum_product_right]
    rw [← Fin.sum_univ_eq_sum_range (fun b => ∑ a ∈ Finset.range A_X, _)]
    simp_rw [← Fin.sum_univ_eq_sum_range (fun a => _)]
    let e : Fin B_Y × Fin A_X ≃ Fin (A_X * B_Y) :=
      { toFun := fun p => ⟨p.1.val * A_X + p.2.val, boxIdx_lt p.2.isLt p.1.isLt⟩
        invFun := fun col =>
          (⟨col.val / A_X, (Nat.div_lt_iff_lt_mul hA_pos).mpr
              (Nat.mul_comm A_X B_Y ▸ col.isLt)⟩,
           ⟨col.val % A_X, Nat.mod_lt _ hA_pos⟩)
        left_inv := fun ⟨b, a⟩ => Prod.ext
          (Fin.ext <| by
            dsimp only
            rw [Nat.mul_comm b.val A_X, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt a.isLt, add_zero])
          (Fin.ext <| by
            dsimp only
            rw [Nat.mul_comm b.val A_X, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt])
        right_inv := fun col => Fin.ext (by
          dsimp only
          rw [Nat.mul_comm (col.val / A_X) A_X]
          exact Nat.div_add_mod col.val A_X) }
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv e _ _ fun p => ?_
    have hdiv : (e p).val / A_X = p.1.val := by
      change (p.1.val * A_X + p.2.val) / A_X = p.1.val
      rw [Nat.mul_comm p.1.val A_X, Nat.mul_add_div hA_pos, Nat.div_eq_of_lt p.2.isLt, add_zero]
    have hmod : (e p).val % A_X = p.2.val := by
      change (p.1.val * A_X + p.2.val) % A_X = p.2.val
      rw [Nat.mul_comm p.1.val A_X, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
    rw [dite_eq_left ⟨p.2.isLt, p.1.isLt⟩, hdiv, hmod]
    change v (e p) * x ^ p.2.val * y ^ p.1.val = x ^ p.2.val * y ^ p.1.val * v (e p)
    ring

/-- Explicit rectangular Sudan box interpolant computed via `Cslib.LinearAlgebra.kernelVec`. -/
noncomputable def sudanBoxInterpolant (pts : List (F × F)) (A_X B_Y : ℕ) : F[X][Y] :=
  bivOfBoxVec A_X B_Y (kernelVec (sudanBoxMatrix pts A_X B_Y))

/-- Coefficient characterization of `sudanBoxInterpolant`: inside the box `a < A_X ∧ b < B_Y`,
the `X^a Y^b` coefficient equals entry `b * A_X + a` of `kernelVec` on the monomial evaluation
matrix for `pts`, and `0` outside the box. -/
theorem coeff_coeff_sudanBoxInterpolant (pts : List (F × F)) (A_X B_Y a b : ℕ) :
    ((sudanBoxInterpolant pts A_X B_Y).coeff b).coeff a =
      if h : a < A_X ∧ b < B_Y then
        kernelVec
          (fun (row : Fin pts.length) (col : Fin (A_X * B_Y)) =>
            (pts[row.val]).1 ^ (col.val % A_X) * (pts[row.val]).2 ^ (col.val / A_X))
          ⟨b * A_X + a,
            ((Nat.add_lt_add_left h.1 (b * A_X)).trans_le
              ((Nat.succ_mul b A_X).symm.trans_le (Nat.mul_le_mul_right A_X h.2))).trans_eq
              (Nat.mul_comm B_Y A_X)⟩
      else 0 := by
  exact coeff_coeff_bivOfBoxVec A_X B_Y _ a b

/-- The `Y`-degree of `sudanBoxInterpolant pts A_X B_Y` is strictly less than `B_Y`. -/
theorem natDegree_sudanBoxInterpolant_lt {pts : List (F × F)} {A_X B_Y : ℕ} (hB : 0 < B_Y) :
    (sudanBoxInterpolant pts A_X B_Y).natDegree < B_Y := by
  have hle : (sudanBoxInterpolant pts A_X B_Y).natDegree ≤ B_Y - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun b hb => ?_
    ext a
    rw [sudanBoxInterpolant, coeff_coeff_bivOfBoxVec, dite_eq_right (by omega),
      Polynomial.coeff_zero]
  omega

/-- Whenever `pts.length < A_X * B_Y`, the rectangular Sudan box interpolant is nonzero. -/
theorem sudanBoxInterpolant_ne_zero {pts : List (F × F)} {A_X B_Y : ℕ}
    (hlt : pts.length < A_X * B_Y) :
    sudanBoxInterpolant pts A_X B_Y ≠ 0 := by
  have hA_pos : 0 < A_X := by
    by_contra h0
    have : A_X = 0 := by omega
    simp [this] at hlt
  have hker : LinearMap.ker (sudanBoxMatrix pts A_X B_Y).mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by
      rwa [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin, Fintype.card_fin])
  obtain ⟨u, hu_ker, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hker
  have hkv_ne : kernelVec (sudanBoxMatrix pts A_X B_Y) ≠ 0 :=
    kernelVec_ne_zero _ ⟨u, hu_ne, LinearMap.mem_ker.mp hu_ker⟩
  obtain ⟨col, hcol⟩ := Function.ne_iff.mp hkv_ne
  intro hQ0
  have hcoeff :=
    congrArg (fun Q : F[X][Y] => (Q.coeff (col.val / A_X)).coeff (col.val % A_X)) hQ0
  rw [sudanBoxInterpolant, coeff_coeff_bivOfBoxVec] at hcoeff
  have hmod : col.val % A_X < A_X := Nat.mod_lt _ hA_pos
  have hdiv : col.val / A_X < B_Y :=
    (Nat.div_lt_iff_lt_mul hA_pos).mpr (Nat.mul_comm A_X B_Y ▸ col.isLt)
  rw [dite_eq_left ⟨hmod, hdiv⟩] at hcoeff
  have hidx : (⟨col.val / A_X * A_X + col.val % A_X, boxIdx_lt hmod hdiv⟩ : Fin (A_X * B_Y)) =
      col := Fin.ext (by
    dsimp only
    rw [Nat.mul_comm (col.val / A_X) A_X]
    exact Nat.div_add_mod col.val A_X)
  rw [hidx] at hcoeff
  exact hcol (by simpa using hcoeff)

/-- The rectangular Sudan box interpolant vanishes at every point of `pts`. -/
theorem sudanBoxInterpolant_evalEval_eq_zero (pts : List (F × F)) (A_X B_Y : ℕ)
    {p : F × F} (hp : p ∈ pts) :
    (sudanBoxInterpolant pts A_X B_Y).evalEval p.1 p.2 = 0 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  rw [sudanBoxInterpolant, evalEval_bivOfBoxVec]
  have hrow := congrFun (mulVec_kernelVec (sudanBoxMatrix pts A_X B_Y)) ⟨i, hi⟩
  simpa only [Matrix.mulVec, dotProduct, sudanBoxMatrix, Pi.zero_apply] using hrow

/-- **Sudan box root containment** [Sudan1997]: if `P : F[X]` has `P.natDegree ≤ d` and agrees with
`pts` on at least `A_X + d * (B_Y - 1)` distinct points `α ∈ good`, then
`(sudanBoxInterpolant pts A_X B_Y).eval P = 0`. -/
theorem sudanBoxInterpolant_eval_eq_zero {pts : List (F × F)} {A_X B_Y d : ℕ}
    {P : F[X]} (hP : P.natDegree ≤ d) {good : Finset F}
    (hgood : ∀ α ∈ good, (α, P.eval α) ∈ pts)
    (hcard : A_X + d * (B_Y - 1) ≤ #good) :
    (sudanBoxInterpolant pts A_X B_Y).eval P = 0 := by
  set Q := sudanBoxInterpolant pts A_X B_Y with hQ_def
  by_cases hAB : A_X = 0 ∨ B_Y = 0
  · have hQ0 : Q = 0 := by
      ext b a
      rcases hAB with rfl | rfl <;> simp [hQ_def, sudanBoxInterpolant, coeff_coeff_bivOfBoxVec]
    simp [hQ0]
  · by_contra hQP
    have hwd : Cslib.Code.Sudan.WeightedDegreeLE d ((A_X - 1) + d * (B_Y - 1)) Q := by
      intro a b hab
      have hmem : a < A_X ∧ b < B_Y := by
        by_contra hnot
        exact hab (by rw [hQ_def, sudanBoxInterpolant, coeff_coeff_bivOfBoxVec, dite_eq_right hnot])
      have hmul : d * b ≤ d * (B_Y - 1) := Nat.mul_le_mul_left d (by omega)
      omega
    have hdeg_le : (Q.eval P).natDegree ≤ (A_X - 1) + d * (B_Y - 1) := hwd.natDegree_eval_le hP
    have hroots_le : #good ≤ (Q.eval P).natDegree :=
      Polynomial.card_le_natDegree_of_forall_eval_eq_zero hQP fun α hα => by
        rw [Polynomial.eval_eval_eq_evalEval]
        exact sudanBoxInterpolant_evalEval_eq_zero pts A_X B_Y (hgood α hα)
    omega

end DecidableF

end AlgebraicCore

/-! ### Part 4: Exact integer Parseval Hadamard inner list decoding -/

section HadamardParseval

/-- Number of inputs `β : BitString w` where `f` agrees with `hadamardCode v`. -/
@[expose] def hadamardAgreeCount {w : ℕ} (f : BitString w → Bool) (v : BitString w) : ℕ :=
  #(Finset.univ.filter fun β : BitString w => f β = BitString.hadamardCode v β)

/-- Signed `{±1}` bit mapping `false ↦ 1`, `true ↦ -1`. -/
private def pmOne (b : Bool) : ℤ := if b then -1 else 1

private theorem pmOne_xor (a b : Bool) : pmOne (a ^^ b) = pmOne a * pmOne b := by
  cases a <;> cases b <;> decide

private theorem pmOne_sq (b : Bool) : pmOne b * pmOne b = 1 := by
  cases b <;> decide

private theorem sum_pmOne_eq_sub_two_mul_card {w : ℕ} (q : BitString w → Bool) :
    (∑ x : BitString w, pmOne (q x)) =
      (2 ^ w : ℤ) - 2 * (#(Finset.univ.filter fun x : BitString w => q x = true) : ℤ) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (BitString w))
    (fun x => q x = true) (fun x => pmOne (q x))
  have h1 : (∑ x ∈ Finset.univ.filter (fun x : BitString w => q x = true), pmOne (q x)) =
      -(#(Finset.univ.filter fun x : BitString w => q x = true) : ℤ) := by
    have hc : ∀ x ∈ Finset.univ.filter (fun x : BitString w => q x = true), pmOne (q x) = -1 :=
      fun x hx => by rw [(Finset.mem_filter.mp hx).2]; rfl
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    ring
  have h2 : (∑ x ∈ Finset.univ.filter (fun x : BitString w => ¬ q x = true), pmOne (q x)) =
      (#(Finset.univ.filter fun x : BitString w => ¬ q x = true) : ℤ) := by
    have hc : ∀ x ∈ Finset.univ.filter (fun x : BitString w => ¬ q x = true), pmOne (q x) = 1 :=
      fun x hx => by rw [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2]; rfl
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  have htot :
      #(Finset.univ.filter fun x : BitString w => q x = true) +
        #(Finset.univ.filter fun x : BitString w => ¬ q x = true) = 2 ^ w := by
    simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString w)))
        (fun x => q x = true)
  have htotZ : (#(Finset.univ.filter fun x : BitString w => q x = true) : ℤ) +
      (#(Finset.univ.filter fun x : BitString w => ¬ q x = true) : ℤ) = (2 ^ w : ℤ) := by
    exact_mod_cast htot
  linarith

private theorem sum_pmOne_hadamardCode {w : ℕ} (u : BitString w) :
    (∑ v : BitString w, pmOne (BitString.hadamardCode v u)) =
      if u = 0 then (2 ^ w : ℤ) else 0 := by
  have hcard := BitString.two_mul_card_dotProduct_eq_true_add u
  rw [Fintype.card_fin] at hcard
  have hsum := sum_pmOne_eq_sub_two_mul_card (fun v : BitString w => BitString.hadamardCode v u)
  have hfilt : (Finset.univ.filter fun v : BitString w => BitString.hadamardCode v u = true) =
      (Finset.univ.filter fun v : BitString w => u ⬝ᵥ v = true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [BitString.hadamardCode_comm, BitString.hadamardCode_apply]
  rw [hfilt] at hsum
  have hcardZ : 2 * (#{v : BitString w | u ⬝ᵥ v = true} : ℤ) +
      (if u = 0 then (2 ^ w : ℤ) else 0) = (2 ^ w : ℤ) := by
    split_ifs at hcard ⊢ <;> exact_mod_cast hcard
  rw [hsum]
  split_ifs at hcardZ ⊢ <;> omega

private theorem two_mul_hadamardAgreeCount_sub {w : ℕ} (f : BitString w → Bool)
    (v : BitString w) :
    2 * (hadamardAgreeCount f v : ℤ) - (2 ^ w : ℤ) =
      ∑ β : BitString w, pmOne (f β) * pmOne (BitString.hadamardCode v β) := by
  simp_rw [← pmOne_xor]
  rw [sum_pmOne_eq_sub_two_mul_card]
  have htot :
      hadamardAgreeCount f v +
        #(Finset.univ.filter fun β : BitString w => (f β ^^ BitString.hadamardCode v β) = true) =
          2 ^ w := by
    have hfilt :
        (Finset.univ.filter fun β : BitString w => (f β ^^ BitString.hadamardCode v β) = true) =
          (Finset.univ.filter fun β : BitString w => ¬ f β = BitString.hadamardCode v β) := by
      ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases f β <;> cases BitString.hadamardCode v β <;> decide
    rw [hfilt]
    simpa [hadamardAgreeCount, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BitString w)))
        (fun β => f β = BitString.hadamardCode v β)
  have htotZ : (hadamardAgreeCount f v : ℤ) +
      (#(Finset.univ.filter fun β : BitString w =>
        (f β ^^ BitString.hadamardCode v β) = true) : ℤ) = (2 ^ w : ℤ) := by
    exact_mod_cast htot
  linarith

/-- **Exact integer Parseval identity for the Hadamard code:**
`∑ v : BitString w, (2 * hadamardAgreeCount f v - 2 ^ w : ℤ) ^ 2 = (2 ^ w) ^ 2`. -/
theorem sum_sq_hadamardCorr_eq {w : ℕ} (f : BitString w → Bool) :
    ∑ v : BitString w, (2 * (hadamardAgreeCount f v : ℤ) - (2 ^ w : ℤ)) ^ 2 =
      ((2 ^ w : ℤ)) ^ 2 := by
  simp_rw [two_mul_hadamardAgreeCount_sub, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hstep : ∀ β₁ : BitString w,
      (∑ v : BitString w, ∑ β₂ : BitString w,
        pmOne (f β₁) * pmOne (BitString.hadamardCode v β₁) *
          (pmOne (f β₂) * pmOne (BitString.hadamardCode v β₂))) = (2 ^ w : ℤ) := by
    intro β₁
    rw [Finset.sum_comm]
    have hinner : ∀ β₂ : BitString w,
        (∑ v : BitString w,
          pmOne (f β₁) * pmOne (BitString.hadamardCode v β₁) *
            (pmOne (f β₂) * pmOne (BitString.hadamardCode v β₂))) =
          if β₂ = β₁ then (2 ^ w : ℤ) else 0 := by
      intro β₂
      have hfac : ∀ v : BitString w,
          pmOne (f β₁) * pmOne (BitString.hadamardCode v β₁) *
            (pmOne (f β₂) * pmOne (BitString.hadamardCode v β₂)) =
            (pmOne (f β₁) * pmOne (f β₂)) * pmOne (BitString.hadamardCode v (β₁ + β₂)) := by
        intro v
        rw [BitString.hadamardCode_add, pmOne_xor]
        ring
      simp_rw [hfac, ← Finset.mul_sum, sum_pmOne_hadamardCode]
      by_cases heq : β₂ = β₁
      · subst heq
        have hzero : β₂ + β₂ = 0 := by
          funext i; change (β₂ i ^^ β₂ i) = false; simp
        simp [hzero, pmOne_sq]
      · have hne : β₁ + β₂ ≠ 0 := by
          intro h0
          apply heq
          funext i
          have hi := congrFun h0 i
          change (β₁ i ^^ β₂ i) = false at hi
          cases h1 : β₁ i <;> cases h2 : β₂ i <;> simp_all
        simp [hne, heq]
    simp_rw [hinner]
    simp
  simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- **Exact Hadamard inner list-size bound** [GoldreichLevin1989]:
For any `M : ℕ` and any Boolean function `f : BitString w → Bool`, at most `M ^ 2` messages
`v : BitString w` satisfy `(M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount f v`. -/
theorem card_hadamardInnerList_le {w M : ℕ} (f : BitString w → Bool) :
    #(Finset.univ.filter fun v : BitString w =>
      (M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount f v) ≤ M ^ 2 := by
  set S := Finset.univ.filter fun v : BitString w =>
    (M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount f v
  have hQ_pos : (0 : ℤ) < (2 ^ w : ℤ) ^ 2 := by positivity
  have hterm : ∀ v ∈ S, ((2 ^ w : ℤ)) ^ 2 ≤
      (M : ℤ) ^ 2 * (2 * (hadamardAgreeCount f v : ℤ) - (2 ^ w : ℤ)) ^ 2 := by
    intro v hv
    have hnat : (M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount f v := (Finset.mem_filter.mp hv).2
    have hz : (2 ^ w : ℤ) ≤ (M : ℤ) * (2 * (hadamardAgreeCount f v : ℤ) - (2 ^ w : ℤ)) := by
      have hcast :
          ((M + 1 : ℕ) : ℤ) * (2 ^ w : ℤ) ≤ 2 * (M : ℤ) * (hadamardAgreeCount f v : ℤ) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hsq : ((2 ^ w : ℤ)) ^ 2 ≤
        ((M : ℤ) * (2 * (hadamardAgreeCount f v : ℤ) - (2 ^ w : ℤ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hz 2
    rwa [mul_pow] at hsq
  have hsum : (#S : ℤ) * ((2 ^ w : ℤ)) ^ 2 ≤ (M : ℤ) ^ 2 * ((2 ^ w : ℤ)) ^ 2 := by
    calc (#S : ℤ) * ((2 ^ w : ℤ)) ^ 2
        = ∑ _v ∈ S, ((2 ^ w : ℤ)) ^ 2 := by simp [Finset.sum_const]
      _ ≤ ∑ v ∈ S, (M : ℤ) ^ 2 * (2 * (hadamardAgreeCount f v : ℤ) - (2 ^ w : ℤ)) ^ 2 :=
          Finset.sum_le_sum hterm
      _ = (M : ℤ) ^ 2 * ∑ v ∈ S, (2 * (hadamardAgreeCount f v : ℤ) - (2 ^ w : ℤ)) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (M : ℤ) ^ 2 * ∑ v : BitString w,
            (2 * (hadamardAgreeCount f v : ℤ) - (2 ^ w : ℤ)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = (M : ℤ) ^ 2 * ((2 ^ w : ℤ)) ^ 2 := by rw [sum_sq_hadamardCorr_eq]
  have hleZ : (#S : ℤ) ≤ (M : ℤ) ^ 2 := le_of_mul_le_mul_right hsum hQ_pos
  exact_mod_cast hleZ

/-! ### Part 5: End-to-end concatenated Reed–Solomon ∘ Hadamard list decoding -/

/-- Inner Hadamard list for a received table `g : F → BitString w → Bool` over a bit-encoded
alphabet `F` (`eBits : F ≃ BitString w`), collecting all `(α, y)` with `α ∈ enumF`, `y ∈ enumF`,
and `(M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount (g α) (eBits y)`. -/
@[expose] def rsHadamardInnerPoints {F : Type*} {w : ℕ} (eBits : F ≃ BitString w)
    (enumF : List F) (M : ℕ) (g : F → BitString w → Bool) : List (F × F) :=
  enumF.flatMap fun α =>
    (enumF.filter fun y =>
      decide ((M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount (g α) (eBits y))).map fun y => (α, y)

/-- The inner Hadamard point list contains at most `enumF.length * M ^ 2` points. -/
theorem length_rsHadamardInnerPoints_le {F : Type*} {w : ℕ}
    (eBits : F ≃ BitString w) {enumF : List F} (hnodup : enumF.Nodup) (M : ℕ)
    (g : F → BitString w → Bool) :
    (rsHadamardInnerPoints eBits enumF M g).length ≤ enumF.length * M ^ 2 := by
  classical
  have hrow : ∀ α : F,
      (enumF.filter fun y =>
        decide ((M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount (g α) (eBits y))).length ≤ M ^ 2 := by
    intro α
    set filt := enumF.filter fun y =>
      decide ((M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount (g α) (eBits y))
    have hnd : filt.Nodup := hnodup.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have hcard_img : #(filt.toFinset.image eBits) = #filt.toFinset :=
      Finset.card_image_of_injective _ eBits.injective
    rw [← hcard_img]
    refine (Finset.card_le_card fun v hv => ?_).trans (card_hadamardInnerList_le (g α))
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩
  rw [rsHadamardInnerPoints, List.length_flatMap, ← List.sum_toFinset _ hnodup]
  calc ∑ α ∈ enumF.toFinset, ((enumF.filter fun y =>
          decide ((M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount (g α) (eBits y))).map
            fun y => (α, y)).length
      ≤ ∑ _α ∈ enumF.toFinset, M ^ 2 := Finset.sum_le_sum fun α _ => by
          simpa only [List.length_map] using hrow α
    _ = enumF.length * M ^ 2 := by
          rw [Finset.sum_const, List.toFinset_card_of_nodup hnodup, smul_eq_mul]

private theorem hadamardAgreeCount_le {w : ℕ} (f : BitString w → Bool) (v : BitString w) :
    hadamardAgreeCount f v ≤ 2 ^ w := by
  simpa [hadamardAgreeCount, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Finset.card_le_univ
      (Finset.univ.filter fun β : BitString w => f β = BitString.hadamardCode v β)

private theorem rsHadamard_two_le_M {F : Type*} [Fintype F] {w M : ℕ}
    (hcardF : Fintype.card F = 2 ^ w) (g : F → BitString w → Bool) (h : F → BitString w)
    (hagree : (M + 2) * (2 ^ w) ^ 2 ≤ 2 * M * ∑ α : F, hadamardAgreeCount (g α) (h α)) :
    2 ≤ M := by
  have hsum_le : ∑ α : F, hadamardAgreeCount (g α) (h α) ≤ (2 ^ w) ^ 2 :=
    calc ∑ α : F, hadamardAgreeCount (g α) (h α)
        ≤ ∑ _α : F, 2 ^ w := Finset.sum_le_sum fun α _ => hadamardAgreeCount_le (g α) (h α)
      _ = (2 ^ w) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, hcardF, smul_eq_mul, sq]
  have hmul : (M + 2) * (2 ^ w) ^ 2 ≤ 2 * M * (2 ^ w) ^ 2 :=
    hagree.trans (Nat.mul_le_mul_left (2 * M) hsum_le)
  have hle : M + 2 ≤ 2 * M := Nat.le_of_mul_le_mul_right hmul (by positivity)
  omega

private theorem rsHadamard_pts_lt {Qsize d M npts : ℕ} (hM : 0 < M) (hd : 1 ≤ d)
    (hQ_large : 16 * d * M ^ 4 ≤ Qsize) (hnpts : npts ≤ Qsize * M ^ 2) :
    npts < (Qsize / (2 * M)) * (4 * M ^ 3) := by
  set A_X := Qsize / (2 * M)
  set B_Y := 4 * M ^ 3
  have hdiv : Qsize < (A_X + 1) * (2 * M) := by
    have h1 : Qsize < A_X * (2 * M) + 2 * M :=
      Nat.lt_div_mul_add (a := Qsize) (b := 2 * M) (by omega)
    have h2 : (A_X + 1) * (2 * M) = A_X * (2 * M) + 2 * M := by ring
    omega
  have hmul : 2 * (Qsize * M ^ 2) < A_X * B_Y + 4 * M ^ 3 := by
    have h1 : Qsize * (2 * M ^ 2) < ((A_X + 1) * (2 * M)) * (2 * M ^ 2) :=
      Nat.mul_lt_mul_of_pos_right hdiv (by positivity)
    have hl : Qsize * (2 * M ^ 2) = 2 * (Qsize * M ^ 2) := by ring
    have hr : ((A_X + 1) * (2 * M)) * (2 * M ^ 2) = A_X * B_Y + 4 * M ^ 3 := by
      dsimp only [B_Y]; ring
    omega
  have h4M3 : 4 * M ^ 3 < Qsize * M ^ 2 := by
    have h1 : 1 ≤ d * M ^ 3 := Nat.mul_pos hd (pow_pos hM 3)
    have hM4 : 4 * M ^ 3 < 16 * d * M ^ 4 * M ^ 2 := by
      have heq : 16 * d * M ^ 4 * M ^ 2 = (16 * (d * M ^ 3)) * M ^ 3 := by ring
      rw [heq]
      nlinarith
    exact hM4.trans_le (Nat.mul_le_mul_right (M ^ 2) hQ_large)
  omega

private theorem rsHadamard_good_card_bound {F : Type*} [Fintype F] {w M : ℕ}
    (hcardF : Fintype.card F = 2 ^ w) (hM : 2 ≤ M)
    (g : F → BitString w → Bool) (h : F → BitString w)
    (hagree : (M + 2) * (2 ^ w) ^ 2 ≤ 2 * M * ∑ α : F, hadamardAgreeCount (g α) (h α)) :
    2 ^ w ≤ #(Finset.univ.filter fun α : F =>
      (M + 1) * 2 ^ w ≤ 2 * M * hadamardAgreeCount (g α) (h α)) * (M - 1) := by
  classical
  set Qsize := 2 ^ w
  set good : Finset F := Finset.univ.filter fun α : F =>
    (M + 1) * Qsize ≤ 2 * M * hadamardAgreeCount (g α) (h α)
  have hsplit : ∑ α : F, hadamardAgreeCount (g α) (h α) =
      (∑ α ∈ good, hadamardAgreeCount (g α) (h α)) +
      (∑ α ∈ goodᶜ, hadamardAgreeCount (g α) (h α)) :=
    (Finset.sum_add_sum_compl good _).symm
  have h1 : 2 * M * ∑ α ∈ good, hadamardAgreeCount (g α) (h α) ≤ #good * (2 * M * Qsize) := by
    rw [Finset.mul_sum]
    calc ∑ α ∈ good, 2 * M * hadamardAgreeCount (g α) (h α)
        ≤ ∑ _α ∈ good, (2 * M * Qsize) := Finset.sum_le_sum fun α _ =>
          Nat.mul_le_mul_left (2 * M) (hadamardAgreeCount_le (g α) (h α))
      _ = #good * (2 * M * Qsize) := by simp
  have h2 : 2 * M * ∑ α ∈ goodᶜ, hadamardAgreeCount (g α) (h α) ≤ #goodᶜ * ((M + 1) * Qsize) := by
    rw [Finset.mul_sum]
    calc ∑ α ∈ goodᶜ, 2 * M * hadamardAgreeCount (g α) (h α)
        ≤ ∑ _α ∈ goodᶜ, ((M + 1) * Qsize) := Finset.sum_le_sum fun α hα => by
          have hnot : ¬ ((M + 1) * Qsize ≤ 2 * M * hadamardAgreeCount (g α) (h α)) := by
            simpa [good] using hα
          omega
      _ = #goodᶜ * ((M + 1) * Qsize) := by simp
  have hcard_compl : #good + #goodᶜ = Qsize := by rw [Finset.card_add_card_compl, hcardF]
  have htot : (M + 2) * Qsize ^ 2 ≤ #good * (2 * M * Qsize) + #goodᶜ * ((M + 1) * Qsize) := by
    rw [hsplit, mul_add] at hagree
    omega
  have hM1 : 2 * M = (M + 1) + (M - 1) := by omega
  have hsimp : #good * (2 * M * Qsize) + #goodᶜ * ((M + 1) * Qsize) =
      (M + 1) * Qsize ^ 2 + #good * (M - 1) * Qsize := by
    calc #good * (2 * M * Qsize) + #goodᶜ * ((M + 1) * Qsize)
        = #good * (((M + 1) + (M - 1)) * Qsize) + #goodᶜ * ((M + 1) * Qsize) := by rw [← hM1]
      _ = (#good + #goodᶜ) * ((M + 1) * Qsize) + #good * (M - 1) * Qsize := by ring
      _ = Qsize * ((M + 1) * Qsize) + #good * (M - 1) * Qsize := by rw [hcard_compl]
      _ = (M + 1) * Qsize ^ 2 + #good * (M - 1) * Qsize := by ring
  rw [hsimp] at htot
  have hdiff : Qsize * Qsize ≤ #good * (M - 1) * Qsize := by
    have : (M + 2) * Qsize ^ 2 = (M + 1) * Qsize ^ 2 + Qsize * Qsize := by ring
    omega
  exact Nat.le_of_mul_le_mul_right hdiff (Nat.two_pow_pos w)

/-- **Concatenated Reed–Solomon ∘ Hadamard Sudan-box + Roth–Ruckenstein List-Decoding Theorem**
[Sudan1997], [RothRuckenstein2000], [GoldreichLevin1989]:
Over any finite field `F` with `eBits : F ≃ BitString w` (hence `|F| = 2 ^ w`), let
`d = max 1 (k_rs - 1)` and `16 * d * M ^ 4 ≤ 2 ^ w`. For any polynomial `P : F[X]` with
`P.degree < k_rs` and any received Boolean function `g : F → BitString w → Bool` whose agreement
with `(α, β) ↦ hadamardCode (eBits (P.eval α)) β` satisfies
`(M + 2) * (2 ^ w) ^ 2 ≤ 2 * M * ∑ α : F, hadamardAgreeCount (g α) (eBits (P.eval α))`
(agreement `≥ 1 / 2 + 1 / M`, which forces `2 ≤ M`):
1. `pts := rsHadamardInnerPoints eBits enumF M g` satisfies `pts.length < A_X * B_Y` with
   `A_X := 2 ^ w / (2 * M)` and `B_Y := 4 * M ^ 3`,
2. `Q := sudanBoxInterpolant pts A_X B_Y` is nonzero and satisfies `Q.eval P = 0`,
3. `List.ofFn (fun i : Fin k_rs => P.coeff i.val) ∈ rrRoots enumF Q k_rs`, and
4. `(rrRoots enumF Q k_rs).length < 4 * M ^ 3`. -/
theorem mem_rsHadamardSudanRoots {F : Type*} [Field F] [Fintype F] [DecidableEq F] {w : ℕ}
    (eBits : F ≃ BitString w) {enumF : List F} (hnodup : enumF.Nodup) (hfull : ∀ β : F, β ∈ enumF)
    {k_rs M : ℕ}
    (hQ_large : 16 * max 1 (k_rs - 1) * M ^ 4 ≤ 2 ^ w)
    (g : F → BitString w → Bool) {P : F[X]} (hP_deg : P.degree < k_rs)
    (hagree : (M + 2) * (2 ^ w) ^ 2 ≤
      2 * M * ∑ α : F, hadamardAgreeCount (g α) (eBits (P.eval α))) :
    let pts := rsHadamardInnerPoints eBits enumF M g
    let A_X := 2 ^ w / (2 * M)
    let B_Y := 4 * M ^ 3
    let Q := sudanBoxInterpolant pts A_X B_Y
    pts.length < A_X * B_Y ∧
      Q ≠ 0 ∧
      Q.eval P = 0 ∧
      (List.ofFn fun i : Fin k_rs => P.coeff i.val) ∈ rrRoots enumF Q k_rs ∧
      (rrRoots enumF Q k_rs).length < B_Y := by
  set d := max 1 (k_rs - 1)
  set Qsize := 2 ^ w
  set pts := rsHadamardInnerPoints eBits enumF M g
  set A_X := Qsize / (2 * M)
  set B_Y := 4 * M ^ 3
  set Q := sudanBoxInterpolant pts A_X B_Y
  have hcardF : Fintype.card F = Qsize := by rw [Fintype.card_congr eBits, BitString.card]
  have hM : 2 ≤ M := rsHadamard_two_le_M hcardF g (fun α => eBits (P.eval α)) hagree
  have henum_len : enumF.length = Qsize := by
    rw [← List.toFinset_card_of_nodup hnodup]
    have huniv : enumF.toFinset = Finset.univ := by ext x; simp [hfull x]
    rw [huniv, Finset.card_univ, hcardF]
  have hpts_lt : pts.length < A_X * B_Y :=
    rsHadamard_pts_lt (by omega) (le_max_left 1 _) hQ_large
      (by simpa only [henum_len] using length_rsHadamardInnerPoints_le eBits hnodup M g)
  set good : Finset F := Finset.univ.filter fun α : F =>
    (M + 1) * Qsize ≤ 2 * M * hadamardAgreeCount (g α) (eBits (P.eval α))
  have hgood_bound : Qsize ≤ #good * (M - 1) :=
    rsHadamard_good_card_bound hcardF hM g (fun α => eBits (P.eval α)) hagree
  have hgood_ge : A_X + d * (B_Y - 1) ≤ #good := by
    have h1 : 2 * M * A_X ≤ Qsize := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self Qsize (2 * M)
    have h2 : 4 * M * (d * B_Y) ≤ Qsize := by
      calc 4 * M * (d * B_Y) = 16 * d * M ^ 4 := by dsimp only [B_Y]; ring
        _ ≤ Qsize := hQ_large
    have h3 : 4 * M * (A_X + d * B_Y) ≤ 3 * Qsize := by nlinarith
    have h4 : #good * (M - 1) ≤ M * #good :=
      (Nat.mul_le_mul_left _ (Nat.sub_le M 1)).trans_eq (mul_comm _ _)
    have hM_mul : M * (A_X + d * B_Y) ≤ M * #good := by nlinarith
    have hfull_ge : A_X + d * B_Y ≤ #good := Nat.le_of_mul_le_mul_left hM_mul (by omega)
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left d (Nat.sub_le B_Y 1)) A_X).trans hfull_ge
  have hgood_mem : ∀ α ∈ good, (α, P.eval α) ∈ pts := fun α hα => by
    simp only [pts, rsHadamardInnerPoints, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨α, hfull α, P.eval α, ⟨hfull _, (Finset.mem_filter.mp hα).2⟩, rfl⟩
  have hP_natDeg : P.natDegree ≤ d := by nat_degree
  have hQ_ne : Q ≠ 0 := sudanBoxInterpolant_ne_zero hpts_lt
  have hQ_eval : Q.eval P = 0 := sudanBoxInterpolant_eval_eq_zero hP_natDeg hgood_mem hgood_ge
  have hmem_rr : (List.ofFn fun i : Fin k_rs => P.coeff i.val) ∈ rrRoots enumF Q k_rs := by
    rw [mem_rrRoots_iff hfull hQ_ne]
    exact ⟨by simp, by rwa [polyOfCoeffs_ofFn_coeff hP_deg]⟩
  have hlen_rr : (rrRoots enumF Q k_rs).length < B_Y :=
    (length_rrRoots_le hnodup Q k_rs).trans_lt (natDegree_sudanBoxInterpolant_lt (by positivity))
  exact ⟨hpts_lt, hQ_ne, hQ_eval, hmem_rr, hlen_rr⟩

end HadamardParseval

end Cslib.Code.RothRuckenstein
