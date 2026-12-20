/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.ROABP
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Unknown-Order ROABP Model and Sums over Arbitrary Fields

This module defines the general-width unknown-order read-once oblivious algebraic branching
program (ROABP) model over an arbitrary field `F` (with zero characteristic or perfection
assumptions), reusing `Cslib.Circuits.Arithmetic.roabpProd` and `IsROABP`.

## Main definitions

* `UnknownOrderROABP`: width-`w`, degree-`≤ d` ROABP on `n` variables in an arbitrary permutation
  order `order : Equiv.Perm (Fin n)` with boundary vectors `leftVec` and `rightVec`.
* `UnknownOrderROABP.intervalProd`, `UnknownOrderROABP.paddedIntervalProd`: unpadded (via
  `roabpProd`) and boundary-padded matrix interval products.
* `UnknownOrderROABP.evalPoly`: formal polynomial `uᵀ M₁(x_{π(1)}) ⋯ Mₙ(x_{π(n)}) v`.
* `UnknownOrderROABP.baseChange`, `UnknownOrderROABP.transpose`: field-extension base change and
  reversed-order transposition.
* `genericRank`: rank of a polynomial matrix over its fraction field.
* `IsSumUnknownOrderROABP`, `sumROABPClass`: sums of `c` unknown-order width-`w` ROABPs and the
  total-degree-`≤ D` subclass.

## Main results

* `isROABP_to_unknownOrderROABP`: embeds canonical `IsROABP w d f` into `UnknownOrderROABP`.

## References

* [N. Nisan, *Lower bounds for non-commutative computation*][Nisan1991NonCommutative]
* [M. Agrawal, R. Gurjar, A. Korwar, and N. Saxena, *Hitting-sets for ROABP and sum of
  set-multilinear circuits*][AgrawalGurjarKorwarSaxena2015]
-/

public section

open scoped Polynomial BigOperators

namespace Cslib.Circuits.Arithmetic.SumROABPPit

open Finset MvPolynomial

/-! ### Shared `List.finRange` interval-filter helpers -/

private theorem finRange_filter_append (m a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (List.finRange m).filter (fun t => decide (a ≤ t.val ∧ t.val < b)) ++
      (List.finRange m).filter (fun t => decide (b ≤ t.val ∧ t.val < c)) =
    (List.finRange m).filter (fun t => decide (a ≤ t.val ∧ t.val < c)) := by
  have hp1 : ((List.finRange m).filter (fun t => decide (a ≤ t.val ∧ t.val < b)) ++
      (List.finRange m).filter (fun t => decide (b ≤ t.val ∧ t.val < c))).Pairwise (· < ·) :=
    List.pairwise_append.2 ⟨(List.pairwise_lt_finRange m).filter _,
      (List.pairwise_lt_finRange m).filter _, fun x hx y hy => by
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx hy
        exact Fin.mk_lt_mk.2 (by omega)⟩
  have hp2 :
      ((List.finRange m).filter (fun t => decide (a ≤ t.val ∧ t.val < c))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange m).filter _
  have hperm := (List.perm_ext_iff_of_nodup (hp1.imp ne_of_lt) (hp2.imp ne_of_lt)).2 fun t => by
    simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    omega
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hp1 hp2

private theorem finRange_filter_singleton {m : ℕ} (t : Fin m) :
    (List.finRange m).filter (fun s => decide (t.val ≤ s.val ∧ s.val < t.val + 1)) = [t] :=
  ((List.perm_ext_iff_of_nodup ((List.nodup_finRange m).filter _) (List.nodup_singleton t)).2
    fun s => by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_singleton, Fin.ext_iff]
      omega).eq_singleton

/-! ### Unknown-Order ROABP Definition and Algebra -/

/-- A width-`w` read-once oblivious algebraic branching program on `n` variables over a field `F`,
reading variables in an arbitrary permutation order `order : Equiv.Perm (Fin n)` with univariate
matrix layers of entry degree at most `d` and boundary vectors `leftVec`, `rightVec`. -/
structure UnknownOrderROABP (F : Type*) [Field F] (n d w : ℕ) where
  /-- Permutation prescribing the order in which variables are read. -/
  order : Equiv.Perm (Fin n)
  /-- Left boundary row vector `u ∈ F^w`. -/
  leftVec : Fin w → F
  /-- Right boundary column vector `v ∈ F^w`. -/
  rightVec : Fin w → F
  /-- Layer `t` is a `w × w` matrix of univariate polynomials evaluated at `X (order t)`. -/
  layer : Fin n → Matrix (Fin w) (Fin w) F[X]
  /-- Individual degree bound on every entry of every layer matrix. -/
  layer_natDegree_le : ∀ t i j, (layer t i j).natDegree ≤ d

namespace UnknownOrderROABP

variable {F : Type*} [Field F] {n d w : ℕ}

/-- Layer matrices re-indexed by the variable they read, for compatibility with `roabpProd`. -/
@[expose] def layerByVar (P : UnknownOrderROABP F n d w) (x : Fin n) :
    Matrix (Fin w) (Fin w) F[X] := P.layer (P.order.symm x)

/-- Ordered list of variables read at layer positions `t` satisfying `a ≤ t < b`. -/
@[expose] def sliceOrder (π : Equiv.Perm (Fin n)) (a b : ℕ) : List (Fin n) :=
  ((List.finRange n).filter fun t => decide (a ≤ t.val ∧ t.val < b)).map π

theorem mem_sliceOrder_iff (π : Equiv.Perm (Fin n)) (a b : ℕ) (x : Fin n) :
    x ∈ sliceOrder π a b ↔ a ≤ (π.symm x).val ∧ (π.symm x).val < b := by
  simp only [sliceOrder, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]
  exact ⟨fun ⟨t, ht, h⟩ => h ▸ by simpa only [Equiv.symm_apply_apply] using ht,
    fun hx => ⟨π.symm x, hx, Equiv.apply_symm_apply π x⟩⟩

/-- Unpadded interval matrix product for layer indices `a ≤ t < b`, defined directly via
canonical `Cslib.Circuits.Arithmetic.roabpProd`. -/
@[expose] noncomputable def intervalProd (P : UnknownOrderROABP F n d w) (a b : ℕ) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) :=
  roabpProd P.layerByVar (sliceOrder P.order a b)

theorem intervalProd_empty (P : UnknownOrderROABP F n d w) {a b : ℕ} (h : b ≤ a) :
    P.intervalProd a b = 1 := by
  have hnil : (List.finRange n).filter (fun t => decide (a ≤ t.val ∧ t.val < b)) = [] :=
    List.filter_eq_nil_iff.2 fun t _ => by simp only [decide_eq_true_eq]; omega
  rw [intervalProd, sliceOrder, hnil, List.map_nil, roabpProd, List.map_nil, List.prod_nil]

theorem intervalProd_mul (P : UnknownOrderROABP F n d w) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    P.intervalProd a b * P.intervalProd b c = P.intervalProd a c := by
  simp only [intervalProd, sliceOrder, roabpProd, ← List.prod_append, ← List.map_append,
    finRange_filter_append n a b c hab hbc]

theorem intervalProd_singleton (P : UnknownOrderROABP F n d w) (t : Fin n) :
    P.intervalProd t.val (t.val + 1) =
      (P.layer t).map (Polynomial.aeval (X (P.order t) : MvPolynomial (Fin n) F)) := by
  rw [intervalProd, sliceOrder, finRange_filter_singleton]
  simp [roabpProd, layerByVar]

/-- Constant matrix with first row `u` (at row index `0`) and all other rows zero. -/
@[expose] def leftBoundaryMat {R : Type*} [Zero R] (u : Fin w → R) : Matrix (Fin w) (Fin w) R :=
  Matrix.of fun i j => if i.val = 0 then u j else 0

/-- Constant matrix with first column `v` (at column index `0`) and all other columns zero. -/
@[expose] def rightBoundaryMat {R : Type*} [Zero R] (v : Fin w → R) : Matrix (Fin w) (Fin w) R :=
  Matrix.of fun i j => if j.val = 0 then v i else 0

/-- Padded layer matrix at index `t : Fin (n + 2)`: index `0` is `leftBoundaryMat`, indices
`1, …, n` are the univariate layers `0, …, n - 1`, and index `n + 1` is `rightBoundaryMat`. -/
@[expose] noncomputable def paddedLayer (P : UnknownOrderROABP F n d w) (t : Fin (n + 2)) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) := if h0 : t.val = 0 then
    leftBoundaryMat (fun j => C (P.leftVec j))
  else if hn : t.val ≤ n then (P.layer ⟨t.val - 1, by omega⟩).map
      (Polynomial.aeval (X (P.order ⟨t.val - 1, by omega⟩) : MvPolynomial (Fin n) F))
  else rightBoundaryMat (fun i => C (P.rightVec i))

/-- Padded interval matrix product over indices `t : Fin (n + 2)` with `p ≤ t ≤ q`. -/
@[expose] noncomputable def paddedIntervalProd (P : UnknownOrderROABP F n d w) (p q : ℕ) :
    Matrix (Fin w) (Fin w) (MvPolynomial (Fin n) F) :=
  (((List.finRange (n + 2)).filter fun t => decide (p ≤ t.val ∧ t.val < q + 1)).map
    P.paddedLayer).prod

theorem paddedIntervalProd_mul (P : UnknownOrderROABP F n d w) {p m q : ℕ}
    (hpm : p ≤ m) (hmq : m + 1 ≤ q) :
    P.paddedIntervalProd p m * P.paddedIntervalProd (m + 1) q = P.paddedIntervalProd p q := by
  simp only [paddedIntervalProd, ← List.prod_append, ← List.map_append]
  rw [finRange_filter_append (n + 2) p (m + 1) (q + 1) (by omega) (by omega)]

theorem paddedIntervalProd_singleton (P : UnknownOrderROABP F n d w) (t : Fin (n + 2)) :
    P.paddedIntervalProd t.val t.val = P.paddedLayer t := by
  rw [paddedIntervalProd, finRange_filter_singleton t, List.map_singleton, List.prod_singleton]

theorem paddedIntervalProd_eq_intervalProd (P : UnknownOrderROABP F n d w) {a b : ℕ}
    (hb : b ≤ n) : P.paddedIntervalProd (a + 1) b = P.intervalProd a b := by
  rw [paddedIntervalProd, List.finRange_succ (n := n + 1), List.finRange_succ_last (n := n)]
  simp only [intervalProd, sliceOrder, roabpProd, List.map_append, List.map_cons, List.map_nil,
    List.filter_cons, List.filter_append, List.filter_nil, List.filter_map, List.map_map,
    Function.comp_def, Fin.val_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc,
    Nat.add_le_add_iff_right, Nat.add_lt_add_iff_right,
    decide_eq_true_eq, show ¬ (a + 1 ≤ 0 ∧ 0 < b + 1) by omega,
    show ¬ (a ≤ n ∧ n < b) by omega, ↓reduceIte, List.append_nil]
  refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
  simp [paddedLayer, layerByVar, t.isLt]

/-- The formal polynomial `uᵀ M₁(x_{π(1)}) ⋯ Mₙ(x_{π(n)}) v` computed by `P`. -/
@[expose] noncomputable def evalPoly (P : UnknownOrderROABP F n d w) : MvPolynomial (Fin n) F :=
  ∑ i : Fin w, ∑ j : Fin w, C (P.leftVec i) * P.intervalProd 0 n i j * C (P.rightVec j)

/-- Entrywise formula for the full padded product `P.paddedIntervalProd 0 (n + 1)`. -/
theorem paddedIntervalProd_full_apply (P : UnknownOrderROABP F n d w) (i j : Fin w) :
    P.paddedIntervalProd 0 (n + 1) i j = if i.val = 0 ∧ j.val = 0 then P.evalPoly else 0 := by
  have h0n : P.paddedIntervalProd 0 0 * P.paddedIntervalProd 1 n = P.paddedIntervalProd 0 n := by
    simp only [paddedIntervalProd, ← List.prod_append, ← List.map_append,
      finRange_filter_append (n + 2) 0 1 (n + 1) (by omega) (by omega)]
  rw [← P.paddedIntervalProd_mul (Nat.zero_le n) le_rfl, ← h0n,
    P.paddedIntervalProd_singleton ⟨0, Nat.zero_lt_succ _⟩,
    P.paddedIntervalProd_singleton ⟨n + 1, Nat.lt_succ_self _⟩,
    P.paddedIntervalProd_eq_intervalProd le_rfl]
  simp only [paddedLayer, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.not_succ_le_self, Matrix.mul_apply, leftBoundaryMat, rightBoundaryMat, Matrix.of_apply]
  by_cases h : i.val = 0 ∧ j.val = 0
  · simp only [h.1, h.2, and_self, ↓reduceIte, evalPoly, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [ite_eq_right h]
    rcases not_and_or.mp h with h' | h' <;> simp [h']

/-- Base-change of an `UnknownOrderROABP` along a field extension `F → E`. -/
@[expose] noncomputable def baseChange {E : Type*} [Field E] [Algebra F E]
    (P : UnknownOrderROABP F n d w) : UnknownOrderROABP E n d w where
  order := P.order
  leftVec i := algebraMap F E (P.leftVec i)
  rightVec j := algebraMap F E (P.rightVec j)
  layer t := (P.layer t).map (Polynomial.map (algebraMap F E))
  layer_natDegree_le t i j :=
    (Polynomial.natDegree_map_le (f := algebraMap F E)).trans (P.layer_natDegree_le t i j)

private theorem map_aeval_X {E : Type*} [Field E] [Algebra F E] (x : Fin n) (q : F[X]) :
    Polynomial.aeval (X x : MvPolynomial (Fin n) E) (q.map (algebraMap F E)) =
      MvPolynomial.map (algebraMap F E) (Polynomial.aeval (X x : MvPolynomial (Fin n) F) q) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.hom_eval₂]
  exact Polynomial.eval₂_congr (RingHom.ext fun r => by simp [algebraMap_eq]) (by simp) rfl

theorem intervalProd_baseChange {E : Type*} [Field E] [Algebra F E]
    (P : UnknownOrderROABP F n d w) (a b : ℕ) :
    (P.baseChange (E := E)).intervalProd a b =
      (P.intervalProd a b).map (MvPolynomial.map (algebraMap F E)) := by
  change _ = (RingHom.mapMatrix (MvPolynomial.map (algebraMap F E))) _
  simp only [intervalProd, roabpProd, baseChange, layerByVar, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun x _ => Matrix.ext fun i j => map_aeval_X x _)

theorem paddedIntervalProd_baseChange {E : Type*} [Field E] [Algebra F E]
    (P : UnknownOrderROABP F n d w) (p q : ℕ) :
    (P.baseChange (E := E)).paddedIntervalProd p q =
      (P.paddedIntervalProd p q).map (MvPolynomial.map (algebraMap F E)) := by
  change _ = (RingHom.mapMatrix (MvPolynomial.map (algebraMap F E))) _
  simp only [paddedIntervalProd, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun t _ => Matrix.ext fun i j => ?_)
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    paddedLayer, baseChange]
  split_ifs
  · simp only [leftBoundaryMat, Matrix.of_apply]
    split_ifs <;> simp
  · exact map_aeval_X _ _
  · simp only [rightBoundaryMat, Matrix.of_apply]
    split_ifs <;> simp

theorem evalPoly_baseChange {E : Type*} [Field E] [Algebra F E] (P : UnknownOrderROABP F n d w) :
    (P.baseChange (E := E)).evalPoly = MvPolynomial.map (algebraMap F E) P.evalPoly := by
  rw [evalPoly, intervalProd_baseChange, evalPoly]
  simp [baseChange]

/-- Reversed-order transpose of an `UnknownOrderROABP`, exchanging prefixes and suffixes. -/
@[expose] def transpose (P : UnknownOrderROABP F n d w) : UnknownOrderROABP F n d w where
  order := Fin.revPerm.trans P.order
  leftVec := P.rightVec
  rightVec := P.leftVec
  layer t := (P.layer t.rev).transpose
  layer_natDegree_le t i j := P.layer_natDegree_le t.rev j i

private theorem paddedLayer_transpose (P : UnknownOrderROABP F n d w) (t : Fin (n + 2)) :
    P.transpose.paddedLayer ⟨n + 1 - t.val, by omega⟩ = (P.paddedLayer t).transpose := by
  refine Matrix.ext fun i j => ?_
  simp only [paddedLayer, transpose, Matrix.transpose_apply]
  split_ifs <;> solve
    | omega
    | simp [leftBoundaryMat, rightBoundaryMat]
    | (have hrev : (⟨n + 1 - t.val - 1, by omega⟩ : Fin n).rev = ⟨t.val - 1, by omega⟩ :=
         Fin.ext (by simp only [Fin.val_rev]; omega)
       simp [hrev])

theorem paddedIntervalProd_transpose (P : UnknownOrderROABP F n d w) {p q : ℕ}
    (hpq : p ≤ q) (hq : q ≤ n + 1) :
    P.transpose.paddedIntervalProd (n + 1 - q) (n + 1 - p) =
      (P.paddedIntervalProd p q).transpose := by
  have hrev : (List.finRange (n + 2)).reverse = (List.finRange (n + 2)).map Fin.rev :=
    List.ext_getElem (by simp) fun k _ _ => by
      simp only [List.getElem_reverse, List.getElem_finRange, List.getElem_map, Fin.ext_iff,
        Fin.val_cast, Fin.val_rev, List.length_finRange]
      omega
  rw [paddedIntervalProd, paddedIntervalProd, Matrix.transpose_list_prod, ← List.map_reverse,
    ← List.map_reverse, ← List.filter_reverse, hrev, List.filter_map, List.map_map, List.map_map]
  have hfilt : (fun t : Fin (n + 2) => decide (p ≤ t.rev.val ∧ t.rev.val < q + 1)) =
      (fun t : Fin (n + 2) => decide (n + 1 - q ≤ t.val ∧ t.val < n + 1 - p + 1)) :=
    funext fun t => by simp only [Fin.val_rev, decide_eq_decide]; omega
  rw [show (fun x => decide (p ≤ x.val ∧ x.val < q + 1)) ∘ Fin.rev = _ from hfilt]
  refine congrArg List.prod (List.map_congr_left fun t _ => ?_)
  have ht : (⟨n + 1 - t.rev.val, by omega⟩ : Fin (n + 2)) = t :=
    Fin.ext (by simp only [Fin.val_rev]; omega)
  simpa only [Function.comp_def, ht] using paddedLayer_transpose P t.rev

theorem intervalProd_transpose (P : UnknownOrderROABP F n d w) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ n) :
    P.transpose.intervalProd (n - b) (n - a) = (P.intervalProd a b).transpose := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [intervalProd_empty]
  · rw [← P.paddedIntervalProd_eq_intervalProd hb,
      ← P.transpose.paddedIntervalProd_eq_intervalProd (Nat.sub_le n a),
      show n - b + 1 = n + 1 - b by omega, show n - a = n + 1 - (a + 1) by omega]
    exact P.paddedIntervalProd_transpose (by omega) (by omega)

end UnknownOrderROABP

/-- Bridge from canonical `Cslib.Circuits.Arithmetic.IsROABP` into `UnknownOrderROABP`. -/
theorem isROABP_to_unknownOrderROABP {F : Type*} [Field F] {n w d : ℕ}
    {f : MvPolynomial (Fin n) F} (hf : IsROABP w d f) :
    ∃ P : UnknownOrderROABP F n d w, P.evalPoly = f := by
  classical
  obtain ⟨l, M, s, t, hnd, hdeg, rfl⟩ := hf
  set rest := (List.finRange n).filter (fun x => decide (x ∉ l))
  have hfull_nd : (l ++ rest).Nodup :=
    List.Nodup.append hnd ((List.nodup_finRange n).filter _) fun x hxl hxr => by
      simp [rest, hxl] at hxr
  have hlen : (l ++ rest).length = n := by
    simpa only [List.length_finRange] using
      ((List.perm_ext_iff_of_nodup hfull_nd (List.nodup_finRange n)).2 fun x => by
        simp [rest, em (x ∈ l)]).length_eq
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i : Fin n => (l ++ rest)[i.val]'(by omega))
    (Finite.injective_iff_bijective.1 fun _ _ hij =>
      Fin.ext ((List.Nodup.getElem_inj_iff hfull_nd).1 hij))
  have hslice : UnknownOrderROABP.sliceOrder π 0 n = l ++ rest :=
    List.ext_getElem (by simp [UnknownOrderROABP.sliceOrder, hlen])
      fun k _ _ => by simp [UnknownOrderROABP.sliceOrder, π]
  refine ⟨{
    order := π
    leftVec := fun i => if i = s then 1 else 0
    rightVec := fun j => if j = t then 1 else 0
    layer := fun k => if π k ∈ l then M (π k) else 1
    layer_natDegree_le := fun k i j => by
      by_cases hk : π k ∈ l <;> simp [hk, hdeg, Matrix.one_apply, apply_ite]
  }, ?_⟩
  have hrest_one : (rest.map fun i => (if i ∈ l then M i else 1).map
      (Polynomial.aeval (X i : MvPolynomial (Fin n) F))).prod = 1 :=
    List.prod_eq_one fun _ hA => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hA
      exact Matrix.ext fun _ _ => by
        simp [show x ∉ l by simpa [rest] using hx, Matrix.one_apply, apply_ite]
  simp [UnknownOrderROABP.evalPoly, UnknownOrderROABP.intervalProd, hslice, roabpProd,
    UnknownOrderROABP.layerByVar, hrest_one,
    List.map_congr_left (l := l) (fun x hx => by simp [hx] : ∀ x ∈ l,
      (if x ∈ l then M x else 1).map (Polynomial.aeval (X x : MvPolynomial (Fin n) F)) =
        (M x).map (Polynomial.aeval (X x : MvPolynomial (Fin n) F))), apply_ite C]

/-- Generic rank of a polynomial matrix over `FractionRing (MvPolynomial σ F)`. -/
@[expose] noncomputable def genericRank {σ F : Type*} [Field F] {m k : ℕ}
    (M : Matrix (Fin m) (Fin k) (MvPolynomial σ F)) : ℕ :=
  (M.map (algebraMap (MvPolynomial σ F) (FractionRing (MvPolynomial σ F)))).rank

/-- A polynomial lies in `Σ^[c] ROABP_F(n, d, w)` if it is a sum of `c` width-`w`, degree-`≤ d`
ROABPs in arbitrary, possibly distinct variable orders. -/
@[expose] def IsSumUnknownOrderROABP {F : Type*} [Field F] {n : ℕ} (c d w : ℕ)
    (f : MvPolynomial (Fin n) F) : Prop :=
  ∃ Ps : Fin c → UnknownOrderROABP F n d w, f = ∑ i : Fin c, (Ps i).evalPoly

/-- The class of total-degree-`≤ D` sums of `c` unknown-order width-`w` ROABPs of individual
degree at most `d`. -/
@[expose] def sumROABPClass (F : Type*) [Field F] (n c d w D : ℕ) :
    Set (MvPolynomial (Fin n) F) := {f | IsSumUnknownOrderROABP c d w f ∧ f.totalDegree ≤ D}

end Cslib.Circuits.Arithmetic.SumROABPPit
