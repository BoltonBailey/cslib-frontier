/-
Copyright (c) 2026 Tim Huber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tim Huber
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant.CaiChenLi.BlockPermanent
public import CslibFrontier.Foundations.Data.MvPolynomial.Hessian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.PowerSeries.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.HessianDeterminant
import CslibFrontier.Tactic.FinsetCard
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Two-parameter permanent deformation in characteristic ≠ 2 and low-order minors

This internal helper module defines the two-parameter permanent deformation `cclGenPoint`
(instantiated at `PowerSeries (RatFunc K)` as `cclPSPoint`, at `RatFunc (RatFunc K)` as
`cclPoint`, and at `Localization.Away (cclD K n)` in `CaiChenLi.lean`), the explicit kernel and
preimage vectors `cclV`, `cclW`, `cclZ`, `cclZ1`, and uniform low-order formulas for all minors,
gradient entries, and Hessian entries via `CaiChenLi.BlockPermanent`.

## Main definitions

* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclD`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclQ`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclAPS`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclA`: deformation cofactor, permanent with `(0, 0)`
  entry zeroed, and power-series / rational-function `(0, 0)` solutions.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclGenPoint`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclPSPoint`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclPoint`: parameterized, power-series, and
  rational-function deformation points.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclG`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclH`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclV`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclW`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclZ`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclZ1`: gradient/Hessian coefficients and explicit
  kernel/preimage vectors.

## Main results

* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.eval_permanent_cclPSPoint`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.eval_permanent_cclPoint`: vanishing of the generic
  permanent along the deformation.
* `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclG_zero_apply`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclG_one_apply`,
  `Cslib.Circuits.Arithmetic.CaiChenLi.Internal.cclH_zero_apply`: low-order gradient and Hessian
  entry formulas.
-/

public section

namespace Cslib.Circuits.Arithmetic.CaiChenLi.Internal

open MvPolynomial

/-! ### Definitions of the deformation, coefficients, and explicit vectors -/

/-- The `(0, 0)` permanent cofactor `D(t)` of the deformation matrix (`0` at `(0, 0)`, `s` at
`(1, 1)`, `1` on row `0`, column `0`, and remaining diagonal, `t` elsewhere off-diagonal). -/
@[expose] noncomputable def cclD (K : Type*) [Field K] (n : ℕ) : Polynomial (RatFunc K) :=
  cclBlock K (n := n) ∅ ∅

/-- The permanent `Q(t)` of the deformation matrix with `(0, 0)` entry set to `0`. -/
@[expose] noncomputable def cclQ (K : Type*) [Field K] (n : ℕ) : Polynomial (RatFunc K) :=
  ∑ r ∈ cclS n, ∑ c ∈ cclS n, cclBlock K {r} {c}

/-- The formal power series solution `a(t) = -Q(t) / D(t)` in `PowerSeries (RatFunc K)`. -/
@[expose] noncomputable def cclAPS (K : Type*) [Field K] (n : ℕ) : PowerSeries (RatFunc K) :=
  -(cclQ K n : PowerSeries (RatFunc K)) * Ring.inverse (cclD K n : PowerSeries (RatFunc K))

/-- The rational function solution `a = -Q / D` in `RatFunc (RatFunc K)`. -/
@[expose] noncomputable def cclA (K : Type*) [Field K] (n : ℕ) : RatFunc (RatFunc K) :=
  -algebraMap (Polynomial (RatFunc K)) (RatFunc (RatFunc K)) (cclQ K n) /
    algebraMap (Polynomial (RatFunc K)) (RatFunc (RatFunc K)) (cclD K n)

/-- Parameterized deformation point in any commutative ring `R` receiving `Polynomial (RatFunc K)`
via `φ`, with `(0, 0)` entry `a`. -/
@[expose] noncomputable def cclGenPoint {K R : Type*} [Field K] [CommRing R] {n : ℕ}
    (φ : Polynomial (RatFunc K) →+* R) (a : R) : Fin n × Fin n → R := fun p =>
  if p.1.val = 0 ∧ p.2.val = 0 then a
  else if p.1.val = 0 ∨ p.2.val = 0 then 1
  else if p.1.val = 1 ∧ p.2.val = 1 then φ (Polynomial.C RatFunc.X)
  else if p.1 = p.2 then 1
  else φ Polynomial.X

/-- The deformation point over `PowerSeries (RatFunc K)`. -/
@[expose] noncomputable def cclPSPoint (K : Type*) [Field K] (n : ℕ) :
    Fin n × Fin n → PowerSeries (RatFunc K) :=
  cclGenPoint Polynomial.coeToPowerSeries.ringHom (cclAPS K n)

/-- The deformation point over `RatFunc (RatFunc K)`. -/
@[expose] noncomputable def cclPoint (K : Type*) [Field K] (n : ℕ) :
    Fin n × Fin n → RatFunc (RatFunc K) :=
  cclGenPoint (algebraMap (Polynomial (RatFunc K)) (RatFunc (RatFunc K))) (cclA K n)

/-- The `d`-th power-series coefficient of the permanent gradient at `cclPSPoint`. -/
@[expose] noncomputable def cclG (K : Type*) [Field K] (n d : ℕ) : Fin n × Fin n → RatFunc K :=
  fun p => PowerSeries.coeff d (gradient (cclPSPoint K n)
    (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent p)

/-- The `d`-th power-series coefficient of the permanent Hessian at `cclPSPoint`. -/
@[expose] noncomputable def cclH (K : Type*) [Field K] (n d : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) (RatFunc K) :=
  Matrix.of fun p q => PowerSeries.coeff d (hessian (cclPSPoint K n)
    (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent p q)

/-- Explicit kernel vector `v_k` of `cclH K n 0` for `2 ≤ k.val`. -/
@[expose] noncomputable def cclV (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    Fin n × Fin n → RatFunc K := fun p =>
  let s : RatFunc K := RatFunc.X
  if p.1.val = 0 ∧ p.2.val = 0 then (1 - s) / s
  else if (p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 0) then -1
  else if p.1.val = 1 ∧ p.2.val = 1 then -s
  else if (p.1.val = 0 ∧ p.2 = k) ∨ (p.1 = k ∧ p.2.val = 0) ∨ (p.1 = k ∧ p.2 = k) then 1
  else 0

/-- Explicit vector `w_k` satisfying `H₀ *ᵥ w_k = H₁ *ᵥ v_k` for `2 ≤ k.val`. -/
@[expose] noncomputable def cclW (K : Type*) [Field K] (n : ℕ) (k : Fin n) :
    Fin n × Fin n → RatFunc K := fun p =>
  let s : RatFunc K := RatFunc.X
  if p.1.val = 0 ∧ p.2.val = 0 then
    (s - 1) * (((n : RatFunc K) - 3) * (s + 2) + 2) / (s * (s + 1))
  else if (p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 0) then
    ((n : RatFunc K) - 1) / (s + 1)
  else if (p.1.val = 0 ∧ p.2 = k) ∨ (p.1 = k ∧ p.2.val = 0) then
    -(((n : RatFunc K) - 3) * s + ((n : RatFunc K) + 1)) / (2 * (s + 1))
  else if (p.1.val = 1 ∧ p.2 = k) ∨ (p.1 = k ∧ p.2.val = 1) then
    (s - 1) / (s + 1)
  else if (p.1.val = 0 ∧ 2 ≤ p.2.val) ∨ (2 ≤ p.1.val ∧ p.2.val = 0) then
    (s - 1) / (2 * (s + 1))
  else if (p.1.val = 1 ∧ 2 ≤ p.2.val) ∨ (2 ≤ p.1.val ∧ p.2.val = 1) then
    s / (s + 1)
  else if (2 ≤ p.1.val ∧ p.2 = k) ∨ (p.1 = k ∧ 2 ≤ p.2.val) then
    if p.1 = p.2 then 0 else -(1 / 2)
  else 0

/-- Explicit preimage `z` satisfying `H₀ *ᵥ z = g₀`. -/
@[expose] noncomputable def cclZ (K : Type*) [Field K] (n : ℕ) :
    Fin n × Fin n → RatFunc K := fun p =>
  let s : RatFunc K := RatFunc.X
  if p.1.val = 0 ∧ p.2.val = 0 then -s⁻¹
  else if (p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 0) then 1
  else if p.1.val = 1 ∧ p.2.val = 1 then s
  else 0

/-- Explicit preimage `z₁` satisfying `H₀ *ᵥ z₁ = g₁ - H₁ *ᵥ z`. -/
@[expose] noncomputable def cclZ1 (K : Type*) [Field K] (n : ℕ) : Fin n × Fin n → RatFunc K :=
  fun p =>
  let s : RatFunc K := RatFunc.X
  if p.1.val = 0 ∧ p.2.val = 0 then -2 * ((n : RatFunc K) - 2) / (s * (s + 1))
  else if (p.1.val = 0 ∧ p.2.val = 1) ∨ (p.1.val = 1 ∧ p.2.val = 0) then
    ((n : RatFunc K) - 2) / (s + 1)
  else if (p.1.val = 0 ∧ 2 ≤ p.2.val) ∨ (2 ≤ p.1.val ∧ p.2.val = 0) then -1 / (s + 1)
  else if (p.1.val = 1 ∧ 2 ≤ p.2.val) ∨ (2 ≤ p.1.val ∧ p.2.val = 1) then s / (s + 1)
  else 0

/-! ### Basic field, binomial, and cardinality identities -/

/-- `2` is nonzero in `RatFunc K` whenever `(2 : K) ≠ 0`. -/
lemma ccl_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (2 : RatFunc K) ≠ 0 := by
  simpa only [map_ofNat, map_zero] using (algebraMap K (RatFunc K)).injective.ne h2

private lemma ccl_X_add_C_ne_zero {K : Type*} [Field K] (c : K) :
    (RatFunc.X + algebraMap K (RatFunc K) c : RatFunc K) ≠ 0 := fun h =>
  Polynomial.X_add_C_ne_zero c (RatFunc.algebraMap_injective K (by
    simpa only [map_add, map_zero, RatFunc.algebraMap_X,
      IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K),
      Polynomial.algebraMap_eq] using h))

/-- `RatFunc.X + 1 ≠ 0` in `RatFunc K`. -/
lemma ccl_X_add_one_ne_zero {K : Type*} [Field K] :
    (RatFunc.X + 1 : RatFunc K) ≠ 0 := by
  simpa only [map_one] using ccl_X_add_C_ne_zero (K := K) 1

/-- `RatFunc.X - 1 ≠ 0` in `RatFunc K`. -/
lemma ccl_X_sub_one_ne_zero {K : Type*} [Field K] :
    (RatFunc.X - 1 : RatFunc K) ≠ 0 := by
  rw [sub_eq_add_neg]
  simpa only [map_neg, map_one] using ccl_X_add_C_ne_zero (K := K) (-1)

/-- `RatFunc.X + 2 ≠ 0` in `RatFunc K`. -/
lemma ccl_X_add_two_ne_zero {K : Type*} [Field K] :
    (RatFunc.X + 2 : RatFunc K) ≠ 0 := by
  simpa only [map_ofNat] using ccl_X_add_C_ne_zero (K := K) 2

/-- Cast binomial identity `2 * choose m 2 = m * (m - 1)` in `RatFunc K`. -/
lemma ccl_two_mul_choose_two {K : Type*} [Field K] (m : ℕ) :
    2 * (m.choose 2 : RatFunc K) = (m : RatFunc K) * ((m : RatFunc K) - 1) := by
  have hnat : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]
  cases m with
  | zero => simp
  | succ m =>
    have := congrArg (Nat.cast (R := RatFunc K)) hnat
    push_cast at this
    rw [this]; push_cast; ring

/-- Cast binomial identity `3 * choose m 3 = (m - 2) * choose m 2` in `RatFunc K`. -/
lemma ccl_three_mul_choose_three {K : Type*} [Field K] (m : ℕ) :
    3 * (m.choose 3 : RatFunc K) = ((m : RatFunc K) - 2) * (m.choose 2 : RatFunc K) := by
  have hnat : 3 * m.choose 3 = (m - 2) * m.choose 2 := by
    have h := Nat.choose_succ_right_eq m 2
    linarith
  cases m with
  | zero => simp
  | succ m => cases m with
    | zero => simp [Nat.choose_eq_zero_of_lt (show 1 < 3 by omega)]
    | succ m =>
      have := congrArg (Nat.cast (R := RatFunc K)) hnat
      push_cast at this
      simpa only [show m + 1 + 1 - 2 = m by omega,
        show ((m + 1 + 1 : ℕ) : RatFunc K) - 2 = m by push_cast; ring] using this

/-- Cardinality of `cclS n` is `n - 1` for `4 ≤ n`. -/
lemma cclS_card {n : ℕ} (hn : 4 ≤ n) : (cclS n).card = n - 1 := by
  have : cclS n = Finset.univ.erase (cclZ0 hn) := by
    ext i; simp only [cclS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true, ne_eq, Fin.ext_iff, cclZ0]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `cclT n` is `n - 2` for `4 ≤ n`. -/
lemma cclT_card {n : ℕ} (hn : 4 ≤ n) : (cclT n).card = n - 2 := by
  have : cclT n = (cclS n).erase (cclZ1Idx hn) := by
    ext i; simp only [cclT, cclS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      ne_eq, Fin.ext_iff, cclZ1Idx]; omega
  have hmem : cclZ1Idx hn ∈ cclS n := Finset.mem_filter.2 ⟨Finset.mem_univ _, one_ne_zero⟩
  rw [this, Finset.card_erase_of_mem hmem, cclS_card hn]; omega

/-- Membership `cclZ1Idx hn ∈ cclS n` for `4 ≤ n`. -/
lemma cclZ1Idx_mem_cclS {n : ℕ} (hn : 4 ≤ n) : cclZ1Idx hn ∈ cclS n :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, one_ne_zero⟩

/-- Every diagonal weight `cclDiagWeight K i` is nonzero. -/
lemma cclDiagWeight_ne_zero {K : Type*} [Field K] {n : ℕ} (i : Fin n) :
    cclDiagWeight K i ≠ 0 := by
  dsimp only [cclDiagWeight]; split_ifs
  · exact RatFunc.X_ne_zero
  · exact one_ne_zero

private lemma cclElem_zero_eq_div {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (U : Finset (Fin n)) :
    cclElem K 0 (cclS n \ U) =
      (RatFunc.X : RatFunc K) / ∏ i ∈ U, cclDiagWeight K i := by
  rw [cclElem_zero hn]
  by_cases h1 : cclZ1Idx hn ∈ U
  · have hnot : cclZ1Idx hn ∉ cclS n \ U := fun h => (Finset.mem_sdiff.1 h).2 h1
    rw [ite_eq_right hnot, ← Finset.mul_prod_erase U _ h1]
    have hrest : ∏ i ∈ U.erase (cclZ1Idx hn), cclDiagWeight K i = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne : i.val ≠ 1 := fun h => (Finset.mem_erase.1 hi).1 (Fin.ext h)
        simp only [cclDiagWeight, hne, ↓reduceIte]
    have hd1 : cclDiagWeight K (cclZ1Idx hn) = RatFunc.X := by
      simp only [cclDiagWeight, cclZ1Idx, ↓reduceIte]
    rw [hd1, hrest, mul_one, div_self RatFunc.X_ne_zero]
  · have hmem : cclZ1Idx hn ∈ cclS n \ U := Finset.mem_sdiff.2 ⟨cclZ1Idx_mem_cclS hn, h1⟩
    rw [ite_eq_left hmem]
    have hprod : ∏ i ∈ U, cclDiagWeight K i = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hne : i.val ≠ 1 := fun h => h1 ((show i = cclZ1Idx hn from Fin.ext h) ▸ hi)
        simp only [cclDiagWeight, hne, ↓reduceIte]
    rw [hprod, div_one]

/-- Exact formula for `cclElem K (j + 1) (cclS n \ U)` when `U ⊆ cclS n`. -/
lemma cclElem_succ_sdiff {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (j : ℕ)
    {U : Finset (Fin n)} (hU : U ⊆ cclS n) :
    cclElem K (j + 1) (cclS n \ U) =
      if cclZ1Idx hn ∈ U then ((n - 1 - U.card).choose (j + 1) : RatFunc K)
      else ((n - 2 - U.card).choose (j + 1) : RatFunc K) * RatFunc.X +
        ((n - 2 - U.card).choose j : RatFunc K) := by
  rw [cclElem_eq_ite hn j, Finset.card_sdiff_of_subset hU, cclS_card hn]
  by_cases h1 : cclZ1Idx hn ∈ U
  · rw [ite_eq_right (fun h => (Finset.mem_sdiff.1 h).2 h1), ite_eq_left h1]
  · rw [ite_eq_left (Finset.mem_sdiff.2 ⟨cclZ1Idx_mem_cclS hn, h1⟩), ite_eq_right h1,
      show n - 1 - U.card - 1 = n - 2 - U.card by omega]
    by_cases hle : U.card + 2 ≤ n
    · ring
    · have hS := cclS_card hn
      have h1m := cclZ1Idx_mem_cclS hn
      finset_card

/-! ### Exact coefficients of `cclD`, `cclQ`, `cclAPS` -/

/-- Power-series coefficient `2` of a product `a * b`. -/
lemma cclCoeff_mul_two {R : Type*} [Semiring R] (a b : PowerSeries R) :
    PowerSeries.coeff 2 (a * b) =
      PowerSeries.coeff 0 a * PowerSeries.coeff 2 b +
        PowerSeries.coeff 1 a * PowerSeries.coeff 1 b +
        PowerSeries.coeff 2 a * PowerSeries.coeff 0 b := by
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Constant coefficient of `cclD K n` is `RatFunc.X`. -/
lemma cclD_coeff_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    (cclD K n).coeff 0 = RatFunc.X := by
  rw [cclD, cclBlock_coeff_zero (Finset.empty_subset _) (Finset.empty_subset _) rfl]
  simp only [Finset.card_empty, ↓reduceIte, Finset.union_empty,
    Finset.sdiff_empty, cclElem_zero hn, cclZ1Idx_mem_cclS hn]

private lemma cclD_coeff_one {K : Type*} [Field K] {n : ℕ} :
    (cclD K n).coeff 1 = 0 := by
  rw [cclD, cclBlock_coeff_one (Finset.empty_subset _) (Finset.empty_subset _) rfl]
  rw [Finset.sdiff_self, Finset.card_empty, ite_eq_right Nat.zero_ne_one]

/-- Quadratic coefficient of `cclD K n`. -/
lemma cclD_coeff_two {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    (cclD K n).coeff 2 = ((n : RatFunc K) - 2) + ((n - 2).choose 2 : RatFunc K) * RatFunc.X := by
  rw [cclD, cclBlock_coeff_two (Finset.empty_subset _) (Finset.empty_subset _) rfl]
  simp only [Finset.card_empty, ↓reduceIte, Finset.union_empty,
    Finset.sdiff_empty, show (2 : ℕ) = 1 + 1 from rfl, cclElem_eq_ite hn 1,
    cclZ1Idx_mem_cclS hn, cclS_card hn, show n - 1 - 1 = n - 2 by omega, Nat.choose_one_right]
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]

private lemma cclQ_coeff_eq {K : Type*} [Field K] (n d : ℕ) :
    (cclQ K n).coeff d = ∑ r ∈ cclS n, ∑ c ∈ cclS n, (cclBlock K {r} {c}).coeff d := by
  rw [cclQ]
  change (Polynomial.lcoeff (RatFunc K) d) _ = _
  simp only [map_sum]; rfl

private lemma cclQ_coeff_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    (cclQ K n).coeff 0 = ((n : RatFunc K) - 2) * RatFunc.X + 1 := by
  rw [cclQ_coeff_eq]
  have h := sum_sum_cclBlock_coeff_zero (K := K) (n := n) (R := ∅) (C := ∅)
    (Finset.empty_subset _) (Finset.empty_subset _) rfl
  rw [show (1 : ℕ) = 0 + 1 from rfl] at h
  simp only [Finset.sdiff_empty, Finset.card_empty, ↓reduceIte, Finset.union_empty,
    cclElem_eq_ite hn 0, cclZ1Idx_mem_cclS hn, cclS_card hn,
    show n - 1 - 1 = n - 2 by omega] at h
  change (∑ r ∈ cclS n, ∑ c ∈ cclS n, (cclBlock K {r} {c}).coeff 0) = _ at h
  rw [h, show (0 : ℕ) + 1 = 1 from rfl, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.cast_one, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]; ring

private lemma cclQ_coeff_one {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    (cclQ K n).coeff 1 =
      2 * ((n : RatFunc K) - 2) + ((n : RatFunc K) - 2) * ((n : RatFunc K) - 3) * RatFunc.X := by
  rw [cclQ_coeff_eq]
  have h := sum_sum_cclBlock_coeff_one (K := K) (n := n) (R := ∅) (C := ∅)
    (Finset.empty_subset _) (Finset.empty_subset _) rfl
  simp only [Finset.sdiff_empty, Finset.card_empty,
    ↓reduceIte, Finset.union_empty, show (2 : ℕ) = 1 + 1 from rfl, cclElem_eq_ite hn 1,
    cclZ1Idx_mem_cclS hn, cclS_card hn, show n - 1 - 1 = n - 2 by omega,
    Nat.choose_one_right] at h
  have h2c := ccl_two_mul_choose_two (K := K) (n - 2)
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h2c
  change (∑ r ∈ cclS n, ∑ c ∈ cclS n, (cclBlock K {r} {c}).coeff 1) = _ at h
  rw [h, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  linear_combination RatFunc.X * h2c

/-- Quadratic coefficient of `cclQ K n`. -/
lemma cclQ_coeff_two {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    (cclQ K n).coeff 2 =
      3 * ((n - 2).choose 2 : RatFunc K) * (3 + ((n : RatFunc K) - 4) * RatFunc.X) := by
  rw [cclQ_coeff_eq]
  have h := sum_sum_cclBlock_coeff_two (K := K) (n := n) (R := ∅) (C := ∅)
    (Finset.empty_subset _) (Finset.empty_subset _) rfl
  simp only [Finset.sdiff_empty, Finset.card_empty,
    ↓reduceIte, Finset.union_empty, show (3 : ℕ) = 2 + 1 from rfl, cclElem_eq_ite hn 2,
    cclZ1Idx_mem_cclS hn, cclS_card hn, show n - 1 - 1 = n - 2 by omega] at h
  have h3c := ccl_three_mul_choose_three (K := K) (n - 2)
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h3c
  change (∑ r ∈ cclS n, ∑ c ∈ cclS n, (cclBlock K {r} {c}).coeff 2) = _ at h
  rw [h]; linear_combination 3 * RatFunc.X * h3c

/-- `cclD K n` is a nonzero polynomial for `4 ≤ n`. -/
lemma cclD_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) : cclD K n ≠ 0 := fun h0 => by
  have hc := cclD_coeff_zero (K := K) hn
  rw [h0, Polynomial.coeff_zero] at hc
  exact RatFunc.X_ne_zero hc.symm

/-- `cclD K n` is a unit in `PowerSeries (RatFunc K)` for `4 ≤ n`. -/
lemma cclD_ps_isUnit {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    IsUnit (Polynomial.coeToPowerSeries.ringHom (cclD K n)) :=
  PowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    change PowerSeries.coeff 0 (cclD K n : PowerSeries (RatFunc K)) ≠ 0
    rw [Polynomial.coeff_coe, cclD_coeff_zero hn]
    exact RatFunc.X_ne_zero))

/-- Defining power-series relation `cclAPS K n * cclD K n = -cclQ K n`. -/
lemma cclAPS_mul_cclD {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    cclAPS K n * (cclD K n : PowerSeries (RatFunc K)) = -(cclQ K n : PowerSeries (RatFunc K)) := by
  rw [cclAPS, mul_assoc, Ring.inverse_mul_cancel _ (cclD_ps_isUnit hn), mul_one]

/-- Constant coefficient of `cclAPS K n`. -/
lemma cclAPS_coeff_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff 0 (cclAPS K n) = -((n : RatFunc K) - 2) - (RatFunc.X : RatFunc K)⁻¹ := by
  have h0 := congrArg (PowerSeries.coeff 0) (cclAPS_mul_cclD (K := K) hn)
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    map_neg, Polynomial.coeff_coe, Polynomial.coeff_coe,
    cclD_coeff_zero hn, cclQ_coeff_zero hn] at h0
  have hx : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  field_simp [hx] at h0 ⊢; linear_combination h0

/-- Linear coefficient of `cclAPS K n`. -/
lemma cclAPS_coeff_one {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff 1 (cclAPS K n) =
      -((n : RatFunc K) - 2) * ((n : RatFunc K) - 3) -
        2 * ((n : RatFunc K) - 2) * (RatFunc.X : RatFunc K)⁻¹ := by
  have h1 := congrArg (PowerSeries.coeff 1) (cclAPS_mul_cclD (K := K) hn)
  rw [PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, map_neg,
    Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_coe, cclD_coeff_zero hn,
    cclD_coeff_one, cclQ_coeff_one hn, zero_mul, add_zero] at h1
  have hx : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  field_simp [hx] at h1 ⊢; linear_combination h1

/-- Quadratic coefficient of `cclAPS K n`. -/
lemma cclAPS_coeff_two {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    PowerSeries.coeff 2 (cclAPS K n) =
      -((cclQ K n).coeff 2 + PowerSeries.coeff 0 (cclAPS K n) * (cclD K n).coeff 2) *
        (RatFunc.X : RatFunc K)⁻¹ := by
  have h2 := congrArg (PowerSeries.coeff 2) (cclAPS_mul_cclD (K := K) hn)
  rw [cclCoeff_mul_two, map_neg, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_coe, cclD_coeff_zero hn, cclD_coeff_one, mul_zero, add_zero] at h2
  rw [eq_mul_inv_iff_mul_eq₀ (RatFunc.X_ne_zero (K := K))]; linear_combination h2

/-- `cclA K n ≠ 0` when `(n : K) - 1 = 0`. -/
lemma cclA_ne_zero_of_sub_one_eq_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    (hn1 : (n : K) - 1 = 0) : cclA K n ≠ 0 := by
  let φ : Polynomial (RatFunc K) →+* RatFunc (RatFunc K) := algebraMap _ _
  have hφ : Function.Injective φ := RatFunc.algebraMap_injective (RatFunc K)
  have hD : φ (cclD K n) ≠ 0 := (map_ne_zero_iff φ hφ).2 (cclD_ne_zero hn)
  have hQ : φ (cclQ K n) ≠ 0 := (map_ne_zero_iff φ hφ).2 fun h0 => by
    have hc := cclQ_coeff_zero (K := K) hn; rw [h0, Polynomial.coeff_zero] at hc
    have hn_cast : (n : RatFunc K) = 1 := by
      rw [← map_natCast (algebraMap K (RatFunc K)), sub_eq_zero.1 hn1, map_one]
    rw [hn_cast] at hc
    exact ccl_X_sub_one_ne_zero (K := K) (by linear_combination hc)
  exact div_ne_zero (neg_ne_zero.2 hQ) hD

/-! ### Parameterized minors and unified reduction to `cclBlock` -/

/-- Mapping `cclGenPoint` along a ring homomorphism commutes with its base map and `(0, 0)`
entry. -/
lemma cclGenPoint_map {K R₁ R₂ : Type*} [Field K] [CommRing R₁] [CommRing R₂] {n : ℕ}
    (f : R₁ →+* R₂) (φ : Polynomial (RatFunc K) →+* R₁) (ψ : Polynomial (RatFunc K) →+* R₂)
    (a : R₁) (b : R₂) (hφ : ∀ r, f (φ r) = ψ r) (ha : f a = b) :
    f ∘ cclGenPoint (n := n) φ a = cclGenPoint (n := n) ψ b := funext fun p => by
  dsimp only [Function.comp_apply, cclGenPoint]
  split_ifs
  · exact ha
  · exact map_one f
  · exact hφ _
  · exact map_one f
  · exact hφ _

/-- Minor of `cclGenPoint φ a` obtained by deleting row set `R` and column set `C`. -/
noncomputable def cclGenMinor {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ}
    (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀) (R C : Finset (Fin n)) : R₀ :=
  Cslib.ForMathlib.Matrix.permOn (Matrix.of fun i j => cclGenPoint φ a (i, j))
    (Finset.univ \ R) (Finset.univ \ C)

private lemma cclGenPoint_block_entry {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ}
    (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀) {i j : Fin n}
    (hi : i ∈ cclS n) (hj : j ∈ cclS n) :
    cclGenPoint φ a (i, j) =
      φ (if i = j then Polynomial.C (cclDiagWeight K j) else Polynomial.X) := by
  have hi0 : i.val ≠ 0 := (Finset.mem_filter.1 hi).2
  have hj0 : j.val ≠ 0 := (Finset.mem_filter.1 hj).2
  dsimp only [cclGenPoint, cclDiagWeight]
  simp only [hi0, hj0, false_and, or_self, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; by_cases h1 : i.val = 1
    · simp only [h1, and_self, ↓reduceIte]
    · simp only [h1, false_and, ↓reduceIte, map_one]
  · have h1 : ¬(i.val = 1 ∧ j.val = 1) := fun ⟨x, y⟩ => hij (Fin.ext (x.trans y.symm))
    simp only [h1, hij, ↓reduceIte]

private lemma cclGenPoint_transpose {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ}
    (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀) (p : Fin n × Fin n) :
    cclGenPoint φ a (p.2, p.1) = cclGenPoint φ a p := by
  dsimp only [cclGenPoint]; simp only [and_comm, or_comm, eq_comm]

private lemma cclGenMinor_swap {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ}
    (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀) (R C : Finset (Fin n)) :
    cclGenMinor φ a C R = cclGenMinor φ a R C := by
  let M : Matrix (Fin n) (Fin n) R₀ := Matrix.of fun i j => cclGenPoint φ a (i, j)
  have hT : Matrix.transpose M = M := Matrix.ext fun i j => cclGenPoint_transpose φ a (i, j)
  rw [cclGenMinor, cclGenMinor, ← Cslib.ForMathlib.Matrix.permOn_transpose, hT]

private lemma cclUniv_sdiff_eq_cclS {n : ℕ} (hn : 4 ≤ n) {A : Finset (Fin n)}
    (hA : cclZ0 hn ∈ A) : Finset.univ \ A = cclS n \ A.erase (cclZ0 hn) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, cclS, Finset.mem_filter,
    Finset.mem_erase, ne_eq, Fin.ext_iff, cclZ0]
  constructor
  · intro hx; exact ⟨fun h => hx (by rwa [show x = cclZ0 hn from Fin.ext h]),
      fun ⟨_, hA'⟩ => hx hA'⟩
  · rintro ⟨hx0, hnot⟩ hxA; exact hnot ⟨hx0, hxA⟩

private lemma cclGenMinor_mem_both {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ} (hn : 4 ≤ n)
    (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀)
    {R C : Finset (Fin n)} (hR : cclZ0 hn ∈ R) (hC : cclZ0 hn ∈ C) :
    cclGenMinor φ a R C = φ (cclBlock K (R.erase (cclZ0 hn)) (C.erase (cclZ0 hn))) := by
  rw [cclGenMinor, cclUniv_sdiff_eq_cclS hn hR, cclUniv_sdiff_eq_cclS hn hC, cclBlock,
    Cslib.ForMathlib.Matrix.map_permOn]
  refine Cslib.ForMathlib.Matrix.permOn_congr fun i hi j hj => ?_
  rw [Matrix.of_apply, Matrix.map_apply,
    cclGenPoint_block_entry φ a (Finset.mem_sdiff.1 hi).1 (Finset.mem_sdiff.1 hj).1]
  refine congrArg φ ?_
  by_cases hij : i = j
  · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, ↓reduceIte, mul_zero, add_zero]
  · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, hij, ↓reduceIte, mul_one, zero_add]

private lemma cclGenMinor_mem_right {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ} (hn : 4 ≤ n)
    (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀)
    {R C : Finset (Fin n)} (hR : cclZ0 hn ∉ R) (hC : cclZ0 hn ∈ C) :
    cclGenMinor φ a R C =
      ∑ c ∈ cclS n \ C.erase (cclZ0 hn),
        φ (cclBlock K R (insert c (C.erase (cclZ0 hn)))) := by
  have hz : cclZ0 hn ∈ Finset.univ \ R := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hR⟩
  rw [cclGenMinor, Cslib.ForMathlib.Matrix.permOn_laplace _ hz,
    cclUniv_sdiff_eq_cclS hn hC]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc0 : c.val ≠ 0 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hc).1).2
  have h1 : cclGenPoint φ a (cclZ0 hn, c) = 1 := by
    dsimp only [cclGenPoint, cclZ0]; simp only [hc0, and_false, true_or, ↓reduceIte]
  rw [Matrix.of_apply, h1, one_mul, ← Finset.sdiff_insert, ← cclUniv_sdiff_eq_cclS hn hC,
    ← Finset.sdiff_insert]
  change cclGenMinor φ a (insert (cclZ0 hn) R) (insert c C) = _
  rw [cclGenMinor_mem_both hn φ a (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hC),
    Finset.erase_insert hR, Finset.erase_insert_of_ne (fun h => hc0 (congrArg Fin.val h))]

private lemma cclGenMinor_mem_left {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ} (hn : 4 ≤ n)
    (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀)
    {R C : Finset (Fin n)} (hR : cclZ0 hn ∈ R) (hC : cclZ0 hn ∉ C) :
    cclGenMinor φ a R C =
      ∑ r ∈ cclS n \ R.erase (cclZ0 hn),
        φ (cclBlock K (insert r (R.erase (cclZ0 hn))) C) := by
  rw [← cclGenMinor_swap, cclGenMinor_mem_right hn φ a hC hR]
  exact Finset.sum_congr rfl fun _ _ => congrArg φ (cclBlock_swap _ _)

private lemma cclGenMinor_split_zero {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ} (hn : 4 ≤ n)
    (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀)
    {R C : Finset (Fin n)} (hR : cclZ0 hn ∉ R) (hC : cclZ0 hn ∉ C) :
    cclGenMinor φ a R C =
      a * φ (cclBlock K R C) +
        ∑ r ∈ cclS n \ R, ∑ c ∈ cclS n \ C, φ (cclBlock K (insert r R) (insert c C)) := by
  have hzR : cclZ0 hn ∈ Finset.univ \ R := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hR⟩
  have hzC : cclZ0 hn ∈ Finset.univ \ C := Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hC⟩
  have heraseC : (Finset.univ \ C).erase (cclZ0 hn) = cclS n \ C := by
    ext x; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, true_and, cclS,
      Finset.mem_filter, ne_eq, Fin.ext_iff, cclZ0]
  rw [cclGenMinor, Cslib.ForMathlib.Matrix.permOn_laplace _ hzR,
    ← Finset.add_sum_erase _ _ hzC]
  congr 1
  · have h0 : cclGenPoint φ a (cclZ0 hn, cclZ0 hn) = a := by
      dsimp only [cclGenPoint, cclZ0]; simp only [and_self, ↓reduceIte]
    rw [Matrix.of_apply, h0, ← Finset.sdiff_insert, ← Finset.sdiff_insert]
    change a * cclGenMinor φ a (insert (cclZ0 hn) R) (insert (cclZ0 hn) C) = _
    rw [cclGenMinor_mem_both hn φ a (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _),
      Finset.erase_insert hR, Finset.erase_insert hC]
  · rw [heraseC, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc0 : c.val ≠ 0 := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hc).1).2
    have h1 : cclGenPoint φ a (cclZ0 hn, c) = 1 := by
      dsimp only [cclGenPoint, cclZ0]; simp only [hc0, and_false, true_or, ↓reduceIte]
    rw [Matrix.of_apply, h1, one_mul, ← Finset.sdiff_insert, ← Finset.sdiff_insert]
    change cclGenMinor φ a (insert (cclZ0 hn) R) (insert c C) = _
    rw [cclGenMinor_mem_left hn φ a (Finset.mem_insert_self _ _)
        (fun h => (Finset.mem_insert.1 h).elim (fun he => hc0 (congrArg Fin.val he).symm) hC),
      Finset.erase_insert hR]

private theorem eval_permanent_cclGenPoint {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ}
    (hn : 4 ≤ n) (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀)
    (ha : a * φ (cclD K n) = -φ (cclQ K n)) :
    eval (cclGenPoint φ a) (Matrix.mvPolynomialX (Fin n) (Fin n) R₀).permanent = 0 := by
  have h := cclGenMinor_split_zero hn φ a (R := ∅) (C := ∅)
    (Finset.notMem_empty _) (Finset.notMem_empty _)
  simp only [Finset.sdiff_empty] at h
  change _ = a * φ (cclBlock K ∅ ∅) + ∑ r ∈ cclS n, ∑ c ∈ cclS n, φ (cclBlock K {r} {c}) at h
  have hQ : (∑ r ∈ cclS n, ∑ c ∈ cclS n, φ (cclBlock K {r} {c})) = φ (cclQ K n) := by
    rw [cclQ, map_sum]; exact Finset.sum_congr rfl fun _ _ => (map_sum _ _ _).symm
  rw [show cclBlock K (∅ : Finset (Fin n)) ∅ = cclD K n from rfl, hQ, ha, neg_add_cancel] at h
  rw [← h, cclGenMinor, Finset.sdiff_empty, ← Cslib.ForMathlib.Matrix.permanent_eq_permOn]
  simp only [Matrix.permanent, map_sum, map_prod, Matrix.mvPolynomialX_apply, Matrix.of_apply,
    eval_X]

/-- The generic permanent vanishes at `cclPSPoint K n`. -/
theorem eval_permanent_cclPSPoint {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    eval (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent = 0 :=
  eval_permanent_cclGenPoint hn Polynomial.coeToPowerSeries.ringHom (cclAPS K n)
    (cclAPS_mul_cclD hn)

/-- The generic permanent vanishes at `cclPoint K n`. -/
theorem eval_permanent_cclPoint {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    eval (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent = 0 := by
  let φ : Polynomial (RatFunc K) →+* RatFunc (RatFunc K) := algebraMap _ _
  have hD : φ (cclD K n) ≠ 0 :=
    (map_ne_zero_iff φ (RatFunc.algebraMap_injective _)).2 (cclD_ne_zero hn)
  exact eval_permanent_cclGenPoint hn φ (cclA K n)
    (by dsimp only [cclA]; exact div_mul_cancel₀ _ hD)

private lemma gradient_cclGenPoint_eq_minor {K R₀ : Type*} [Field K] [CommRing R₀] {n : ℕ}
    (φ : Polynomial (RatFunc K) →+* R₀) (a : R₀) (p : Fin n × Fin n) :
    gradient (cclGenPoint φ a) (Matrix.mvPolynomialX (Fin n) (Fin n) R₀).permanent p =
      cclGenMinor φ a {p.1} {p.2} := by
  let M : Matrix (Fin n) (Fin n) R₀ := Matrix.of fun i j => cclGenPoint φ a (i, j)
  rw [Matrix.permanent_mvPolynomialX_eq_sum, Cslib.ForMathlib.Matrix.gradient_sum_smul_prod_X]
  simp only [one_mul, ← Finset.sum_filter]
  have h := Cslib.ForMathlib.Matrix.sum_perm_filter_prod_sdiff_eq_permOn
    (Matrix.transpose M) {p.2} (fun _ => p.1)
    (by simp only [Finset.coe_singleton, Set.injOn_singleton])
  simp only [Finset.mem_singleton, forall_eq, Finset.image_singleton,
    Finset.sdiff_singleton_eq_erase, Matrix.transpose_apply, M, Matrix.of_apply] at h
  rw [h, ← Finset.sdiff_singleton_eq_erase, ← Finset.sdiff_singleton_eq_erase,
    Cslib.ForMathlib.Matrix.permOn_transpose]
  rfl

private lemma cclG_eq_minor {K : Type*} [Field K] {n d : ℕ} (a : Fin n × Fin n) :
    cclG K n d a = PowerSeries.coeff d
      (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) {a.1} {a.2}) := by
  rw [cclG, cclPSPoint, gradient_cclGenPoint_eq_minor]

/-- Minor formula for entries of `cclH K n d`. -/
lemma cclH_eq_minor {K : Type*} [Field K] {n d : ℕ} (a b : Fin n × Fin n) :
    cclH K n d a b =
      if a.1 = b.1 ∨ a.2 = b.2 then 0
      else PowerSeries.coeff d
        (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) {a.1, b.1} {a.2, b.2}) := by
  rw [cclH, Matrix.of_apply, Matrix.permanent_mvPolynomialX_eq_sum, Matrix.hessian_sum_smul_prod_X]
  split_ifs with h
  · rw [Finset.sum_eq_zero fun σ _ => ite_eq_right fun ⟨hcc, h1, h2⟩ =>
      h.elim (fun hr => hcc (σ.injective (h1.trans (hr.trans h2.symm)))) hcc, map_zero]
  · push Not at h
    obtain ⟨hr, hc⟩ := h
    congr 1
    let M : Matrix (Fin n) (Fin n) (PowerSeries (RatFunc K)) :=
      Matrix.of fun i j => cclPSPoint K n (i, j)
    let c : Fin n → Fin n := fun i => if i = a.2 then a.1 else b.1
    have hcinj : Set.InjOn c ({a.2, b.2} : Finset (Fin n)) := fun x hx y hy hxy => by
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      dsimp only [c] at hxy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [hr.symm]
    have himg : ({a.2, b.2} : Finset (Fin n)).image c = {a.1, b.1} := by
      simp only [Finset.image_insert, Finset.image_singleton, c, ↓reduceIte, hc.symm]
    have h := Cslib.ForMathlib.Matrix.sum_perm_filter_prod_sdiff_eq_permOn
      (Matrix.transpose M) {a.2, b.2} c hcinj
    rw [himg, Cslib.ForMathlib.Matrix.permOn_transpose,
      ← show cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) {a.1, b.1} {a.2, b.2} =
        Cslib.ForMathlib.Matrix.permOn M (Finset.univ \ {a.1, b.1}) (Finset.univ \ {a.2, b.2}) from
          rfl] at h
    rw [← h]
    simp only [one_mul, ← Finset.sum_filter, Matrix.transpose_apply, M, Matrix.of_apply]
    have hset : (Finset.univ.erase b.2).erase a.2 = Finset.univ \ {a.2, b.2} := by
      ext i; simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, true_and, and_true, not_or, ne_eq]
    refine Finset.sum_congr ?_ fun _ _ => Finset.prod_congr hset fun _ _ => rfl
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc, ne_eq,
      not_false_eq_true, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      c, ↓reduceIte, hc.symm]

/-- The `(0, 0)` gradient entry of the generic permanent at `cclPSPoint K n` equals `cclD K n`. -/
theorem gradient_cclPSPoint_zero_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    gradient (cclPSPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (PowerSeries (RatFunc K))).permanent
      (cclZ0 hn, cclZ0 hn) = (cclD K n : PowerSeries (RatFunc K)) := by
  have h := cclGenMinor_mem_both hn Polynomial.coeToPowerSeries.ringHom (cclAPS K n)
    (R := {cclZ0 hn}) (C := {cclZ0 hn}) (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
  simp only [Finset.erase_singleton] at h
  rw [cclPSPoint, gradient_cclGenPoint_eq_minor, h]; rfl

/-- The `(0, 0)` gradient entry of the generic permanent at `cclPoint K n` is nonzero. -/
theorem gradient_cclPoint_zero_zero_ne_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    gradient (cclPoint K n)
      (Matrix.mvPolynomialX (Fin n) (Fin n) (RatFunc (RatFunc K))).permanent
      (cclZ0 hn, cclZ0 hn) ≠ 0 := by
  let φ : Polynomial (RatFunc K) →+* RatFunc (RatFunc K) := algebraMap _ _
  have h := cclGenMinor_mem_both hn φ (cclA K n)
    (R := {cclZ0 hn}) (C := {cclZ0 hn}) (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
  simp only [Finset.erase_singleton] at h
  rw [cclPoint, gradient_cclGenPoint_eq_minor, h]
  exact (map_ne_zero_iff φ (RatFunc.algebraMap_injective _)).2 (cclD_ne_zero hn)

/-- Transpose symmetry of `cclG K n d`. -/
theorem cclG_transpose {K : Type*} [Field K] {n d : ℕ} (a : Fin n × Fin n) :
    cclG K n d (a.2, a.1) = cclG K n d a := by
  rw [cclG_eq_minor, cclG_eq_minor, cclGenMinor_swap]

/-- Transpose symmetry of `cclH K n d`. -/
theorem cclH_transpose {K : Type*} [Field K] {n d : ℕ} (a b : Fin n × Fin n) :
    cclH K n d (a.2, a.1) (b.2, b.1) = cclH K n d a b := by
  rw [cclH_eq_minor, cclH_eq_minor]
  simp only [or_comm, cclGenMinor_swap]

/-- Matrix symmetry of `cclH K n d`. -/
theorem cclH_symm {K : Type*} [Field K] {n d : ℕ} (a b : Fin n × Fin n) :
    cclH K n d b a = cclH K n d a b := by
  simp only [cclH, Matrix.of_apply, hessian, pderiv_comm]

/-- `cclH K n d` is a symmetric matrix. -/
theorem cclH_isSymm {K : Type*} [Field K] {n d : ℕ} : (cclH K n d).IsSymm :=
  Matrix.ext fun a b => cclH_symm a b

/-- Swapping the two `0` coordinates between the arguments of `cclH` preserves the entry. -/
lemma cclH_both_swap_eq {K : Type*} [Field K] {n d : ℕ} (hn : 4 ≤ n)
    {x y : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    cclH K n d (cclZ0 hn, x) (y, cclZ0 hn) = cclH K n d (cclZ0 hn, cclZ0 hn) (y, x) := by
  have h1 : ¬(cclZ0 hn = y ∨ x = cclZ0 hn) :=
    not_or.2 ⟨fun e => hy (congrArg Fin.val e.symm), fun e => hx (congrArg Fin.val e)⟩
  have h2 : ¬(cclZ0 hn = y ∨ cclZ0 hn = x) :=
    not_or.2 ⟨fun e => hy (congrArg Fin.val e.symm), fun e => hx (congrArg Fin.val e.symm)⟩
  rw [cclH_eq_minor, cclH_eq_minor, ite_eq_right h1, ite_eq_right h2,
    Finset.pair_comm x (cclZ0 hn)]

/-! ### Exact low-order coefficient formulas for `cclG` and `cclH` -/

private lemma coeff_coe_sum {K α : Type*} [Field K] (s : Finset α)
    (f : α → Polynomial (RatFunc K)) (d : ℕ) :
    PowerSeries.coeff d (∑ x ∈ s, Polynomial.coeToPowerSeries.ringHom (f x)) =
      ∑ x ∈ s, (f x).coeff d := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun _ _ => Polynomial.coeff_coe _ _

/-- Coefficient `d` of `cclGenMinor` over `PowerSeries` when `cclZ0` is deleted from both sides. -/
private lemma cclPSMinor_coeff_mem_both {K : Type*} [Field K] {n d : ℕ} (hn : 4 ≤ n)
    {R C : Finset (Fin n)} (hR : cclZ0 hn ∈ R) (hC : cclZ0 hn ∈ C) :
    PowerSeries.coeff d
        (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) R C) =
      (cclBlock K (R.erase (cclZ0 hn)) (C.erase (cclZ0 hn))).coeff d := by
  rw [cclGenMinor_mem_both hn _ _ hR hC]; exact Polynomial.coeff_coe _ _

/-- Coefficient `d` of `cclGenMinor` over `PowerSeries` when `cclZ0` is deleted from rows only. -/
private lemma cclPSMinor_coeff_mem_left {K : Type*} [Field K] {n d : ℕ} (hn : 4 ≤ n)
    {R C : Finset (Fin n)} (hR : cclZ0 hn ∈ R) (hC : cclZ0 hn ∉ C) :
    PowerSeries.coeff d
        (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) R C) =
      ∑ r ∈ cclS n \ R.erase (cclZ0 hn),
        (cclBlock K (insert r (R.erase (cclZ0 hn))) C).coeff d := by
  rw [cclGenMinor_mem_left hn _ _ hR hC, coeff_coe_sum]

/-- Coefficient `d` of `cclGenMinor` over `PowerSeries` when `cclZ0` is absent from both sides. -/
private lemma cclPSMinor_coeff_none {K : Type*} [Field K] {n d : ℕ} (hn : 4 ≤ n)
    {R C : Finset (Fin n)} (hR : cclZ0 hn ∉ R) (hC : cclZ0 hn ∉ C) :
    PowerSeries.coeff d
        (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) R C) =
      PowerSeries.coeff d
          (cclAPS K n * Polynomial.coeToPowerSeries.ringHom (cclBlock K R C)) +
        ∑ r ∈ cclS n \ R, ∑ c ∈ cclS n \ C,
          (cclBlock K (insert r R) (insert c C)).coeff d := by
  rw [cclGenMinor_split_zero hn _ _ hR hC, map_add, map_sum]
  congr 1; exact Finset.sum_congr rfl fun _ _ => coeff_coe_sum _ _ _

/-- A pair `{a, b}` of nonzero indices lies in `cclS n`. -/
lemma cclPair_sub_S {n : ℕ} {a b : Fin n} (ha : a.val ≠ 0) (hb : b.val ≠ 0) :
    ({a, b} : Finset (Fin n)) ⊆ cclS n :=
  Finset.insert_subset (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)
    (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩))

private lemma cclSingleton_sub_S {n : ℕ} {x : Fin n} (hx : x.val ≠ 0) :
    ({x} : Finset (Fin n)) ⊆ cclS n :=
  Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)

private lemma cclZ0_notMem_singleton {n : ℕ} (hn : 4 ≤ n) {x : Fin n} (hx : x.val ≠ 0) :
    cclZ0 hn ∉ ({x} : Finset (Fin n)) := fun h =>
  hx (congrArg Fin.val (Finset.mem_singleton.1 h)).symm

private lemma cclZ0_notMem_pair {n : ℕ} (hn : 4 ≤ n) {x y : Fin n}
    (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    cclZ0 hn ∉ ({x, y} : Finset (Fin n)) := fun h =>
  (Finset.mem_insert.1 h).elim (fun e => hx (congrArg Fin.val e).symm)
    (fun e => hy (congrArg Fin.val (Finset.mem_singleton.1 e)).symm)

private lemma cclCard_sdiff_singleton_ne {n : ℕ} {r c : Fin n} (hrc : r ≠ c) :
    (({r} : Finset (Fin n)) \ {c}).card = 1 := by
  rw [Finset.sdiff_singleton_eq_erase,
    Finset.erase_eq_of_notMem (Finset.notMem_singleton.2 (Ne.symm hrc)), Finset.card_singleton]

/-- Membership of `cclZ1Idx hn` in a pair `{x, y}`. -/
lemma cclZ1Idx_mem_pair_iff {n : ℕ} (hn : 4 ≤ n) (x y : Fin n) :
    cclZ1Idx hn ∈ ({x, y} : Finset (Fin n)) ↔ x.val = 1 ∨ y.val = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, cclZ1Idx]
  exact or_congr eq_comm eq_comm

/-- Low-order coefficients of `cclH K n d` when `0` is deleted from both row and column pairs. -/
lemma cclH_mem_both_coeff {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x y : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
    let m : Fin n × Fin n → Fin n × Fin n → ℕ → RatFunc K := fun a b d =>
      PowerSeries.coeff d
        (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) {a.1, b.1} {a.2, b.2})
    let U : Finset (Fin n) := cclS n \ {x, y}
    m (cclZ0 hn, cclZ0 hn) (x, y) 0 = (if x = y then cclElem K 0 (cclS n \ {y}) else 0) ∧
    m (cclZ0 hn, cclZ0 hn) (x, y) 1 = (if x = y then 0 else cclElem K 0 U) ∧
    m (cclZ0 hn, cclZ0 hn) (x, y) 2 =
      (if x = y then cclElem K 2 (cclS n \ {y}) else cclElem K 1 U) := by
  have heq : ∀ d, PowerSeries.coeff d
      (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n)
        {cclZ0 hn, x} {cclZ0 hn, y}) = (cclBlock K {x} {y}).coeff d := fun d => by
    rw [cclPSMinor_coeff_mem_both hn (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _),
      Finset.erase_insert (cclZ0_notMem_singleton hn hx),
      Finset.erase_insert (cclZ0_notMem_singleton hn hy)]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [heq 0, cclBlock_coeff_zero (cclSingleton_sub_S hx) (cclSingleton_sub_S hy) (by simp)]
    by_cases hxy : x = y
    · subst hxy; simp only [Finset.sdiff_self, Finset.card_empty, ↓reduceIte, Finset.union_self]
    · rw [cclCard_sdiff_singleton_ne hxy, ite_eq_right (by omega), ite_eq_right hxy]
  · dsimp only
    rw [heq 1, cclBlock_coeff_one (cclSingleton_sub_S hx) (cclSingleton_sub_S hy) (by simp)]
    by_cases hxy : x = y
    · subst hxy; simp only [Finset.sdiff_self, Finset.card_empty, Nat.zero_ne_one, ↓reduceIte]
    · rw [cclCard_sdiff_singleton_ne hxy, ite_eq_left rfl, ite_eq_right hxy, Finset.singleton_union]
  · dsimp only
    rw [heq 2, cclBlock_coeff_two (cclSingleton_sub_S hx) (cclSingleton_sub_S hy) (by simp)]
    by_cases hxy : x = y
    · subst hxy; simp only [Finset.sdiff_self, Finset.card_empty, ↓reduceIte, Finset.union_self]
    · rw [cclCard_sdiff_singleton_ne hxy, ite_eq_right (by omega), ite_eq_left rfl,
        ite_eq_right hxy, Finset.singleton_union]

/-- Low-order coefficients of a minor when `cclZ0` is deleted from `{cclZ0, x}` only. -/
private lemma cclMinor_mem_left_coeff {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x y z : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) (hz : z.val ≠ 0) (hyz : y ≠ z) :
    let m := fun d => PowerSeries.coeff d
      (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) {cclZ0 hn, x} {y, z})
    let U := cclS n \ ({x} ∪ {y, z})
    m 0 = (if x = y ∨ x = z then cclElem K 0 (cclS n \ {y, z}) else 0) ∧
    m 1 = (if x = y ∨ x = z then cclElem K 1 (cclS n \ {y, z}) else 2 * cclElem K 0 U) ∧
    m 2 = (if x = y ∨ x = z then 3 * cclElem K 2 (cclS n \ {y, z}) else 4 * cclElem K 1 U) := by
  have hxS := cclSingleton_sub_S hx
  have hyzS := cclPair_sub_S hy hz
  have hcard : ({y, z} : Finset (Fin n)).card = ({x} : Finset (Fin n)).card + 1 := by
    rw [Finset.card_pair hyz, Finset.card_singleton]
  have heq : ∀ d, PowerSeries.coeff d
      (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) {cclZ0 hn, x} {y, z}) =
      ∑ r ∈ cclS n \ {x}, (cclBlock K (insert r {x}) {y, z}).coeff d := fun d => by
    rw [cclPSMinor_coeff_mem_left hn (Finset.mem_insert_self _ _) (cclZ0_notMem_pair hn hy hz),
      Finset.erase_insert (cclZ0_notMem_singleton hn hx)]
  by_cases hxy : x = y ∨ x = z
  · have hmem : x ∈ ({y, z} : Finset (Fin n)) :=
      Finset.mem_insert.2 (hxy.imp id Finset.mem_singleton.2)
    have hsd : (({x} : Finset (Fin n)) \ {y, z}).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]
      exact hmem
    have hun : ({x} : Finset (Fin n)) ∪ {y, z} = {y, z} :=
      Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hmem)
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [heq 0, sum_cclBlock_coeff_zero hxS hyzS hcard, hsd, hun, ite_eq_left rfl, ite_eq_left hxy]
    · dsimp only
      rw [heq 1, sum_cclBlock_coeff_one hxS hyzS hcard, hsd, hun, ite_eq_left rfl, ite_eq_left hxy]
    · dsimp only
      rw [heq 2, sum_cclBlock_coeff_two hxS hyzS hcard, hsd, hun, ite_eq_left rfl, ite_eq_left hxy]
  · push Not at hxy
    have hsd : (({x} : Finset (Fin n)) \ {y, z}).card = 1 := by
      rw [(Finset.disjoint_singleton_left.2 fun h =>
        (Finset.mem_insert.1 h).elim hxy.1
          (fun e => hxy.2 (Finset.mem_singleton.1 e))).sdiff_eq_left, Finset.card_singleton]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only; rw [heq 0, sum_cclBlock_coeff_zero hxS hyzS hcard, hsd,
        ite_eq_right (by omega), ite_eq_right (not_or.2 hxy)]
    · dsimp only; rw [heq 1, sum_cclBlock_coeff_one hxS hyzS hcard, hsd,
        ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (not_or.2 hxy)]
    · dsimp only; rw [heq 2, sum_cclBlock_coeff_two hxS hyzS hcard, hsd,
        ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (not_or.2 hxy)]

/-- Low-order coefficients of `cclH K n d (0, c) (r', c')` for nonzero `c, r', c'` with `c ≠ c'`.
-/
lemma cclH_mem_left_coeff {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {c r' c' : Fin n} (hc : c.val ≠ 0) (hr' : r'.val ≠ 0) (hc' : c'.val ≠ 0) (hcc : c ≠ c') :
    let U := cclS n \ ({r'} ∪ {c, c'})
    cclH K n 0 (cclZ0 hn, c) (r', c') =
      (if r' = c ∨ r' = c' then cclElem K 0 (cclS n \ {c, c'}) else 0) ∧
    cclH K n 1 (cclZ0 hn, c) (r', c') =
      (if r' = c ∨ r' = c' then cclElem K 1 (cclS n \ {c, c'}) else 2 * cclElem K 0 U) ∧
    cclH K n 2 (cclZ0 hn, c) (r', c') =
      (if r' = c ∨ r' = c' then 3 * cclElem K 2 (cclS n \ {c, c'}) else 4 * cclElem K 1 U) := by
  have hne : ¬(cclZ0 hn = r' ∨ c = c') :=
    not_or.2 ⟨fun e => hr' (congrArg Fin.val e.symm), hcc⟩
  simpa only [cclH_eq_minor, ite_eq_right hne] using
    cclMinor_mem_left_coeff (K := K) hn hr' hc hc' hcc

/-- Low-order coefficients of a minor when `cclZ0` is deleted from neither `{r, r'}` nor `{c, c'}`.
-/
lemma cclMinor_none_coeff {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {r r' c c' : Fin n} (hr : r.val ≠ 0) (hr' : r'.val ≠ 0) (hc : c.val ≠ 0) (hc' : c'.val ≠ 0)
    (hrr : r ≠ r') (hcc : c ≠ c') :
    let R : Finset (Fin n) := {r, r'}
    let C : Finset (Fin n) := {c, c'}
    let U : Finset (Fin n) := cclS n \ (R ∪ C)
    let k := (R \ C).card
    let a0 := PowerSeries.coeff 0 (cclAPS K n)
    let a1 := PowerSeries.coeff 1 (cclAPS K n)
    let a2 := PowerSeries.coeff 2 (cclAPS K n)
    let m := fun d => PowerSeries.coeff d
      (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) R C)
    m 0 = (if k = 0 then a0 * cclElem K 0 U + cclElem K 1 U
      else if k = 1 then cclElem K 0 U else 0) ∧
    m 1 = (if k = 0 then a1 * cclElem K 0 U + 2 * cclElem K 2 U
      else if k = 1 then a0 * cclElem K 0 U + 3 * cclElem K 1 U else 4 * cclElem K 0 U) ∧
    m 2 = (if k = 0 then a2 * cclElem K 0 U + a0 * cclElem K 2 U + 9 * cclElem K 3 U
      else if k = 1 then a1 * cclElem K 0 U + a0 * cclElem K 1 U + 11 * cclElem K 2 U
      else 2 * a0 * cclElem K 0 U + 14 * cclElem K 1 U) := by
  have hRS := cclPair_sub_S hr hr'
  have hCS := cclPair_sub_S hc hc'
  have hnotR := cclZ0_notMem_pair hn hr hr'
  have hnotC := cclZ0_notMem_pair hn hc hc'
  have hcard : ({r, r'} : Finset (Fin n)).card = ({c, c'} : Finset (Fin n)).card := by
    rw [Finset.card_pair hrr, Finset.card_pair hcc]
  have hkle : (({r, r'} : Finset (Fin n)) \ {c, c'}).card ≤ 2 :=
    (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_pair hrr)
  have h012 : (({r, r'} : Finset (Fin n)) \ {c, c'}).card = 0 ∨
      (({r, r'} : Finset (Fin n)) \ {c, c'}).card = 1 ∨
      (({r, r'} : Finset (Fin n)) \ {c, c'}).card = 2 := by omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [cclPSMinor_coeff_none hn hnotR hnotC, PowerSeries.coeff_zero_eq_constantCoeff,
      map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]
    change _ * PowerSeries.coeff 0 (cclBlock K {r, r'} {c, c'} : PowerSeries (RatFunc K)) + _ = _
    rw [Polynomial.coeff_coe, cclBlock_coeff_zero hRS hCS hcard,
      sum_sum_cclBlock_coeff_zero hRS hCS hcard]
    rcases h012 with hk | hk | hk <;> rw [hk] <;> simp
  · dsimp only; rw [cclPSMinor_coeff_none hn hnotR hnotC, PowerSeries.coeff_one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff]
    change _ * PowerSeries.coeff 0 (cclBlock K {r, r'} {c, c'} : PowerSeries (RatFunc K)) +
      PowerSeries.coeff 1 (cclBlock K {r, r'} {c, c'} : PowerSeries (RatFunc K)) * _ + _ = _
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, cclBlock_coeff_zero hRS hCS hcard,
      cclBlock_coeff_one hRS hCS hcard, sum_sum_cclBlock_coeff_one hRS hCS hcard]
    rcases h012 with hk | hk | hk <;> rw [hk] <;> simp [mul_comm]
  · dsimp only; rw [cclPSMinor_coeff_none hn hnotR hnotC, cclCoeff_mul_two]
    change _ * PowerSeries.coeff 2 (cclBlock K {r, r'} {c, c'} : PowerSeries (RatFunc K)) +
      _ * PowerSeries.coeff 1 (cclBlock K {r, r'} {c, c'} : PowerSeries (RatFunc K)) +
      _ * PowerSeries.coeff 0 (cclBlock K {r, r'} {c, c'} : PowerSeries (RatFunc K)) + _ = _
    rw [Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_coe,
      cclBlock_coeff_zero hRS hCS hcard, cclBlock_coeff_one hRS hCS hcard,
      cclBlock_coeff_two hRS hCS hcard, sum_sum_cclBlock_coeff_two hRS hCS hcard]
    rcases h012 with hk | hk | hk <;> rw [hk] <;> simp <;> ring

private lemma cclG_zero_row0 {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x : Fin n} (hx : x.val ≠ 0) :
    cclG K n 0 (cclZ0 hn, x) = RatFunc.X / cclDiagWeight K x := by
  have hxS := cclSingleton_sub_S hx
  rw [cclG_eq_minor, cclPSMinor_coeff_mem_left hn (Finset.mem_singleton_self _)
    (cclZ0_notMem_singleton hn hx)]
  simp only [Finset.erase_singleton]
  have h := sum_cclBlock_coeff_zero (K := K) (n := n) (R := ∅) (C := {x})
    (Finset.empty_subset _) hxS (by simp)
  simp only [Finset.sdiff_empty, Finset.empty_sdiff, Finset.empty_union, Finset.card_empty,
    ↓reduceIte] at h
  exact h.trans (by rw [cclElem_zero_eq_div hn {x}, Finset.prod_singleton])

/-- Exact formula for the order-0 gradient `cclG K n 0`. -/
theorem cclG_zero_apply {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (a : Fin n × Fin n) :
    let s : RatFunc K := RatFunc.X
    let D := cclDiagWeight K (n := n)
    cclG K n 0 a =
      if a.1.val = 0 ∧ a.2.val = 0 then s
      else if a.1.val = 0 then s / D a.2
      else if a.2.val = 0 then s / D a.1
      else if a.1 = a.2 then if a.1.val = 1 then -s⁻¹ else -s
      else s / (D a.1 * D a.2) := by
  intro s D
  obtain ⟨r, c⟩ := a
  by_cases hr : r.val = 0
  · have hrz : r = cclZ0 hn := Fin.ext hr; subst hrz
    by_cases hc : c.val = 0
    · have hcz : c = cclZ0 hn := Fin.ext hc; subst hcz
      rw [ite_eq_left ⟨rfl, rfl⟩, cclG_eq_minor,
        cclPSMinor_coeff_mem_both hn (Finset.mem_singleton_self _) (Finset.mem_singleton_self _),
        Finset.erase_singleton]
      exact cclD_coeff_zero hn
    · dsimp only
      rw [ite_eq_right (fun h => hc h.2), ite_eq_left hr]
      exact cclG_zero_row0 hn hc
  · by_cases hc : c.val = 0
    · have hcz : c = cclZ0 hn := Fin.ext hc; subst hcz
      dsimp only
      rw [ite_eq_right (fun h => hr h.1), ite_eq_right hr, ite_eq_left hc,
        cclG_transpose (a := (cclZ0 hn, r))]
      exact cclG_zero_row0 hn hr
    · have hrS := cclSingleton_sub_S hr; have hcS := cclSingleton_sub_S hc
      rw [ite_eq_right (fun h => hr h.1), ite_eq_right hr, ite_eq_right hc, cclG_eq_minor,
        cclPSMinor_coeff_none hn (cclZ0_notMem_singleton hn hr) (cclZ0_notMem_singleton hn hc),
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]
      change _ * PowerSeries.coeff 0 (cclBlock K {r} {c} : PowerSeries (RatFunc K)) + _ = _
      rw [Polynomial.coeff_coe, cclBlock_coeff_zero hrS hcS (by simp),
        sum_sum_cclBlock_coeff_zero hrS hcS (by simp), cclAPS_coeff_zero hn]
      by_cases hrc : r = c
      · subst hrc
        have hs0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
        have he1 := cclElem_succ_sdiff (K := K) hn 0 hrS
        rw [show (0 : ℕ) + 1 = 1 from rfl] at he1
        simp only [Finset.sdiff_self, Finset.card_empty, Finset.union_self, ↓reduceIte,
          cclElem_zero hn, he1, Finset.card_singleton, Nat.choose_one_right, Nat.choose_zero_right,
          Nat.cast_one]
        by_cases h1 : r.val = 1
        · have hre : r = cclZ1Idx hn := Fin.ext h1; subst hre
          simp only [Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false,
            ↓reduceIte, show n - 1 - 1 = n - 2 by omega, cclZ1Idx,
            Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
          ring
        · have hne : r ≠ cclZ1Idx hn := fun h => h1 (congrArg Fin.val h)
          have hmem : cclZ1Idx hn ∈ cclS n \ {r} := Finset.mem_sdiff.2
            ⟨cclZ1Idx_mem_cclS hn, Finset.notMem_singleton.2 hne.symm⟩
          simp only [hmem, Finset.mem_singleton, hne.symm, h1, ↓reduceIte,
            show n - 2 - 1 = n - 3 by omega, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]
          field_simp [hs0]; ring
      · rw [ite_eq_right hrc, cclCard_sdiff_singleton_ne hrc]
        simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, zero_add]
        rw [Finset.singleton_union, cclElem_zero_eq_div hn {r, c}, Finset.prod_pair hrc]

private lemma cclH_zero_pos {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {r c r' c' : Fin n} (hr0 : r.val ≠ 0) (hc0 : c.val ≠ 0) (hr'0 : r'.val ≠ 0) (hc'0 : c'.val ≠ 0)
    (hrr : r ≠ r') (hcc : c ≠ c') :
    let s : RatFunc K := RatFunc.X
    let D := cclDiagWeight K (n := n)
    PowerSeries.coeff 0
      (cclGenMinor Polynomial.coeToPowerSeries.ringHom (cclAPS K n) {r, r'} {c, c'}) =
      if (r = c ∧ r' = c') ∨ (r = c' ∧ r' = c) then
        if c.val = 1 ∨ c'.val = 1 then -(s + 1) / s else -2 * s
      else if r = c then s / (D c * D c' * D r')
      else if r' = c' then s / (D c' * D c * D r)
      else if r = c' then s / (D c * D r * D r')
      else if c = r' then s / (D c' * D c * D r)
      else 0 := by
  intro s D
  have hm := (cclMinor_none_coeff (K := K) hn hr0 hr'0 hc0 hc'0 hrr hcc).1
  dsimp only at hm
  rw [hm, cclAPS_coeff_zero hn]
  by_cases h0 : (r = c ∧ r' = c') ∨ (r = c' ∧ r' = c)
  · have hEq : ({r, r'} : Finset (Fin n)) = {c, c'} :=
      h0.elim (fun ⟨h1, h2⟩ => by rw [h1, h2]) (fun ⟨h1, h2⟩ => by rw [h1, h2, Finset.pair_comm])
    have hsd : (({r, r'} : Finset (Fin n)) \ {c, c'}).card = 0 := by
      rw [hEq, Finset.sdiff_self, Finset.card_empty]
    have he1 := cclElem_succ_sdiff (K := K) hn 0 (cclPair_sub_S hc0 hc'0)
    rw [show (0 : ℕ) + 1 = 1 from rfl] at he1
    rw [ite_eq_left h0, hsd, ite_eq_left rfl, hEq, Finset.union_self, cclElem_zero hn, he1,
      Finset.card_pair hcc, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one]
    have hs0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
    have h1_iff := cclZ1Idx_mem_pair_iff hn c c'
    by_cases h1 : c.val = 1 ∨ c'.val = 1
    · have hnm : cclZ1Idx hn ∉ cclS n \ {c, c'} := fun h => (Finset.mem_sdiff.1 h).2 (h1_iff.2 h1)
      simp only [h1, h1_iff.2 h1, hnm, ↓reduceIte, show n - 1 - 2 = n - 3 by omega,
        Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat, s]
      field_simp [hs0]; ring
    · have hm' := mt h1_iff.1 h1
      have hS : cclZ1Idx hn ∈ cclS n \ {c, c'} := Finset.mem_sdiff.2 ⟨cclZ1Idx_mem_cclS hn, hm'⟩
      simp only [h1, hm', hS, ↓reduceIte, Nat.choose_one_right, show n - 2 - 2 = n - 4 by omega,
        Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat, s]
      field_simp [hs0]; ring
  · rw [ite_eq_right h0]
    have h1_val (x y z : Fin n) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
        (if (({x, y} : Finset (Fin n)) \ {x, z}).card = 0 then
          (-((n : RatFunc K) - 2) - s⁻¹) * cclElem K 0 (cclS n \ ({x, y} ∪ {x, z})) +
            cclElem K 1 (cclS n \ ({x, y} ∪ {x, z}))
        else if (({x, y} : Finset (Fin n)) \ {x, z}).card = 1 then
          cclElem K 0 (cclS n \ ({x, y} ∪ {x, z}))
        else 0) = s / (D x * D y * D z) := by
      have hsd : ({x, y} : Finset (Fin n)) \ {x, z} = {y} := by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hw, hnw⟩ => hw.elim (fun e => (hnw (Or.inl e)).elim) id,
          fun e => ⟨Or.inr e, fun h => h.elim (fun h1 => hxy (h1.symm.trans e))
            (fun h2 => hyz (e.symm.trans h2))⟩⟩
      have hun : ({x, y} : Finset (Fin n)) ∪ {x, z} = {x, y, z} := by
        ext w
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun h1 => h1.elim Or.inl (Or.inr ∘ Or.inl))
            (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr)),
          fun h => h.elim (Or.inl ∘ Or.inl)
            (fun h1 => h1.elim (Or.inl ∘ Or.inr) (Or.inr ∘ Or.inr))⟩
      rw [hsd, Finset.card_singleton, ite_eq_right Nat.one_ne_zero, ite_eq_left rfl,
        cclElem_zero_eq_div hn, hun,
        Finset.prod_insert (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hxy, hxz⟩),
        Finset.prod_pair hyz, mul_assoc]
    by_cases hrc : r = c
    · subst hrc
      rw [ite_eq_left rfl, h1_val r r' c' hrr (fun h => h0 (Or.inl ⟨rfl, h⟩)) hcc]
      ring
    · by_cases hrc' : r' = c'
      · subst hrc'
        rw [ite_eq_right hrc, ite_eq_left rfl, Finset.pair_comm r r', Finset.pair_comm c r',
          h1_val r' r c hrr.symm hrc hcc.symm]
        ring
      · by_cases h1 : r = c'
        · subst h1
          rw [ite_eq_right hrc, ite_eq_right hrc', ite_eq_left rfl, Finset.pair_comm c r,
            h1_val r r' c hrr (fun h => h0 (Or.inr ⟨rfl, h⟩)) hcc.symm]
          ring
        · by_cases h2 : c = r'
          · subst h2
            rw [ite_eq_right hrc, ite_eq_right hrc', ite_eq_right h1, ite_eq_left rfl,
              Finset.pair_comm r c, h1_val c r c' hrr.symm h1 hcc]
            ring
          · rw [ite_eq_right hrc, ite_eq_right hrc', ite_eq_right h1, ite_eq_right h2]
            have hsd : (({r, r'} : Finset (Fin n)) \ {c, c'}).card = 2 := by
              rw [(Finset.disjoint_iff_ne.2 fun x hx y hy => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
                  first | exact hrc | exact h1 | exact Ne.symm h2 | exact hrc').sdiff_eq_left,
                Finset.card_pair hrr]
            rw [hsd]
            simp only [Nat.reduceEqDiff, ↓reduceIte]

/-- Exact formula for the order-0 Hessian `cclH K n 0`. -/
theorem cclH_zero_apply {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (a b : Fin n × Fin n) :
    let s : RatFunc K := RatFunc.X
    let D := cclDiagWeight K (n := n)
    cclH K n 0 a b =
      if a.1 = b.1 ∨ a.2 = b.2 then 0
      else if (a.1.val = 0 ∧ a.2.val = 0) then if b.1 = b.2 then s / D b.2 else 0
      else if (b.1.val = 0 ∧ b.2.val = 0) then if a.1 = a.2 then s / D a.2 else 0
      else if (a.1.val = 0 ∧ b.2.val = 0) then if b.1 = a.2 then s / D a.2 else 0
      else if (a.2.val = 0 ∧ b.1.val = 0) then if b.2 = a.1 then s / D a.1 else 0
      else if a.1.val = 0 then if b.1 = b.2 ∨ b.1 = a.2 then s / (D a.2 * D b.2) else 0
      else if b.1.val = 0 then if a.1 = a.2 ∨ a.1 = b.2 then s / (D b.2 * D a.2) else 0
      else if a.2.val = 0 then if b.1 = b.2 ∨ b.2 = a.1 then s / (D a.1 * D b.1) else 0
      else if b.2.val = 0 then if a.1 = a.2 ∨ a.2 = b.1 then s / (D b.1 * D a.1) else 0
      else if (a.1 = a.2 ∧ b.1 = b.2) ∨ (a.1 = b.2 ∧ b.1 = a.2) then
        if a.2.val = 1 ∨ b.2.val = 1 then -(s + 1) / s else -2 * s
      else if a.1 = a.2 then s / (D a.2 * D b.2 * D b.1)
      else if b.1 = b.2 then s / (D b.2 * D a.2 * D a.1)
      else if a.1 = b.2 then s / (D a.2 * D a.1 * D b.1)
      else if a.2 = b.1 then s / (D b.2 * D a.2 * D a.1)
      else 0 := by
  intro s D
  obtain ⟨r, c⟩ := a
  obtain ⟨r', c'⟩ := b
  by_cases h12 : r = r' ∨ c = c'
  · rw [cclH_eq_minor, ite_eq_left h12, ite_eq_left h12]
  · rw [ite_eq_right h12]
    push Not at h12
    obtain ⟨hrr, hcc⟩ := h12
    have h00 {x y : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
        cclH K n 0 (cclZ0 hn, cclZ0 hn) (x, y) = if x = y then s / D y else 0 := by
      rw [cclH_eq_minor, ite_eq_right (not_or.2 ⟨fun e => hx (congrArg Fin.val e.symm),
        fun e => hy (congrArg Fin.val e.symm)⟩)]
      have hm := (cclH_mem_both_coeff (K := K) hn hx hy).1
      dsimp only at hm
      rw [hm, cclElem_zero_eq_div hn {y}, Finset.prod_singleton]
    have h0_0 {x y : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) :
        cclH K n 0 (cclZ0 hn, x) (y, cclZ0 hn) = if y = x then s / D x else 0 := by
      rw [cclH_both_swap_eq hn hx hy, h00 hy hx]
    have h0_row {x y z : Fin n} (hx : x.val ≠ 0) (hy : y.val ≠ 0) (hz : z.val ≠ 0) (hxz : x ≠ z) :
        cclH K n 0 (cclZ0 hn, x) (y, z) = if y = z ∨ y = x then s / (D x * D z) else 0 := by
      rw [(cclH_mem_left_coeff (K := K) hn hx hy hz hxz).1, cclElem_zero_eq_div hn {x, z},
        Finset.prod_pair hxz]
      exact if_congr or_comm rfl rfl
    by_cases hr0 : r.val = 0
    · obtain rfl : r = cclZ0 hn := Fin.ext hr0
      have hr'0 : r'.val ≠ 0 := fun h => hrr (Fin.ext h.symm)
      by_cases hc0 : c.val = 0
      · obtain rfl : c = cclZ0 hn := Fin.ext hc0
        simpa only [cclZ0, and_self, ↓reduceIte] using h00 hr'0 (fun h => hcc (Fin.ext h.symm))
      · by_cases hc'0 : c'.val = 0
        · obtain rfl : c' = cclZ0 hn := Fin.ext hc'0
          simpa only [cclZ0, hc0, hr'0, and_self, and_false, false_and, ↓reduceIte] using
            h0_0 hc0 hr'0
        · simpa only [cclZ0, hc0, hr'0, hc'0, and_false, ↓reduceIte] using h0_row hc0 hr'0 hc'0 hcc
    · by_cases hr'0 : r'.val = 0
      · obtain rfl : r' = cclZ0 hn := Fin.ext hr'0
        by_cases hc'0 : c'.val = 0
        · obtain rfl : c' = cclZ0 hn := Fin.ext hc'0
          have hc0 : c.val ≠ 0 := fun h => hcc (Fin.ext h)
          rw [cclH_symm]
          simpa only [cclZ0, hr0, hc0, and_self, and_false, false_and, ↓reduceIte] using h00 hr0 hc0
        · by_cases hc0 : c.val = 0
          · obtain rfl : c = cclZ0 hn := Fin.ext hc0
            rw [← cclH_transpose]
            simpa only [cclZ0, hr0, hc'0, and_self, and_false, false_and, ↓reduceIte] using
              h0_0 hr0 hc'0
          · rw [cclH_symm]
            simpa only [cclZ0, hr0, hc0, hc'0, and_false, false_and, ↓reduceIte] using
              h0_row hc'0 hr0 hc0 hcc.symm
      · by_cases hc0 : c.val = 0
        · obtain rfl : c = cclZ0 hn := Fin.ext hc0
          have hc'0 : c'.val ≠ 0 := fun h => hcc (Fin.ext h.symm)
          rw [← cclH_transpose, h0_row hr0 hc'0 hr'0 hrr]
          simp only [cclZ0, hr0, hr'0, hc'0, and_false, false_and, ↓reduceIte, eq_comm (a := c')]
        · by_cases hc'0 : c'.val = 0
          · obtain rfl : c' = cclZ0 hn := Fin.ext hc'0
            rw [cclH_symm, ← cclH_transpose, h0_row hr'0 hc0 hr0 hrr.symm]
            simp only [cclZ0, hr0, hc0, hr'0, and_false, false_and, ↓reduceIte, eq_comm (a := c)]
          · rw [cclH_eq_minor, ite_eq_right (not_or.2 ⟨hrr, hcc⟩)]
            simp only [hr0, hr'0, hc0, hc'0, false_and, ↓reduceIte]
            exact cclH_zero_pos hn hr0 hc0 hr'0 hc'0 hrr hcc

private lemma cclG_one_row0 {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {x : Fin n} (hx : x.val ≠ 0) :
    cclG K n 1 (cclZ0 hn, x) =
      if x.val = 1 then (n : RatFunc K) - 2 else ((n : RatFunc K) - 3) * RatFunc.X + 1 := by
  have hxS := cclSingleton_sub_S hx
  rw [cclG_eq_minor, cclPSMinor_coeff_mem_left hn (Finset.mem_singleton_self _)
    (cclZ0_notMem_singleton hn hx)]
  simp only [Finset.erase_singleton]
  have h := sum_cclBlock_coeff_one (K := K) (n := n) (R := ∅) (C := {x})
    (Finset.empty_subset _) hxS (by simp)
  have he1 := cclElem_succ_sdiff (K := K) hn 0 hxS
  rw [show (0 : ℕ) + 1 = 1 from rfl] at he1
  simp only [Finset.sdiff_empty, Finset.empty_sdiff, Finset.empty_union, Finset.card_empty,
    ↓reduceIte, he1, Finset.card_singleton, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one] at h
  rw [Finset.sdiff_empty, h]
  by_cases h1 : x.val = 1
  · have hxe : x = cclZ1Idx hn := Fin.ext h1; subst hxe
    simp only [cclZ1Idx, Finset.mem_singleton, ↓reduceIte, show n - 1 - 1 = n - 2 by omega,
      Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  · have hne : cclZ1Idx hn ≠ x := fun e => h1 (congrArg Fin.val e.symm)
    simp only [h1, Finset.mem_singleton, hne, ↓reduceIte, show n - 2 - 1 = n - 3 by omega,
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]

/-- Exact formula for `cclG K n 1`. -/
theorem cclG_one_apply {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) (a : Fin n × Fin n) :
    let s : RatFunc K := RatFunc.X
    let m : RatFunc K := (n : RatFunc K) - 2
    cclG K n 1 a =
      if a.1.val = 0 ∧ a.2.val = 0 then 0
      else if a.1.val = 0 then if a.2.val = 1 then m else (m - 1) * s + 1
      else if a.2.val = 0 then if a.1.val = 1 then m else (m - 1) * s + 1
      else if a.1 = a.2 then if a.1.val = 1 then -2 * m * s⁻¹ else -2 * (m - 1) * s - 2
      else if a.1.val = 1 ∨ a.2.val = 1 then 2 * m - 3 - s⁻¹
      else 2 * (m - 3) * s + 2 := by
  intro s m
  obtain ⟨r, c⟩ := a
  have hs0 : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  by_cases hr : r.val = 0
  · have hrz : r = cclZ0 hn := Fin.ext hr
    subst hrz
    by_cases hc : c.val = 0
    · have hcz : c = cclZ0 hn := Fin.ext hc
      subst hcz
      rw [ite_eq_left ⟨rfl, rfl⟩, cclG_eq_minor,
        cclPSMinor_coeff_mem_both hn (Finset.mem_singleton_self _) (Finset.mem_singleton_self _),
        Finset.erase_singleton]
      exact cclD_coeff_one
    · dsimp only
      rw [ite_eq_right (fun h => hc h.2), ite_eq_left hr, cclG_one_row0 hn hc]
      dsimp only [m, s]
      split_ifs <;> ring
  · by_cases hc : c.val = 0
    · have hcz : c = cclZ0 hn := Fin.ext hc
      subst hcz
      dsimp only
      rw [ite_eq_right (fun h => hr h.1), ite_eq_right hr, ite_eq_left hc,
        cclG_transpose (a := (cclZ0 hn, r)), cclG_one_row0 hn hr]
      dsimp only [m, s]
      split_ifs <;> ring
    · have hrS := cclSingleton_sub_S hr
      have hcS := cclSingleton_sub_S hc
      rw [ite_eq_right (fun h => hr h.1), ite_eq_right hr, ite_eq_right hc, cclG_eq_minor,
        cclPSMinor_coeff_none hn (cclZ0_notMem_singleton hn hr) (cclZ0_notMem_singleton hn hc),
        PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff]
      change _ * PowerSeries.coeff 0 (cclBlock K {r} {c} : PowerSeries (RatFunc K)) +
        PowerSeries.coeff 1 (cclBlock K {r} {c} : PowerSeries (RatFunc K)) * _ + _ = _
      rw [Polynomial.coeff_coe, Polynomial.coeff_coe, cclBlock_coeff_zero hrS hcS (by simp),
        cclBlock_coeff_one hrS hcS (by simp), sum_sum_cclBlock_coeff_one hrS hcS (by simp),
        cclAPS_coeff_zero hn, cclAPS_coeff_one hn]
      by_cases hrc : r = c
      · subst hrc
        simp only [Finset.sdiff_self, Finset.card_empty, Nat.zero_ne_one, ↓reduceIte,
          Finset.union_self, cclElem_zero hn, show (2 : ℕ) = 1 + 1 from rfl,
          cclElem_succ_sdiff hn 1 hrS, Finset.card_singleton]
        by_cases h1 : r.val = 1
        · have hre : r = cclZ1Idx hn := Fin.ext h1
          subst hre
          have h2c := ccl_two_mul_choose_two (K := K) (n - 2)
          rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at h2c
          simp only [cclZ1Idx, Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false,
            ↓reduceIte, show n - 1 - 1 = n - 2 by omega, m, s]
          field_simp [hs0] at h2c ⊢
          linear_combination s * h2c
        · have hne : cclZ1Idx hn ≠ r := fun e => h1 (congrArg Fin.val e.symm)
          have hmem : cclZ1Idx hn ∈ cclS n \ {r} :=
            Finset.mem_sdiff.2 ⟨cclZ1Idx_mem_cclS hn, Finset.notMem_singleton.2 hne⟩
          have h2c := ccl_two_mul_choose_two (K := K) (n - 3)
          rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat] at h2c
          simp only [h1, hmem, Finset.mem_singleton, hne, ↓reduceIte,
            show n - 2 - 1 = n - 3 by omega, Nat.choose_one_right,
            Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat, m, s]
          field_simp [hs0] at h2c ⊢
          linear_combination RatFunc.X ^ 2 * h2c
      · have he1 := cclElem_succ_sdiff (K := K) hn 0 (cclPair_sub_S hr hc)
        rw [show (0 : ℕ) + 1 = 1 from rfl] at he1
        rw [ite_eq_right hrc, cclCard_sdiff_singleton_ne hrc, Finset.singleton_union,
          cclElem_zero hn, he1, Finset.card_pair hrc]
        simp only [Nat.choose_one_right, Nat.choose_zero_right, Nat.one_ne_zero, ↓reduceIte,
          mul_zero]
        have h1_iff := cclZ1Idx_mem_pair_iff hn r c
        by_cases h1 : r.val = 1 ∨ c.val = 1
        · simp only [h1, h1_iff.2 h1, Finset.mem_sdiff, not_true_eq_false, and_false, ↓reduceIte,
            show n - 1 - 2 = n - 3 by omega, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat, m, s]
          ring
        · have hm := mt h1_iff.1 h1
          have hmem : cclZ1Idx hn ∈ cclS n \ {r, c} :=
            Finset.mem_sdiff.2 ⟨cclZ1Idx_mem_cclS hn, hm⟩
          rw [ite_eq_right h1, ite_eq_left hmem, ite_eq_right hm,
            show n - 2 - 2 = n - 4 by omega, Nat.cast_sub (by omega : 4 ≤ n), Nat.cast_ofNat]
          dsimp only [m, s]
          field_simp [hs0]
          ring

private lemma ccl_singleton_props_ge2 {n : ℕ} (hn : 4 ≤ n) {k : Fin n} (hk : 2 ≤ k.val) :
    ({k} : Finset (Fin n)) ⊆ cclS n ∧
      cclZ0 hn ∉ ({k} : Finset (Fin n)) ∧
      cclZ1Idx hn ∉ ({k} : Finset (Fin n)) :=
  ⟨Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩),
    fun h => by
      have := congrArg Fin.val (Finset.mem_singleton.1 h).symm
      simp only [cclZ0] at this
      omega,
    fun h => by
      have := congrArg Fin.val (Finset.mem_singleton.1 h).symm
      simp only [cclZ1Idx] at this
      omega⟩

/-- Exact value of `cclG K n 2 (0, 0)`. -/
theorem cclG_two_zero_zero {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    cclG K n 2 (cclZ0 hn, cclZ0 hn) =
      ((n : RatFunc K) - 2) + ((n - 2).choose 2 : RatFunc K) * RatFunc.X := by
  rw [cclG_eq_minor,
    cclPSMinor_coeff_mem_both hn (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)]
  simp only [Finset.erase_singleton]; exact cclD_coeff_two hn

/-- Exact value of `cclG K n 2 (0, 1)`. -/
theorem cclG_two_zero_one {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    cclG K n 2 (cclZ0 hn, cclZ1Idx hn) = 3 * ((n - 2).choose 2 : RatFunc K) := by
  have h1S : ({cclZ1Idx hn} : Finset (Fin n)) ⊆ cclS n :=
    Finset.singleton_subset_iff.2 (cclZ1Idx_mem_cclS hn)
  have hnot : cclZ0 hn ∉ ({cclZ1Idx hn} : Finset (Fin n)) := fun h =>
    one_ne_zero (congrArg Fin.val (Finset.mem_singleton.1 h).symm)
  rw [cclG_eq_minor, cclPSMinor_coeff_mem_left hn (Finset.mem_singleton_self _) hnot]
  simp only [Finset.erase_singleton]
  have h := sum_cclBlock_coeff_two (K := K) (n := n) (R := ∅) (C := {cclZ1Idx hn})
    (Finset.empty_subset _) h1S (by simp)
  have he2 := cclElem_succ_sdiff (K := K) hn 1 h1S
  rw [show (1 : ℕ) + 1 = 2 from rfl] at he2
  simp only [Finset.sdiff_empty, Finset.empty_sdiff, Finset.empty_union, Finset.card_empty,
    ↓reduceIte, he2, Finset.mem_singleton, Finset.card_singleton,
    show n - 1 - 1 = n - 2 by omega] at h
  rw [Finset.sdiff_empty]; exact h

/-- Exact value of `cclG K n 2 (0, k)` for `2 ≤ k.val`. -/
theorem cclG_two_zero_ge2 {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) :
    cclG K n 2 (cclZ0 hn, k) =
      3 * (((n - 3).choose 2 : RatFunc K) * RatFunc.X + ((n : RatFunc K) - 3)) := by
  obtain ⟨hkS, hnot, hne⟩ := ccl_singleton_props_ge2 hn hk
  rw [cclG_eq_minor, cclPSMinor_coeff_mem_left hn (Finset.mem_singleton_self _) hnot]
  simp only [Finset.erase_singleton]
  have h := sum_cclBlock_coeff_two (K := K) (n := n) (R := ∅) (C := {k})
    (Finset.empty_subset _) hkS (by simp)
  have he2 := cclElem_succ_sdiff (K := K) hn 1 hkS
  rw [show (1 : ℕ) + 1 = 2 from rfl] at he2
  simp only [Finset.sdiff_empty, Finset.empty_sdiff, Finset.empty_union, Finset.card_empty,
    ↓reduceIte, he2, hne, Finset.card_singleton, show n - 2 - 1 = n - 3 by omega,
    Nat.choose_one_right, Nat.cast_sub (by omega : 3 ≤ n)] at h
  rw [Finset.sdiff_empty]; exact h

/-- Exact value of `cclG K n 2 (1, 1)`. -/
theorem cclG_two_one_one {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) :
    cclG K n 2 (cclZ1Idx hn, cclZ1Idx hn) =
      PowerSeries.coeff 2 (cclAPS K n) +
        PowerSeries.coeff 0 (cclAPS K n) * ((n - 2).choose 2 : RatFunc K) +
        9 * ((n - 2).choose 3 : RatFunc K) := by
  have h1S : ({cclZ1Idx hn} : Finset (Fin n)) ⊆ cclS n :=
    Finset.singleton_subset_iff.2 (cclZ1Idx_mem_cclS hn)
  have hnot : cclZ0 hn ∉ ({cclZ1Idx hn} : Finset (Fin n)) := fun h =>
    one_ne_zero (congrArg Fin.val (Finset.mem_singleton.1 h).symm)
  rw [cclG_eq_minor, cclPSMinor_coeff_none hn hnot hnot, cclCoeff_mul_two]
  change _ * PowerSeries.coeff 2
      (cclBlock K {cclZ1Idx hn} {cclZ1Idx hn} : PowerSeries (RatFunc K)) +
    _ * PowerSeries.coeff 1
      (cclBlock K {cclZ1Idx hn} {cclZ1Idx hn} : PowerSeries (RatFunc K)) +
    _ * PowerSeries.coeff 0
      (cclBlock K {cclZ1Idx hn} {cclZ1Idx hn} : PowerSeries (RatFunc K)) + _ = _
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_coe,
    cclBlock_coeff_zero h1S h1S rfl, cclBlock_coeff_one h1S h1S rfl,
    cclBlock_coeff_two h1S h1S rfl, sum_sum_cclBlock_coeff_two h1S h1S rfl]
  simp only [Finset.sdiff_self, Finset.card_empty, ↓reduceIte,
    Nat.reduceEqDiff, Finset.union_self, cclElem_zero hn,
    Finset.mem_sdiff, Finset.mem_singleton, not_true_eq_false, and_false,
    show (2 : ℕ) = 1 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    cclElem_succ_sdiff hn 1 h1S, cclElem_succ_sdiff hn 2 h1S,
    Finset.card_singleton, show n - 1 - 1 = n - 2 by omega]
  ring

/-- Exact value of `cclG K n 2 (k, k)` for `2 ≤ k.val`. -/
theorem cclG_two_diag_ge2 {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n)
    {k : Fin n} (hk : 2 ≤ k.val) :
    cclG K n 2 (k, k) =
      PowerSeries.coeff 2 (cclAPS K n) * RatFunc.X +
        PowerSeries.coeff 0 (cclAPS K n) *
          (((n - 3).choose 2 : RatFunc K) * RatFunc.X + ((n : RatFunc K) - 3)) +
        9 * (((n - 3).choose 3 : RatFunc K) * RatFunc.X + ((n - 3).choose 2 : RatFunc K)) := by
  obtain ⟨hkS, hnot, hne⟩ := ccl_singleton_props_ge2 hn hk
  have hmem : cclZ1Idx hn ∈ cclS n \ {k} := Finset.mem_sdiff.2 ⟨cclZ1Idx_mem_cclS hn, hne⟩
  rw [cclG_eq_minor, cclPSMinor_coeff_none hn hnot hnot, cclCoeff_mul_two]
  change _ * PowerSeries.coeff 2 (cclBlock K {k} {k} : PowerSeries (RatFunc K)) +
    _ * PowerSeries.coeff 1 (cclBlock K {k} {k} : PowerSeries (RatFunc K)) +
    _ * PowerSeries.coeff 0 (cclBlock K {k} {k} : PowerSeries (RatFunc K)) + _ = _
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_coe,
    cclBlock_coeff_zero hkS hkS rfl, cclBlock_coeff_one hkS hkS rfl,
    cclBlock_coeff_two hkS hkS rfl, sum_sum_cclBlock_coeff_two hkS hkS rfl]
  simp only [Finset.sdiff_self, Finset.card_empty, ↓reduceIte,
    Nat.reduceEqDiff, Finset.union_self, cclElem_zero hn, hmem, hne,
    show (2 : ℕ) = 1 + 1 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    cclElem_succ_sdiff hn 1 hkS, cclElem_succ_sdiff hn 2 hkS,
    Finset.card_singleton, show n - 2 - 1 = n - 3 by omega, Nat.choose_one_right,
    Nat.cast_sub (by omega : 3 ≤ n)]
  ring

end Cslib.Circuits.Arithmetic.CaiChenLi.Internal
