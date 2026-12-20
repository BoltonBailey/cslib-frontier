/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Foundations.Algebra.LargeChar
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ParameterizedRootPoly
import CslibFrontier.Computability.Circuit.Arithmetic.FormulaInterpolation
import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuitOps
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Rat.Init -- shake: keep
import Mathlib.FieldTheory.Finite.Basic -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime -- shake: keep
import Mathlib.Tactic.Ring

/-!
# Constant-Depth and Formula Closure Under Polynomial Factorization

This module provides an original self-contained formalization of constant-depth and formula closure
under multivariate polynomial factorization in zero or large characteristic
(`CharZeroOrGt F ((d + 2) ^ 5)`) inside `namespace Cslib.Circuits.Arithmetic`, tracking `#14351`
and inspired by [AndrewsWigderson2024], [ChouKumarSolomon2019], and [Furstenberg1967]. Internal
theorem and page locators were not verified against the primary texts, the explicit polynomial
size-blowup bounds (`factorClosureFormulaCost`, `factorClosureCircuitCost`) and characteristic
threshold `(d + 2) ^ 5` are unoptimized original bounds, and positive-characteristic constant-depth
factorization closure remains open on `#14351`.

Combining valid affine preprocessing, Hasse multiplicity reduction, parameterized implicit
power-series root truncation (`paramRootPoly`), and the Andrews--Wigderson rational symmetric
gadget shows that unbounded-fan-in formulas (`SPFormula`), unbounded-fan-in circuits (`SPCircuit`),
and binary-gate arithmetic formulas (`Formula (arithSignature F)`) are closed under arbitrary
multivariate factors over the base field `F` itself with constant additive depth overhead and
polynomial size blowup.

## Main definitions

* `Cslib.Circuits.Arithmetic.factorClosureFormulaCost`: polynomial size factor for formula
  closure under factorization.
* `Cslib.Circuits.Arithmetic.factorClosureCircuitCost`: polynomial wire-size factor for
  constant-depth circuit closure under factorization.

## Main results

* `Cslib.Circuits.Arithmetic.exists_spFormula_of_dvd`,
  `Cslib.Circuits.Arithmetic.exists_spCircuit_of_dvd`,
  `Cslib.Circuits.Arithmetic.exists_arithFormula_of_dvd`: exact closure of `SPFormula`,
  `SPCircuit`, and binary `Formula` under multivariate factorization in zero or large
  characteristic.

## References

* [R. Andrews and A. Wigderson, *Constant-depth arithmetic circuits for linear algebra
  problems*][AndrewsWigderson2024].
* [C.-N. Chou, M. Kumar, and N. Solomon, *Closure results for polynomial
  factorization*][ChouKumarSolomon2019].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits

/-! ### Exact constant-depth and formula closure in zero or large characteristic -/

section LargeCharClosure

/-- Polynomial node-count factor for constant-depth formula closure under factorization. -/
@[expose] def factorClosureFormulaCost (d : ℕ) : ℕ :=
  (d + 4) ^ 94

/-- Polynomial wire-size factor for constant-depth circuit closure under factorization. -/
@[expose] def factorClosureCircuitCost (d n : ℕ) : ℕ :=
  (d + n + 5) ^ 94

/-! #### Characteristic and power-monotone helpers -/

private structure Pow5Bounds (d : ℕ) : Prop where
  le_d : d ≤ (d + 2) ^ 5
  le_preproc : 4 * d ^ 2 + 2 * d ≤ (d + 2) ^ 5
  le_Rw : 2 * d ^ 2 + 3 * d ≤ (d + 2) ^ 5
  le_Dz : (2 * d + 1) * d + 1 ≤ (d + 2) ^ 5
  le_d2 : d ^ 2 ≤ (d + 2) ^ 5
  le_aw : ∀ m ≤ d, max (m ^ 2) (m ^ 2 * ((2 * d + 1) * d + 1) + m) ≤ (d + 2) ^ 5

private theorem pow5Bounds (d : ℕ) : Pow5Bounds d := by
  have hexp : (d + 2) ^ 5 =
      d ^ 5 + 10 * d ^ 4 + 40 * d ^ 3 + 80 * d ^ 2 + 80 * d + 32 := by ring
  have h2d : (2 * d + 1) * d + 1 = 2 * d ^ 2 + d + 1 := by ring
  refine ⟨by omega, by omega, by omega, by omega, by omega, fun m hm => ?_⟩
  have hm2 : m ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hm 2
  have h1 := Nat.mul_le_mul_right ((2 * d + 1) * d + 1) hm2
  have hrhs : d ^ 2 * ((2 * d + 1) * d + 1) + d = 2 * d ^ 4 + d ^ 3 + d ^ 2 + d := by ring
  exact max_le (by omega) (by omega)

private theorem pow_le_pow_mul {R S a b : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S) (hab : a ≤ b) :
    R ^ a ≤ R ^ b * S :=
  (Nat.pow_le_pow_right hR hab).trans (Nat.le_mul_of_pos_right _ hS)

private theorem base_le_pow_mul {R S b : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S) (hb : 1 ≤ b) :
    R ≤ R ^ b * S := by
  simpa only [pow_one] using pow_le_pow_mul hR hS hb

private theorem mul_pow_mul_le {R S a b x : ℕ} (hx : x ≤ R ^ a * (R ^ b * S)) :
    x ≤ R ^ (a + b) * S :=
  hx.trans_eq (by rw [← mul_assoc, ← pow_add])

private theorem awUniversalCost_le_pow {d m R : ℕ} (hmd : m ≤ d) (hdR : d + 4 ≤ R) :
    awUniversalCost m ((2 * d + 1) * d + 1) ≤ R ^ 55 := by
  have hbase : m + ((2 * d + 1) * d + 1) + 3 ≤ R ^ 3 := by
    have h1 : (d + 4) ^ 3 ≤ R ^ 3 := Nat.pow_le_pow_left hdR 3
    have h2 : (d + 4) ^ 3 = d ^ 3 + 12 * d ^ 2 + 48 * d + 64 := by ring
    have h3 : (2 * d + 1) * d + 1 = 2 * d ^ 2 + d + 1 := by ring
    omega
  exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbase 18)).trans <|
    (Nat.mul_le_mul_right _ (by omega : 4 ≤ R)).trans_eq (by rw [← pow_mul, ← pow_succ'])

/-! #### Shared `SPFormula`/`SPCircuit` factorization pipeline -/

private structure FactorOps.{u, v} (F : Type u) [Field F] (Repr : ℕ → Type v) where
  poly : ∀ {n}, Repr n → MvPolynomial (Fin n) F
  pDepth : ∀ {n}, Repr n → ℕ
  const : ∀ {n}, F → Repr n
  input : ∀ {n}, Fin n → Repr n
  add : ∀ {n k}, (Fin k → F) → (Fin k → Repr n) → Repr n
  mul : ∀ {n k}, (Fin k → Repr n) → Repr n
  sumOn : ∀ {n} {ι : Type}, Finset ι → (ι → F) → (ι → Repr n) → Repr n
  prodOn : ∀ {n} {ι : Type}, Finset ι → (ι → Repr n) → Repr n
  subst : ∀ {m n}, (Fin m → Repr n) → Repr m → Repr n
  preprocIn : ∀ {n}, (Fin n → F) → (Fin n → F) → Fin n → Repr (n + 1)
  shiftIn : ∀ {n}, (Fin n → F) → Fin n → Repr n
  hasseDerivLast : ∀ {n d}, (Fin (d + 1) ↪ F) → ℕ → Repr (n + 1) → Repr (n + 1)
  coeffLast : ∀ {n D}, (Fin (D + 1) ↪ F) → ℕ → Repr (n + 1) → Repr n
  subsetLowPartNodes : ∀ {n D}, (Fin (D + 1) ↪ F) → Finset (Fin n) → ℕ → Repr n → Repr n
  interpScalar : ∀ {n D}, (Fin (D + 1) ↪ F) → ℕ → (Fin (D + 1) → Repr n) → Repr n
  awGeneral : ∀ {n} (m D : ℕ), CharZeroOrGt F (max (m ^ 2) (m ^ 2 * D + m)) →
    (Fin (m + 1) → Repr n) → (Fin (D + 1) → Repr n) → (Fin (D + 1) → Repr n) → ℕ → Repr n
  poly_const : ∀ {n} (c : F), poly (const (n := n) c) = MvPolynomial.C c
  pDepth_const : ∀ {n} (c : F), pDepth (const (n := n) c) = 0
  poly_input : ∀ {n} (i : Fin n), poly (input i) = MvPolynomial.X i
  pDepth_input : ∀ {n} (i : Fin n), pDepth (input i) = 0
  poly_add : ∀ {n k} (c : Fin k → F) (xs : Fin k → Repr n),
    poly (add c xs) = ∑ i, MvPolynomial.C (c i) * poly (xs i)
  pDepth_add_le : ∀ {n k Δ} (c : Fin k → F) (xs : Fin k → Repr n),
    (∀ i, pDepth (xs i) ≤ Δ) → pDepth (add c xs) ≤ Δ
  poly_mul : ∀ {n k} (xs : Fin k → Repr n), poly (mul xs) = ∏ i, poly (xs i)
  pDepth_mul_le : ∀ {n k Δ} (xs : Fin k → Repr n),
    (∀ i, pDepth (xs i) ≤ Δ) → pDepth (mul xs) ≤ Δ + 1
  poly_sumOn : ∀ {n} {ι : Type} (s : Finset ι) (c : ι → F) (xs : ι → Repr n),
    poly (sumOn s c xs) = ∑ i ∈ s, MvPolynomial.C (c i) * poly (xs i)
  pDepth_sumOn_le : ∀ {n} {ι : Type} {Δ} (s : Finset ι) (c : ι → F) (xs : ι → Repr n),
    (∀ i ∈ s, pDepth (xs i) ≤ Δ) → pDepth (sumOn s c xs) ≤ Δ
  poly_prodOn : ∀ {n} {ι : Type} (s : Finset ι) (xs : ι → Repr n),
    poly (prodOn s xs) = ∏ i ∈ s, poly (xs i)
  pDepth_prodOn_le : ∀ {n} {ι : Type} {Δ} (s : Finset ι) (xs : ι → Repr n),
    (∀ i ∈ s, pDepth (xs i) ≤ Δ) → pDepth (prodOn s xs) ≤ Δ + 1
  poly_subst : ∀ {m n} (gs : Fin m → Repr n) (f : Repr m),
    poly (subst gs f) = aeval (fun i => poly (gs i)) (poly f)
  pDepth_subst_le : ∀ {m n B} (gs : Fin m → Repr n) (f : Repr m),
    (∀ i, pDepth (gs i) ≤ B) → pDepth (subst gs f) ≤ pDepth f + B
  poly_preprocIn : ∀ {n} (a b : Fin n → F) (i : Fin n),
    poly (preprocIn a b i) = X i.castSucc + C (a i) * X (Fin.last n) + C (b i)
  pDepth_preprocIn : ∀ {n} (a b : Fin n → F) (i : Fin n), pDepth (preprocIn a b i) = 0
  poly_shiftIn : ∀ {n} (v : Fin n → F) (i : Fin n), poly (shiftIn v i) = X i + C (v i)
  pDepth_shiftIn : ∀ {n} (v : Fin n → F) (i : Fin n), pDepth (shiftIn v i) = 0
  lastVariableEquiv_hasseDerivLast : ∀ {n d} (nodes : Fin (d + 1) ↪ F) (k : ℕ) {f : Repr (n + 1)},
    (poly f).degreeOf (Fin.last n) ≤ d →
    lastVariableEquiv F n (poly (hasseDerivLast nodes k f)) =
      Polynomial.hasseDeriv k (lastVariableEquiv F n (poly f))
  pDepth_hasseDerivLast_le : ∀ {n d} (nodes : Fin (d + 1) ↪ F) (k : ℕ) (f : Repr (n + 1)),
    pDepth (hasseDerivLast nodes k f) ≤ pDepth f
  poly_coeffLast : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (k : ℕ) {f : Repr (n + 1)},
    (poly f).degreeOf (Fin.last n) ≤ D →
    poly (coeffLast nodes k f) = (lastVariableEquiv F n (poly f)).coeff k
  pDepth_coeffLast_le : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (k : ℕ) (f : Repr (n + 1)),
    pDepth (coeffLast nodes k f) ≤ pDepth f
  poly_subsetLowPartNodes : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (S : Finset (Fin n)) {f : Repr n},
    (∀ s ∈ (poly f).support, subsetDegree S s ≤ D) → ∀ r,
    poly (subsetLowPartNodes nodes S r f) = subsetLowPart S r (poly f)
  pDepth_subsetLowPartNodes_le : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (S : Finset (Fin n)) (r : ℕ)
    (f : Repr n), pDepth (subsetLowPartNodes nodes S r f) ≤ pDepth f
  poly_interpScalar : ∀ {n D} (nodes : Fin (D + 1) ↪ F) (s : ℕ) {fs : Fin (D + 1) → Repr n}
    {P : Polynomial (MvPolynomial (Fin n) F)}, P.natDegree ≤ D →
    (∀ j, poly (fs j) = P.eval (MvPolynomial.C (nodes j))) →
    poly (interpScalar nodes s fs) = P.coeff s
  pDepth_interpScalar_le : ∀ {n D Δ} (nodes : Fin (D + 1) ↪ F) (s : ℕ) {fs : Fin (D + 1) → Repr n},
    (∀ j, pDepth (fs j) ≤ Δ) → pDepth (interpScalar nodes s fs) ≤ Δ
  poly_awGeneral : ∀ {n} (m D : ℕ) (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * D + m)))
    (a : Fin (m + 1) → Repr n) (g h : Fin (D + 1) → Repr n) (r : ℕ),
    poly (awGeneral m D hchar a g h r) = (awPhiPoly F m D
      (fun j => if hj : j < m + 1 then poly (a ⟨j, hj⟩) else 0)
      (fun s => if hs : s < D + 1 then poly (g ⟨s, hs⟩) else 0)
      (fun s => if hs : s < D + 1 then poly (h ⟨s, hs⟩) else 0)).coeff r
  pDepth_awGeneral_le : ∀ {n} (m D : ℕ) (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * D + m)))
    {Δ : ℕ} {a : Fin (m + 1) → Repr n} {g h : Fin (D + 1) → Repr n},
    (∀ j, pDepth (a j) ≤ Δ) → (∀ s, pDepth (g s) ≤ Δ) → (∀ s, pDepth (h s) ≤ Δ) →
    ∀ r, pDepth (awGeneral m D hchar a g h r) ≤ Δ + 5

private structure FactorSizeSpec.{u, v} {F : Type u} [Field F] {Repr : ℕ → Type v}
    (ops : FactorOps F Repr) (size : ∀ {m}, Repr m → ℕ) (n d R : ℕ) : Prop where
  hdR : d + 4 ≤ R
  size_pos : ∀ {m} (x : Repr m), 1 ≤ size x
  size_const_le : ∀ (c : F), size (ops.const (n := n) c) ≤ R
  size_input_le : ∀ (i : Fin (n + 1)), size (ops.input i) ≤ R
  size_add_le : ∀ {m k B}, m ≤ n + 1 → k ≤ 2 → R ≤ B →
    ∀ (c : Fin k → F) (xs : Fin k → Repr m),
    (∀ i, size (xs i) ≤ B) → size (ops.add c xs) ≤ R * B
  size_mul_le : ∀ {B}, R ≤ B → ∀ (xs : Fin 2 → Repr (n + 1)),
    (∀ i, size (xs i) ≤ B) → size (ops.mul xs) ≤ R * B
  size_sumOn_le : ∀ {m B} {ι : Type}, m ≤ n + 1 → ∀ (s : Finset ι), #s ≤ 2 * R →
    R ≤ B → ∀ (c : ι → F) (xs : ι → Repr m),
    (∀ i ∈ s, size (xs i) ≤ B) → size (ops.sumOn s c xs) ≤ R ^ 2 * B
  size_prodOn_le : ∀ {m B} {ι : Type}, m ≤ n + 1 → ∀ (s : Finset ι), #s ≤ 2 * R →
    R ≤ B → ∀ (xs : ι → Repr m),
    (∀ i ∈ s, size (xs i) ≤ B) → size (ops.prodOn s xs) ≤ R ^ 2 * B
  size_substPreproc_le : ∀ (a b : Fin n → F) (x : Repr n),
    size (ops.subst (ops.preprocIn a b) x) ≤ R ^ 3 * size x
  size_substShift_le : ∀ {m}, m ≤ n + 1 → ∀ (v : Fin m → F) (x : Repr m),
    size (ops.subst (ops.shiftIn v) x) ≤ R ^ 3 * size x
  size_hasseDerivLast_le : ∀ {D B}, D ≤ d → R ^ 2 ≤ B →
    ∀ (nodes : Fin (D + 1) ↪ F) (k : ℕ) (x : Repr (n + 1)),
    size x ≤ B → size (ops.hasseDerivLast nodes k x) ≤ R ^ 3 * B
  size_coeffLast_le : ∀ {D B}, D + 1 ≤ 2 * R ^ 2 → R ^ 2 ≤ B →
    ∀ (nodes : Fin (D + 1) ↪ F) (k : ℕ) (x : Repr (n + 1)),
    size x ≤ B → size (ops.coeffLast nodes k x) ≤ R ^ 4 * B
  size_subsetLowPartNodes_le : ∀ {D B}, D + 1 ≤ 2 * R ^ 2 → R ^ 2 ≤ B →
    ∀ (nodes : Fin (D + 1) ↪ F) (r : ℕ) (x : Repr n),
    size x ≤ B → size (ops.subsetLowPartNodes nodes univ r x) ≤ R ^ 4 * B
  size_interpScalar_le : ∀ {D B}, D + 1 ≤ 2 * R ^ 2 → R ^ 2 ≤ B →
    ∀ (nodes : Fin (D + 1) ↪ F) (s : ℕ) (fs : Fin (D + 1) → Repr n),
    (∀ j, size (fs j) ≤ B) → size (ops.interpScalar nodes s fs) ≤ R ^ 3 * B
  size_awGeneral_le : ∀ {m B}, m ≤ d → R ^ 2 ≤ B →
    ∀ (hchar : CharZeroOrGt F (max (m ^ 2) (m ^ 2 * ((2 * d + 1) * d + 1) + m)))
    (a : Fin (m + 1) → Repr n) (g h : Fin ((2 * d + 1) * d + 2) → Repr n) (r : ℕ),
    (∀ j, size (a j) ≤ B) → (∀ s, size (g s) ≤ B) → (∀ s, size (h s) ≤ B) →
    size (ops.awGeneral m ((2 * d + 1) * d + 1) hchar a g h r) ≤ R ^ 56 * B

private noncomputable def spFormulaOps.{u} (F : Type u) [Field F] :
    FactorOps F (SPFormula F) where
  poly := SPFormula.polynomial
  pDepth := SPFormula.productDepth
  const := SPFormula.const
  input := .input
  add := SPFormula.add
  mul := SPFormula.mul
  sumOn := SPFormula.sumOn
  prodOn := SPFormula.prodOn
  subst := SPFormula.substFormula
  preprocIn := preprocInputFormula
  shiftIn v := SPFormula.affineInput id (fun _ => 1) v
  hasseDerivLast := SPFormula.hasseDerivLastNodes
  coeffLast := SPFormula.coeffLastNodes
  subsetLowPartNodes := SPFormula.subsetLowPartNodes
  interpScalar := SPFormula.interpScalar
  awGeneral := awGeneralFormula
  poly_const := SPFormula.polynomial_const
  pDepth_const := SPFormula.productDepth_const
  poly_input := SPFormula.polynomial_input
  pDepth_input := SPFormula.productDepth_input
  poly_add := SPFormula.polynomial_add
  pDepth_add_le c xs h := (SPFormula.productDepth_add c xs).le.trans (Finset.sup_le fun i _ => h i)
  poly_mul := SPFormula.polynomial_mul
  pDepth_mul_le xs h := (SPFormula.productDepth_mul xs).le.trans <|
    Nat.add_le_add_right (Finset.sup_le fun i _ => h i) 1
  poly_sumOn s c xs := SPFormula.polynomial_sumOn s c xs
  pDepth_sumOn_le _ _ _ h := SPFormula.productDepth_sumOn_le _ h
  poly_prodOn s xs := SPFormula.polynomial_prodOn s xs
  pDepth_prodOn_le _ _ h := SPFormula.productDepth_prodOn_le h
  poly_subst := SPFormula.polynomial_substFormula
  pDepth_subst_le gs f h := SPFormula.productDepth_substFormula_le h f
  poly_preprocIn := polynomial_preprocInputFormula
  pDepth_preprocIn := productDepth_preprocInputFormula
  poly_shiftIn v i := by rw [SPFormula.polynomial_affineInput, id_eq, map_one, one_mul]
  pDepth_shiftIn v i := SPFormula.productDepth_affineInput _ _ _ i
  lastVariableEquiv_hasseDerivLast := SPFormula.lastVariableEquiv_hasseDerivLastNodes
  pDepth_hasseDerivLast_le := SPFormula.productDepth_hasseDerivLastNodes_le
  poly_coeffLast nodes k _ hdeg := SPFormula.polynomial_coeffLastNodes nodes hdeg k
  pDepth_coeffLast_le := SPFormula.productDepth_coeffLastNodes_le
  poly_subsetLowPartNodes nodes S _ hdeg r := SPFormula.polynomial_subsetLowPartNodes nodes S hdeg r
  pDepth_subsetLowPartNodes_le := SPFormula.productDepth_subsetLowPartNodes_le
  poly_interpScalar nodes s _ _ hP hfs := SPFormula.polynomial_interpScalar nodes s hP hfs
  pDepth_interpScalar_le nodes s _ h := SPFormula.productDepth_interpScalar_le nodes s h
  poly_awGeneral := polynomial_awGeneralFormula
  pDepth_awGeneral_le m D hchar _ _ _ _ ha hg hh r :=
    productDepth_awGeneralFormula_le m D hchar ha hg hh r

private noncomputable def spCircuitOps.{u} (F : Type u) [Field F] :
    FactorOps F (SPCircuit F) where
  poly := SPCircuit.polynomial
  pDepth := SPCircuit.productDepth
  const := SPCircuit.const
  input := SPCircuit.input
  add := SPCircuit.add
  mul := SPCircuit.mul
  sumOn := SPCircuit.sumOn
  prodOn := SPCircuit.prodOn
  subst := SPCircuit.substCircuit
  preprocIn := preprocInputCircuit
  shiftIn v := SPCircuit.affineInput id (fun _ => 1) v
  hasseDerivLast := SPCircuit.hasseDerivLastNodes
  coeffLast := SPCircuit.coeffLastNodes
  subsetLowPartNodes := SPCircuit.subsetLowPartNodes
  interpScalar := SPCircuit.interpScalar
  awGeneral := awGeneralCircuit
  poly_const := SPCircuit.polynomial_const
  pDepth_const := SPCircuit.productDepth_const
  poly_input := SPCircuit.polynomial_input
  pDepth_input := SPCircuit.productDepth_input
  poly_add := SPCircuit.polynomial_add
  pDepth_add_le := SPCircuit.productDepth_add_le
  poly_mul := SPCircuit.polynomial_mul
  pDepth_mul_le := SPCircuit.productDepth_mul_le
  poly_sumOn := SPCircuit.polynomial_sumOn
  pDepth_sumOn_le _ _ _ h := SPCircuit.productDepth_sumOn_le _ h
  poly_prodOn := SPCircuit.polynomial_prodOn
  pDepth_prodOn_le _ _ h := SPCircuit.productDepth_prodOn_le h
  poly_subst := SPCircuit.polynomial_substCircuit
  pDepth_subst_le gs f h := SPCircuit.productDepth_substCircuit_le h f
  poly_preprocIn := polynomial_preprocInputCircuit
  pDepth_preprocIn := productDepth_preprocInputCircuit
  poly_shiftIn v i := by rw [SPCircuit.polynomial_affineInput, id_eq, map_one, one_mul]
  pDepth_shiftIn v i := SPCircuit.productDepth_affineInput _ _ _ i
  lastVariableEquiv_hasseDerivLast := SPCircuit.lastVariableEquiv_hasseDerivLastNodes
  pDepth_hasseDerivLast_le := SPCircuit.productDepth_hasseDerivLastNodes_le
  poly_coeffLast nodes k _ hdeg := SPCircuit.polynomial_coeffLastNodes nodes hdeg k
  pDepth_coeffLast_le := SPCircuit.productDepth_coeffLastNodes_le
  poly_subsetLowPartNodes nodes S _ hdeg r := SPCircuit.polynomial_subsetLowPartNodes nodes S hdeg r
  pDepth_subsetLowPartNodes_le := SPCircuit.productDepth_subsetLowPartNodes_le
  poly_interpScalar nodes s _ _ hP hfs := SPCircuit.polynomial_interpScalar nodes s hP hfs
  pDepth_interpScalar_le nodes s _ h := SPCircuit.productDepth_interpScalar_le nodes s h
  poly_awGeneral := polynomial_awGeneralCircuit
  pDepth_awGeneral_le m D hchar _ _ _ _ ha hg hh r :=
    productDepth_awGeneralCircuit_le m D hchar ha hg hh r

private theorem spFormulaSizeSpec (F : Type*) [Field F] (n d : ℕ) :
    FactorSizeSpec (spFormulaOps F) (fun x => x.nodeCount) n d (d + 4) := by
  generalize hR_eq : d + 4 = R
  have ⟨hR4, hR1⟩ : 4 ≤ R ∧ 1 ≤ R := by omega
  have hpow_mul {c a k : ℕ} (hc : c ≤ 4 ^ k) : c * R ^ a ≤ R ^ (a + k) :=
    (Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hR4 k))).trans_eq
      (by rw [mul_comm, ← pow_add])
  have hlin {a b M B : ℕ} (hB : 1 ≤ B) (ha : a ≤ b * B) (hb : b + 1 ≤ M) : a + 1 ≤ M * B :=
    (Nat.add_le_add ha hB).trans (Nat.add_one_mul b B ▸ Nat.mul_le_mul_right B hb)
  have hfin {m B : ℕ} {ι : Type} (s : Finset ι) (hs : #s ≤ 2 * R) (hRB : R ≤ B)
      (xs : ι → SPFormula F m) (hxs : ∀ i ∈ s, (xs i).nodeCount ≤ B) :
      (∑ i ∈ s, (xs i).nodeCount) + 1 ≤ R ^ 2 * B :=
    hlin (by omega) ((sum_le_card_nsmul s _ B hxs).trans
      (by simpa [smul_eq_mul] using Nat.mul_le_mul_right B hs))
      ((by omega : 2 * R + 1 ≤ 3 * R).trans (by simpa using hpow_mul (a := 1) (k := 1) (by decide)))
  have hsubst {m₁ m₂ S : ℕ} (hS : 1 ≤ S) (hSR : S ≤ R) (G : Fin m₁ → SPFormula F m₂)
      (hG : ∀ i, (G i).nodeCount ≤ S) (x : SPFormula F m₁) :
      (SPFormula.substFormula G x).nodeCount ≤ R ^ 3 * x.nodeCount :=
    ((SPFormula.nodeCount_substFormula_le hG hS x).trans_eq (mul_comm _ _)).trans
      (Nat.mul_le_mul_right _ (hSR.trans (Nat.le_self_pow (n := 3) (by decide) R)))
  have hlin_pow {a b c k p B : ℕ} (hRB : R ^ 2 ≤ B) (ha : a ≤ b * B)
      (hb : b + 1 ≤ c * R ^ k) (hc : c ≤ 4 ^ p) : a + 1 ≤ R ^ (k + p) * B :=
    hlin ((Nat.one_le_pow 2 R hR1).trans hRB) ha (hb.trans (hpow_mul hc))
  refine ⟨by omega, fun x => Formula.nodeCount_pos x,
    fun _ => by simpa [spFormulaOps, SPFormula.const, Formula.nodeCount_gate] using hR1,
    fun _ => by simpa [spFormulaOps, Formula.nodeCount_input] using hR1,
    fun {m k B} _ hk hRB c xs hxs => by
      dsimp only [spFormulaOps]
      rw [SPFormula.add, Formula.nodeCount_gate]
      exact hlin (by omega) ((sum_le_card_nsmul univ _ B fun i _ => hxs i).trans
        (by simpa [smul_eq_mul] using Nat.mul_le_mul_right B hk)) (by omega),
    fun {B} hRB xs hxs => by
      dsimp only [spFormulaOps]
      rw [SPFormula.mul, Formula.nodeCount_gate, Fin.sum_univ_two]
      exact hlin (by omega) (Nat.add_le_add (hxs 0) (hxs 1) |>.trans_eq (two_mul B).symm)
        (by omega),
    fun _ s hs hRB _ xs hxs => (SPFormula.nodeCount_sumOn s _ xs).le.trans (hfin s hs hRB xs hxs),
    fun _ s hs hRB xs hxs => (SPFormula.nodeCount_prodOn s xs).le.trans (hfin s hs hRB xs hxs),
    fun a b x => hsubst (by omega) hR4 _ (fun i => (nodeCount_preprocInputFormula a b i).le) x,
    fun _ v x => hsubst (by omega) (by omega) _
      (fun i => (SPFormula.nodeCount_affineInput id (fun _ => (1 : F)) v i).le) x,
    fun {D B} hD hRB nodes k x hx => (SPFormula.nodeCount_hasseDerivLastNodes_le nodes k x).trans <|
      hlin_pow (c := 4) (k := 1) (p := 2) hRB
        (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega : D + 1 ≤ R)) hx)
        (by simpa only [pow_one] using show 3 * R + 1 ≤ 4 * R by omega) (by decide),
    fun {D B} hD hRB nodes k x hx => (SPFormula.nodeCount_coeffLastNodes_le nodes k x).trans <|
      hlin_pow (c := 3) (k := 2) (p := 2) hRB (Nat.mul_le_mul hD hx) (by omega) (by decide),
    fun {D B} hD hRB nodes r x hx =>
      (SPFormula.nodeCount_subsetLowPartNodes_le nodes univ r x).trans <|
        hlin_pow (c := 7) (k := 2) (p := 2) hRB
          (Nat.mul_le_mul (by omega : 3 * (D + 1) ≤ 6 * R ^ 2) hx) (by omega) (by decide),
    fun {D B} hD hRB nodes s fs hfs => (SPFormula.nodeCount_interpScalar_le nodes s hfs).trans <|
      hlin_pow (c := 3) (k := 2) (p := 1) hRB (Nat.mul_le_mul_right B hD) (by omega) (by decide),
    fun {m B} hmd _ hchar a g h r ha hg hh =>
      (nodeCount_awGeneralFormula_le m _ hchar ha hg hh r).trans <|
        Nat.mul_le_mul_right B ((awUniversalCost_le_pow hmd (by omega)).trans
          (Nat.pow_le_pow_right hR1 (by omega)))⟩

private theorem spCircuitSizeSpec (F : Type*) [Field F] (n d : ℕ) :
    FactorSizeSpec (spCircuitOps F) (fun x => x.wireSize) n d (d + n + 5) := by
  generalize hR_eq : d + n + 5 = R
  have ⟨hR5, hR1⟩ : 5 ≤ R ∧ 1 ≤ R := by omega
  have hR2_1 : 1 ≤ R ^ 2 := Nat.one_le_pow 2 R hR1
  have hpow_mul {c a k : ℕ} (hc : c ≤ 5 ^ k) : c * R ^ a ≤ R ^ (a + k) :=
    (Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hR5 k))).trans_eq
      (by rw [mul_comm, ← pow_add])
  have h5R : 5 * R ≤ R ^ 2 := by simpa using hpow_mul (a := 1) (k := 1) (by decide)
  have hfin {m B : ℕ} {ι : Type} (hm : m ≤ n + 1) (s : Finset ι) (hs : #s ≤ 2 * R) (hRB : R ≤ B)
      (xs : ι → SPCircuit F m) (hxs : ∀ i ∈ s, (xs i).wireSize ≤ B) :
      (∑ i ∈ s, (xs i).wireSize) + #s + m + 1 ≤ R ^ 2 * B := by
    have hsum := (sum_le_card_nsmul s _ B hxs).trans
      (by simpa [smul_eq_mul] using Nat.mul_le_mul_right B hs)
    have hmul : (2 * R + 3) * B ≤ R ^ 2 * B := Nat.mul_le_mul_right B (by omega)
    rw [add_mul] at hmul
    omega
  have hsubst {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ n + 1) (hm₂ : m₂ ≤ n + 1) (G : Fin m₁ → SPCircuit F m₂)
      (hG : ∀ i, (G i).wireSize ≤ 4 * R) (x : SPCircuit F m₁) :
      (SPCircuit.substCircuit G x).wireSize ≤ R ^ 3 * x.wireSize := by
    have hsum : ∑ i : Fin m₁, (G i).wireSize ≤ 4 * R ^ 2 :=
      ((sum_le_card_nsmul univ _ (4 * R) fun i _ => hG i).trans
        (by simpa [smul_eq_mul] using Nat.mul_le_mul_right (4 * R) (by omega : m₁ ≤ R))).trans_eq
        (by rw [mul_left_comm, ← sq])
    have hle : (4 * R ^ 2 + m₂) + x.wireSize ≤ 5 * R ^ 2 * x.wireSize :=
      (Nat.add_le_add (Nat.le_mul_of_pos_right _ (SPCircuit.wireSize_pos x)) le_rfl).trans <|
        (Nat.add_one_mul (4 * R ^ 2 + m₂) x.wireSize).symm ▸
          Nat.mul_le_mul_right _ (by omega : 4 * R ^ 2 + m₂ + 1 ≤ 5 * R ^ 2)
    exact ((SPCircuit.wireSize_substCircuit_le G x).trans
        (show _ ≤ 5 * R ^ 2 * x.wireSize by omega)).trans
      (Nat.mul_le_mul_right _ (hpow_mul (a := 2) (k := 1) (by decide)))
  have hsmall {m k B : ℕ} (hm : m ≤ n + 1) (hk : k ≤ 2) (hRB : R ≤ B)
      (xs : Fin k → SPCircuit F m) (hxs : ∀ i, (xs i).wireSize ≤ B) :
      (∑ i, (xs i).wireSize) + k + m + 1 ≤ R * B := by
    have hsum := (sum_le_card_nsmul univ _ B fun i _ => hxs i).trans
      (by simpa [smul_eq_mul] using Nat.mul_le_mul_right B hk)
    have h3 : 3 * B ≤ R * B := Nat.mul_le_mul_right B (by omega)
    omega
  have hmul_tail {a b c d e k p B : ℕ} (ha : a ≤ c * R ^ k) (hb : b ≤ d * B) (he : e ≤ 3 * B)
      (hc : c * d + 3 ≤ 5 ^ p) : a * b + e ≤ R ^ (k + p) * B :=
    (Nat.add_le_add ((Nat.mul_le_mul ha hb).trans_eq (by ring))
      (he.trans (Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right 3
        (Nat.pow_pos (by omega)))))).trans <|
      (show c * d * R ^ k * B + 3 * R ^ k * B = (c * d + 3) * R ^ k * B by ring) ▸
        Nat.mul_le_mul_right B (hpow_mul hc)
  have hnR2 : (n + 2) ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hn1R2 : (n + 1) ^ 2 + n ≤ R ^ 2 := by nlinarith
  have hR_le_R2 : R ≤ R ^ 2 := by omega
  refine ⟨by omega, fun x => SPCircuit.wireSize_pos x,
    fun _ => (SPCircuit.wireSize_const _).le.trans (by omega),
    fun _ => (SPCircuit.wireSize_input _).le.trans (by omega),
    fun hm hk hRB c xs hxs => (SPCircuit.wireSize_add_le c xs).trans (hsmall hm hk hRB xs hxs),
    fun hRB xs hxs => (SPCircuit.wireSize_mul_le xs).trans (hsmall le_rfl le_rfl hRB xs hxs),
    fun hm s hs hRB c xs hxs =>
      (SPCircuit.wireSize_sumOn_le s c xs).trans (hfin hm s hs hRB xs hxs),
    fun hm s hs hRB xs hxs => (SPCircuit.wireSize_prodOn_le s xs).trans (hfin hm s hs hRB xs hxs),
    fun a b x => hsubst (by omega) le_rfl _
      (fun i => (wireSize_preprocInputCircuit_le a b i).trans (by omega)) x,
    fun hm v x => hsubst hm hm _
      (fun i => (SPCircuit.wireSize_affineInput_le _ _ _ i).trans (by omega)) x,
    fun {D B} hD hRB nodes k x hx =>
      (SPCircuit.wireSize_hasseDerivLastNodes_le nodes k x).trans <| by
        simpa only [add_assoc] using hmul_tail (c := 1) (d := 7) (k := 1) (p := 2)
          (by simpa only [one_mul, pow_one] using show D + 1 ≤ R by omega)
          (by omega) (by omega) (by norm_num),
    fun {D B} hD hRB nodes k x hx => (SPCircuit.wireSize_coeffLastNodes_le nodes k x).trans <| by
      simpa only [add_assoc] using hmul_tail (c := 2) (d := 2) (k := 2) (p := 2)
        hD (by omega) (by omega) (by norm_num),
    fun {D B} hD hRB nodes r x hx =>
      (SPCircuit.wireSize_subsetLowPartNodes_le nodes univ r x).trans <| by
        simpa only [add_assoc] using hmul_tail (c := 2) (d := 5) (k := 2) (p := 2)
          hD (by omega) (by omega) (by norm_num),
    fun {D B} hD hRB nodes s fs hfs => (SPCircuit.wireSize_interpScalar_le nodes s hfs).trans <| by
      simpa only [add_assoc, one_mul] using hmul_tail (c := 2) (d := 1) (k := 2) (p := 1)
        hD (by omega) (by omega) (by norm_num),
    fun {m B} hmd hRB hchar a g h r ha hg hh =>
      (wireSize_awGeneralCircuit_le m _ hchar ha hg hh r).trans <| by
        have hB1 : 1 ≤ B := hR2_1.trans hRB
        have hK := Nat.mul_le_mul_right B <|
          ((show (m + 1) + 2 * ((2 * d + 1) * d + 1 + 1) ≤ 5 * R ^ 2 by nlinarith).trans
            (hpow_mul (a := 2) (k := 1) (by decide))).trans
            (Nat.pow_le_pow_right hR1 (by omega : 3 ≤ 55))
        have haw := (awUniversalCost_le_pow hmd (by omega : d + 4 ≤ R)).trans
          (Nat.le_mul_of_pos_right _ hB1)
        have hn_le : n ≤ R ^ 55 * B :=
          (by omega : n ≤ R).trans (base_le_pow_mul hR1 hB1 (by omega))
        have h56 : 5 * (R ^ 55 * B) ≤ R ^ 56 * B :=
          mul_assoc 5 (R ^ 55) B ▸ Nat.mul_le_mul_right B (hpow_mul (a := 55) (k := 1) (by decide))
        omega⟩

private lemma FactorOps.poly_shift {F : Type*} [Field F] {Repr : ℕ → Type*}
    (ops : FactorOps F Repr) {n : ℕ} (v : Fin n → F) (x : Repr n) :
    ops.poly (ops.subst (ops.shiftIn v) x) = MvPolynomial.shift v (ops.poly x) :=
  (ops.poly_subst _ x).trans <|
    congrArg (fun u => aeval u (ops.poly x)) (funext (ops.poly_shiftIn v))

private lemma FactorOps.pDepth_shift {F : Type*} [Field F] {Repr : ℕ → Type*}
    (ops : FactorOps F Repr) {n : ℕ} (v : Fin n → F) (x : Repr n) :
    ops.pDepth (ops.subst (ops.shiftIn v) x) ≤ ops.pDepth x :=
  (ops.pDepth_subst_le (B := 0) _ x fun i => (ops.pDepth_shiftIn v i).le).trans (Nat.add_zero _).le

private noncomputable def evalGAt {F : Type*} [Field F] {Repr : ℕ → Type*} (ops : FactorOps F Repr)
    {n : ℕ} (d : ℕ) (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (R_H : Repr (n + 1)) (z₀ : F) : Repr n :=
  let R_Hz₀ := ops.subst (ops.shiftIn (Fin.lastCases z₀ 0)) R_H
  let R_dHz₀ := ops.hasseDerivLast nodes_d 1 R_Hz₀
  let R_rem := ops.add ![h₁.eval z₀, -1] ![ops.input (Fin.last n), R_Hz₀]
  let R_msum := ops.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    ops.coeffLast nodes_Rw (m' - 1)
      (ops.mul ![R_dHz₀, ops.prodOn (range m') fun _ => R_rem])
  ops.add ![1, h₁.eval z₀ ^ (2 * d + 1) * z₀]
    ![ops.subsetLowPartNodes nodes_Rw univ d R_msum, ops.const 1]

private theorem poly_evalGAt {F : Type*} [Field F] {Repr : ℕ → Type*} (ops : FactorOps F Repr)
    {n d : ℕ} (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    {H : MvPolynomial (Fin (n + 1)) F} (hH_deg : H.totalDegree ≤ d)
    {R_H : Repr (n + 1)} (hR_H : ops.poly R_H = H) (z₀ : F) :
    ops.poly (evalGAt ops d nodes_d nodes_Rw (specZeroPoly H).derivative R_H z₀) =
      (paramRootPoly d H).eval (MvPolynomial.C z₀) := by
  set h₁ := (specZeroPoly H).derivative
  obtain ⟨hHz₀_deg, hmul_deg_all, halg_eq⟩ := eval_paramRootPoly_spec hH_deg z₀
  rw [← halg_eq]
  set H_z₀ := MvPolynomial.shift (Fin.lastCases z₀ 0) H
  dsimp only [evalGAt]
  set R_Hz₀ := ops.subst (ops.shiftIn (Fin.lastCases z₀ 0)) R_H
  set R_dHz₀ := ops.hasseDerivLast nodes_d 1 R_Hz₀
  set R_rem := ops.add ![h₁.eval z₀, -1] ![ops.input (Fin.last n), R_Hz₀]
  set R_msum := ops.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
    ops.coeffLast nodes_Rw (m' - 1) (ops.mul ![R_dHz₀, ops.prodOn (range m') fun _ => R_rem])
  have hHz₀_poly : ops.poly R_Hz₀ = H_z₀ := by rw [ops.poly_shift, hR_H]
  have hdHz₀_poly : ops.poly R_dHz₀ = MvPolynomial.pderiv (Fin.last n) H_z₀ := by
    rw [← polyHasseDerivLast_one]
    apply (lastVariableEquiv F n).injective
    rw [ops.lastVariableEquiv_hasseDerivLast nodes_d 1
        (hHz₀_poly ▸ (degreeOf_le_totalDegree _ _).trans hHz₀_deg),
      hHz₀_poly, lastVariableEquiv_polyHasseDerivLast]
  have hmsum_poly : ops.poly R_msum = ∑ m' ∈ Icc 1 (2 * d),
      MvPolynomial.C (h₁.eval z₀ ^ (2 * d - m')) *
        (lastVariableEquiv F n (MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m')).coeff
            (m' - 1) := by
    rw [ops.poly_sumOn]
    refine sum_congr rfl fun m' hm' => congrArg _ ?_
    have hmul_p : ops.poly (ops.mul ![R_dHz₀, ops.prodOn (range m') fun _ => R_rem]) =
        MvPolynomial.pderiv (Fin.last n) H_z₀ *
          (MvPolynomial.C (h₁.eval z₀) * MvPolynomial.X (Fin.last n) - H_z₀) ^ m' := by
      simp [R_rem, ops.poly_mul, ops.poly_prodOn, ops.poly_add, ops.poly_input,
        Fin.prod_univ_two, Fin.sum_univ_two, hdHz₀_poly, hHz₀_poly, sub_eq_add_neg]
    rw [ops.poly_coeffLast nodes_Rw (m' - 1) (hmul_p ▸ (degreeOf_le_totalDegree _ _).trans
      (hmul_deg_all m' hm')), hmul_p]
  have hmsum_deg : ∀ s ∈ (ops.poly R_msum).support, subsetDegree univ s ≤ 2 * d ^ 2 + 3 * d := by
    intro s hs
    rw [subsetDegree_univ]
    refine (le_totalDegree hs).trans (hmsum_poly ▸ totalDegree_finsetSum_le fun m' hm' => ?_)
    have hdeg_c := (totalDegree_coeff_lastVariableEquiv_le _ (m' - 1)).trans (hmul_deg_all m' hm')
    total_degree
  rw [ops.poly_add, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ops.poly_subsetLowPartNodes nodes_Rw univ hmsum_deg d, subsetLowPart_univ,
    ops.poly_const, map_one, one_mul, mul_one, hmsum_poly, add_comm]

private theorem pDepth_evalGAt_le {F : Type*} [Field F] {Repr : ℕ → Type*} (ops : FactorOps F Repr)
    {n d : ℕ} (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (R_H : Repr (n + 1)) (z₀ : F) :
    ops.pDepth (evalGAt ops d nodes_d nodes_Rw h₁ R_H z₀) ≤ ops.pDepth R_H + 2 :=
  ops.pDepth_add_le _ _ (Fin.forall_fin_two.mpr
    ⟨(ops.pDepth_subsetLowPartNodes_le _ _ _ _).trans <| ops.pDepth_sumOn_le _ _ _ fun _ _ =>
      (ops.pDepth_coeffLast_le _ _ _).trans <| ops.pDepth_mul_le _ (Fin.forall_fin_two.mpr
        ⟨(ops.pDepth_hasseDerivLast_le _ _ _).trans
          ((ops.pDepth_shift _ R_H).trans (Nat.le_succ _)),
        ops.pDepth_prodOn_le (Δ := ops.pDepth R_H) _ _ fun _ _ =>
          ops.pDepth_add_le _ _ (Fin.forall_fin_two.mpr
            ⟨by simp [ops.pDepth_input], ops.pDepth_shift _ R_H⟩)⟩),
      by simp [ops.pDepth_const]⟩)

private theorem size_evalGAt_le {F : Type*} [Field F] {Repr : ℕ → Type*} {ops : FactorOps F Repr}
    {size : ∀ {m}, Repr m → ℕ} {n d R S : ℕ} (hs : FactorSizeSpec ops size n d R)
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) {R_H : Repr (n + 1)} (hS : 1 ≤ S)
    (hR_H : size R_H ≤ R ^ 6 * S) (z₀ : F) :
    size (evalGAt ops d nodes_d nodes_Rw h₁ R_H z₀) ≤ R ^ 24 * S := by
  have hdR := hs.hdR
  have hR1 : 1 ≤ R := by omega
  have hRw : 2 * d ^ 2 + 3 * d + 1 ≤ 2 * R ^ 2 := by nlinarith
  dsimp only [evalGAt]
  set R_Hz₀ := ops.subst (ops.shiftIn (Fin.lastCases z₀ 0)) R_H
  set R_dHz₀ := ops.hasseDerivLast nodes_d 1 R_Hz₀
  set R_rem := ops.add ![h₁.eval z₀, -1] ![ops.input (Fin.last n), R_Hz₀]
  have hHz₀ : size R_Hz₀ ≤ R ^ 9 * S :=
    mul_pow_mul_le <| (hs.size_substShift_le le_rfl _ R_H).trans (Nat.mul_le_mul_left _ hR_H)
  have hdHz₀ : size R_dHz₀ ≤ R ^ 12 * S :=
    mul_pow_mul_le <| hs.size_hasseDerivLast_le le_rfl (pow_le_pow_mul hR1 hS (by omega))
      nodes_d 1 R_Hz₀ hHz₀
  have hrem : size R_rem ≤ R ^ 10 * S :=
    (hs.size_add_le le_rfl le_rfl (base_le_pow_mul hR1 hS (by omega)) _ _
      (Fin.forall_fin_two.mpr ⟨(hs.size_input_le _).trans (base_le_pow_mul hR1 hS (by omega)),
        hHz₀⟩)).trans_eq (by rw [← mul_assoc, ← pow_succ'])
  have hmsum : size (ops.sumOn (Icc 1 (2 * d)) (fun m' => h₁.eval z₀ ^ (2 * d - m')) fun m' =>
      ops.coeffLast nodes_Rw (m' - 1) (ops.mul ![R_dHz₀, ops.prodOn (range m') fun _ => R_rem])) ≤
      R ^ 19 * S :=
    mul_pow_mul_le <| hs.size_sumOn_le (Nat.le_succ n) (Icc 1 (2 * d))
      ((Nat.card_Icc 1 (2 * d)).trans_le (by omega))
      (base_le_pow_mul hR1 hS (by omega)) _ _ fun m' hm' =>
        mul_pow_mul_le <| hs.size_coeffLast_le hRw (pow_le_pow_mul hR1 hS (b := 13) (by omega))
          nodes_Rw (m' - 1) _ <| (hs.size_mul_le (base_le_pow_mul hR1 hS (by omega)) _
            (Fin.forall_fin_two.mpr ⟨hdHz₀, mul_pow_mul_le <| hs.size_prodOn_le le_rfl (range m')
              ((card_range m').trans_le ((mem_Icc.mp hm').2.trans (by omega)))
              (base_le_pow_mul hR1 hS (by omega)) _ fun _ _ => hrem⟩)).trans_eq
              (by rw [← mul_assoc, ← pow_succ'])
  have hsub : size (ops.subsetLowPartNodes nodes_Rw univ d _) ≤ R ^ 23 * S :=
    mul_pow_mul_le <| hs.size_subsetLowPartNodes_le hRw (pow_le_pow_mul hR1 hS (by omega))
      nodes_Rw d _ hmsum
  exact (hs.size_add_le (Nat.le_succ n) le_rfl (base_le_pow_mul hR1 hS (by omega)) _ _
    (Fin.forall_fin_two.mpr ⟨hsub,
      (hs.size_const_le 1).trans (base_le_pow_mul hR1 hS (by omega))⟩)).trans_eq
    (by rw [← mul_assoc, ← pow_succ'])

private noncomputable def irredFactor {F : Type*} [Field F] {Repr : ℕ → Type*}
    (ops : FactorOps F Repr) {n d m : ℕ}
    (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F)
    (h₀ h₁ : Polynomial F) (R_in : Repr n) : Repr n :=
  let hb := pow5Bounds d
  let D_z := (2 * d + 1) * d + 1
  let D_den := h₁ ^ (2 * d + 1)
  let nodes_d := hchar.natNodes (r := d) hb.le_d
  let nodes_Rw := hchar.natNodes (r := 2 * d ^ 2 + 3 * d) hb.le_Rw
  let nodes_Dz := hchar.natNodes (r := D_z) hb.le_Dz
  let nodes_d2 := hchar.natNodes (r := d ^ 2) hb.le_d2
  let R_H := ops.hasseDerivLast nodes_d (e - 1) (ops.subst (ops.preprocIn a b) R_in)
  let gR : Fin (D_z + 1) → Repr n := fun s =>
    ops.interpScalar nodes_Dz s.val fun j =>
      evalGAt ops d nodes_d nodes_Rw h₁ R_H (nodes_Dz j)
  let R_aw := ops.awGeneral m D_z (hchar.mono (hb.le_aw m hmd))
    (fun r => ops.const (h₀.coeff r.val)) gR (fun s => ops.const (D_den.coeff s.val)) m
  ops.subst (ops.shiftIn (-b))
    (ops.add ![(-1 : F) ^ m * c_m * c_den⁻¹] ![ops.subsetLowPartNodes nodes_d2 univ d R_aw])

private theorem poly_irredFactor {F : Type*} [Field F] {Repr : ℕ → Type*} (ops : FactorOps F Repr)
    {n d m : ℕ} (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F) (R_in : Repr n)
    {h : MvPolynomial (Fin n) F} :
    let P_f := preprocPoly a b (ops.poly R_in)
    let H := polyHasseDerivLast (e - 1) P_f
    let h₀ := specZeroPoly (C c_m⁻¹ * preprocPoly a b h)
    let h₁ := (specZeroPoly H).derivative
    let D_z := (2 * d + 1) * d + 1
    let Φ_m := (awPhiPoly F m D_z (fun r => MvPolynomial.C (h₀.coeff r))
      (fun s => (paramRootPoly d H).coeff s)
      (fun s => MvPolynomial.C ((h₁ ^ (2 * d + 1)).coeff s))).coeff m
    P_f.totalDegree ≤ d → H.totalDegree ≤ d → h₀.natDegree = m →
    (h₁ ^ (2 * d + 1)).natDegree ≤ D_z → Φ_m.totalDegree ≤ d ^ 2 →
    MvPolynomial.shift (-b)
      (MvPolynomial.C ((-1 : F) ^ m * c_m * c_den⁻¹) * truncateTotalDegree d Φ_m) = h →
    ops.poly (irredFactor ops hmd hchar e a b c_m c_den h₀ h₁ R_in) = h := by
  intro P_f H h₀ h₁ D_z Φ_m hPf_deg hH_deg hspec_deg hDden_deg hPhim_deg hrec_h
  dsimp only [irredFactor]
  let nodes_d := hchar.natNodes (r := d) (pow5Bounds d).le_d
  let nodes_Rw := hchar.natNodes (r := 2 * d ^ 2 + 3 * d) (pow5Bounds d).le_Rw
  let nodes_Dz := hchar.natNodes (r := D_z) (pow5Bounds d).le_Dz
  let R_H := ops.hasseDerivLast nodes_d (e - 1) (ops.subst (ops.preprocIn a b) R_in)
  let gR : Fin (D_z + 1) → Repr n := fun s =>
    ops.interpScalar nodes_Dz s.val fun j => evalGAt ops d nodes_d nodes_Rw h₁ R_H (nodes_Dz j)
  let R_aw := ops.awGeneral m D_z (hchar.mono ((pow5Bounds d).le_aw m hmd))
    (fun r => ops.const (h₀.coeff r.val)) gR (fun s => ops.const ((h₁ ^ (2 * d + 1)).coeff s.val)) m
  have hPf_poly : ops.poly (ops.subst (ops.preprocIn a b) R_in) = P_f :=
    (ops.poly_subst _ R_in).trans <|
      congrArg (fun u => aeval u (ops.poly R_in)) (funext (ops.poly_preprocIn a b))
  have hH_poly : ops.poly R_H = H := by
    apply (lastVariableEquiv F n).injective
    rw [ops.lastVariableEquiv_hasseDerivLast nodes_d (e - 1)
        (hPf_poly.symm ▸ (degreeOf_le_totalDegree _ _).trans hPf_deg),
      hPf_poly, lastVariableEquiv_polyHasseDerivLast]
  have hconst_eq {k : ℕ} (p : Polynomial F) (hp : p.natDegree ≤ k) :
      (fun i => if hi : i < k + 1 then ops.poly (ops.const (n := n) (p.coeff i)) else 0) =
        fun i => MvPolynomial.C (p.coeff i) := funext fun i => by
    split_ifs with hi
    · exact ops.poly_const _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (Nat.le_of_not_lt hi)), map_zero]
  have hg_eq : (fun s => if hs : s < D_z + 1 then ops.poly (gR ⟨s, hs⟩) else 0) =
      fun s => (paramRootPoly d H).coeff s := funext fun s => by
    have hG_deg := natDegree_paramRootPoly_le hH_deg
    split_ifs with hs
    · exact ops.poly_interpScalar nodes_Dz s hG_deg fun j => poly_evalGAt ops _ _ hH_deg hH_poly _
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hG_deg.trans_lt (Nat.le_of_not_lt hs))).symm
  have haw_poly : ops.poly R_aw = Φ_m := by
    rw [ops.poly_awGeneral, hconst_eq h₀ hspec_deg.le, hg_eq,
      hconst_eq (h₁ ^ (2 * d + 1)) hDden_deg]
  have haw_deg : ∀ s ∈ (ops.poly R_aw).support, subsetDegree univ s ≤ d ^ 2 := fun s hs =>
    (subsetDegree_univ s).trans_le ((le_totalDegree hs).trans (haw_poly.symm ▸ hPhim_deg))
  rw [ops.poly_shift, ops.poly_add, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero]
  rw [ops.poly_subsetLowPartNodes _ univ haw_deg d, subsetLowPart_univ, haw_poly, hrec_h]

private theorem pDepth_irredFactor_le {F : Type*} [Field F] {Repr : ℕ → Type*}
    (ops : FactorOps F Repr) {n d m : ℕ} (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F) (h₀ h₁ : Polynomial F) (R_in : Repr n) :
    ops.pDepth (irredFactor ops hmd hchar e a b c_m c_den h₀ h₁ R_in) ≤ ops.pDepth R_in + 7 :=
  (ops.pDepth_shift (-b) _).trans <| ops.pDepth_add_le _ _ <| Fin.forall_fin_one.mpr <|
    (ops.pDepth_subsetLowPartNodes_le _ _ _ _).trans <|
      (ops.pDepth_awGeneral_le m _ _ (Δ := ops.pDepth R_in + 2)
        (fun _ => (ops.pDepth_const _).le.trans (Nat.zero_le _))
        (fun s => ops.pDepth_interpScalar_le _ s.val fun _ =>
          (pDepth_evalGAt_le ops _ _ h₁ _ _).trans <| Nat.add_le_add_right
            ((ops.pDepth_hasseDerivLast_le _ _ _).trans
              ((ops.pDepth_subst_le (B := 0) _ R_in fun i => (ops.pDepth_preprocIn a b i).le).trans
                (Nat.add_zero _).le)) 2)
        (fun _ => (ops.pDepth_const _).le.trans (Nat.zero_le _)) m)

private theorem size_irredFactor_le {F : Type*} [Field F] {Repr : ℕ → Type*}
    {ops : FactorOps F Repr} {size : ∀ {m}, Repr m → ℕ} {n d m R : ℕ}
    (hs : FactorSizeSpec ops size n d R)
    (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F) (h₀ h₁ : Polynomial F) (R_in : Repr n) :
    size (irredFactor ops hmd hchar e a b c_m c_den h₀ h₁ R_in) ≤ R ^ 91 * size R_in := by
  have hR1 : 1 ≤ R := by have := hs.hdR; omega
  have hS : 1 ≤ size R_in := hs.size_pos R_in
  have hDz : (2 * d + 1) * d + 1 + 1 ≤ 2 * R ^ 2 := by have := hs.hdR; nlinarith
  have hd2 : d ^ 2 + 1 ≤ 2 * R ^ 2 := by have := hs.hdR; nlinarith
  dsimp only [irredFactor]
  have hH : size (ops.hasseDerivLast (hchar.natNodes (r := d) (pow5Bounds d).le_d) (e - 1)
      (ops.subst (ops.preprocIn a b) R_in)) ≤ R ^ 6 * size R_in :=
    mul_pow_mul_le <| hs.size_hasseDerivLast_le le_rfl (pow_le_pow_mul hR1 hS (by omega)) _ _ _
      (hs.size_substPreproc_le a b R_in)
  refine mul_pow_mul_le <| (hs.size_substShift_le (Nat.le_succ n) (-b) _).trans <|
    Nat.mul_le_mul_left _ <| (hs.size_add_le (Nat.le_succ n) (by omega)
      (base_le_pow_mul hR1 hS (b := 87) (by omega)) _ _ (Fin.forall_fin_one.mpr ?_)).trans_eq
      (by rw [← mul_assoc, ← pow_succ'])
  exact mul_pow_mul_le <| hs.size_subsetLowPartNodes_le hd2
    (pow_le_pow_mul hR1 hS (b := 83) (by omega)) _ d _ <|
    mul_pow_mul_le <| hs.size_awGeneral_le hmd (pow_le_pow_mul hR1 hS (b := 27) (by omega))
      _ _ _ _ m
      (fun _ => (hs.size_const_le _).trans (base_le_pow_mul hR1 hS (by omega)))
      (fun s => mul_pow_mul_le <| hs.size_interpScalar_le hDz
        (pow_le_pow_mul hR1 hS (b := 24) (by omega)) _ s.val _ fun _ =>
          size_evalGAt_le hs _ _ h₁ hS hH _)
      (fun _ => (hs.size_const_le _).trans (base_le_pow_mul hR1 hS (by omega)))

private theorem size_prod_factors_le {F : Type*} [Field F] {Repr : ℕ → Type*}
    {ops : FactorOps F Repr} {size : ∀ {m}, Repr m → ℕ} {n d R k_irr : ℕ}
    (hs : FactorSizeSpec ops size n d R) (hk : k_irr ≤ d)
    (c_g : F) (R_in : Repr n) (R_irr : Fin k_irr → Repr n)
    (h_irr : ∀ j, size (R_irr j) ≤ R ^ 91 * size R_in) :
    size (ops.add ![c_g] ![ops.prodOn univ R_irr]) ≤ R ^ 94 * size R_in := by
  have hR1 : 1 ≤ R := by have := hs.hdR; omega
  have hS : 1 ≤ size R_in := hs.size_pos R_in
  have hprod : size (ops.prodOn univ R_irr) ≤ R ^ 93 * size R_in :=
    mul_pow_mul_le <| hs.size_prodOn_le (Nat.le_succ n) univ
      (by rw [card_univ, Fintype.card_fin]; have := hs.hdR; omega)
      (base_le_pow_mul hR1 hS (by omega)) R_irr fun j _ => h_irr j
  exact (hs.size_add_le (Nat.le_succ n) (by omega) (base_le_pow_mul hR1 hS (by omega)) _ _
    (Fin.forall_fin_one.mpr hprod)).trans_eq (by rw [← mul_assoc, ← pow_succ'])

/-! #### Circuit depth bounds -/

private theorem depth_evalGAt_le {F : Type*} [Field F] {n d : ℕ}
    (nodes_d : Fin (d + 1) ↪ F) (nodes_Rw : Fin (2 * d ^ 2 + 3 * d + 1) ↪ F)
    (h₁ : Polynomial F) (C_H : SPCircuit F (n + 1)) (z₀ : F) :
    (evalGAt (spCircuitOps F) d nodes_d nodes_Rw h₁ C_H z₀).depth ≤ C_H.depth + 13 := by
  dsimp only [evalGAt, spCircuitOps]
  have hHz₀_d := SPCircuit.depth_substCircuit_le
    (fun k => SPCircuit.depth_affineInput_le id (fun _ => (1 : F)) (Fin.lastCases z₀ 0) k) C_H
  refine SPCircuit.depth_add_le (D := C_H.depth + 12) _ _
    (Fin.forall_fin_two.mpr ⟨?_, by simp [SPCircuit.depth_const]⟩)
  refine (SPCircuit.depth_subsetLowPartNodes_le _ _ _ _).trans <|
    Nat.add_le_add_right (SPCircuit.depth_sumOn_le (D := C_H.depth + 8) _ fun _ _ =>
      (SPCircuit.depth_coeffLastNodes_le _ _ _).trans <| Nat.add_le_add_right
        (SPCircuit.depth_mul_le (D := C_H.depth + 5) _ (Fin.forall_fin_two.mpr
          ⟨(SPCircuit.depth_hasseDerivLastNodes_le nodes_d 1 _).trans
              (Nat.add_le_add_right hHz₀_d 3),
            (SPCircuit.depth_prodOn_le (D := C_H.depth + 3) fun _ _ =>
              SPCircuit.depth_add_le (D := C_H.depth + 2) _ _ (Fin.forall_fin_two.mpr
                ⟨by simp [SPCircuit.depth_input], hHz₀_d⟩)).trans (by omega)⟩)) 2) 3

private theorem depth_irredFactor_le {F : Type*} [Field F] {n d m : ℕ}
    (hmd : m ≤ d) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (e : ℕ) (a b : Fin n → F) (c_m c_den : F) (h₀ h₁ : Polynomial F) (C_in : SPCircuit F n) :
    (irredFactor (spCircuitOps F) hmd hchar e a b c_m c_den h₀ h₁ C_in).depth ≤
      C_in.depth + 40 := by
  dsimp only [irredFactor, spCircuitOps]
  have hconst_d (c : F) : (SPCircuit.const (n := n) c).depth ≤ C_in.depth + 19 :=
    (SPCircuit.depth_const _).le.trans (by omega)
  exact (SPCircuit.depth_substCircuit_le
    (fun i => SPCircuit.depth_affineInput_le _ _ _ i) _).trans <|
    Nat.add_le_add_right (SPCircuit.depth_add_le (D := C_in.depth + 37) _ _
      (Fin.forall_fin_one.mpr <| (SPCircuit.depth_subsetLowPartNodes_le _ univ d _).trans <|
        Nat.add_le_add_right (depth_awGeneralCircuit_le m _ _ (D := C_in.depth + 19)
          (fun _ => hconst_d _)
          (fun s => SPCircuit.depth_interpScalar_le _ s.val fun _ =>
            (depth_evalGAt_le _ _ h₁ _ _).trans <| Nat.add_le_add_right
              ((SPCircuit.depth_hasseDerivLastNodes_le _ (e - 1) _).trans <|
                Nat.add_le_add_right (SPCircuit.depth_substCircuit_le
                  (fun i => depth_preprocInputCircuit_le a b i) C_in) 3) 13)
          (fun _ => hconst_d _) m) 3)) 2

/-! #### Main closure theorems -/

private theorem exists_factorRepr_of_dvd {F : Type*} [Field F] {Repr : ℕ → Type*}
    {ops : FactorOps F Repr} {size : ∀ {m}, Repr m → ℕ} {n d R : ℕ}
    (hs : FactorSizeSpec ops size n d R) (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (R_in : Repr n) (hf0 : ops.poly R_in ≠ 0) (hd : (ops.poly R_in).totalDegree ≤ d)
    {g : MvPolynomial (Fin n) F} (hdvd : g ∣ ops.poly R_in)
    {P Q : Repr n → Prop}
    (hP_irred : ∀ {m : ℕ} (hmd : m ≤ d) (e : ℕ) (a b : Fin n → F) (c_m c_den : F)
      (h₀ h₁ : Polynomial F), P (irredFactor ops hmd hchar e a b c_m c_den h₀ h₁ R_in))
    (hQ_out : ∀ {k : ℕ} (c_g : F) (xs : Fin k → Repr n),
      (∀ j, P (xs j)) → Q (ops.add ![c_g] ![ops.prodOn univ xs])) :
    ∃ R_out : Repr n,
      ops.poly R_out = g ∧
      ops.pDepth R_out ≤ ops.pDepth R_in + 8 ∧
      size R_out ≤ R ^ 94 * size R_in ∧
      Q R_out := by
  classical
  have hg0 : g ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdvd))
  obtain ⟨c_g, k_irr, hfac, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg0
  have hg_deg : g.totalDegree ≤ d :=
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hdvd hf0).trans hd
  have h_irred : ∀ j : Fin k_irr, ∃ R_j : Repr n,
      ops.poly R_j = hfac j ∧ ops.pDepth R_j ≤ ops.pDepth R_in + 7 ∧
      size R_j ≤ R ^ 91 * size R_in ∧ P R_j := fun j => by
    obtain ⟨e, a, b, c_m, c_den, hmd, -, -, -, -, hPf_deg, hH_deg, hspec_deg, hDden_deg,
      hPhim_deg, hrec_h⟩ := exists_irreducible_preproc_data
      (hchar.mono (pow5Bounds d).le_preproc) hf0 hd (hhs j).1 ((hhs j).2.2.trans hdvd)
    exact ⟨irredFactor ops hmd hchar e a b c_m c_den _ _ R_in,
      poly_irredFactor ops hmd hchar e a b c_m c_den R_in
        hPf_deg hH_deg hspec_deg hDden_deg hPhim_deg hrec_h,
      pDepth_irredFactor_le ops hmd hchar e a b c_m c_den _ _ R_in,
      size_irredFactor_le hs hmd hchar e a b c_m c_den _ _ R_in,
      hP_irred hmd e a b c_m c_den _ _⟩
  choose R_irr hR_poly hR_pd hR_sz hR_P using h_irred
  refine ⟨ops.add ![c_g] ![ops.prodOn univ R_irr], ?_,
    ops.pDepth_add_le _ _ (Fin.forall_fin_one.mpr
      (ops.pDepth_prodOn_le (Δ := ops.pDepth R_in + 7) univ R_irr fun j _ => hR_pd j)),
    size_prod_factors_le hs (hk_le.trans hg_deg) c_g R_in R_irr hR_sz,
    hQ_out c_g R_irr hR_P⟩
  simp only [ops.poly_add, Fin.sum_univ_one, Matrix.cons_val_zero,
    ops.poly_prodOn, hR_poly, ← hg_eq]

/-- **Constant-depth `SPFormula` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_spFormula_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (F_in : SPFormula F n) (hf0 : F_in.polynomial ≠ 0) (hd : F_in.polynomial.totalDegree ≤ d)
    {g : MvPolynomial (Fin n) F} (hdvd : g ∣ F_in.polynomial) :
    ∃ F_out : SPFormula F n,
      F_out.polynomial = g ∧
      F_out.productDepth ≤ F_in.productDepth + 8 ∧
      F_out.nodeCount ≤ factorClosureFormulaCost d * F_in.nodeCount := by
  obtain ⟨F_out, hpoly, hpd, hnc, -⟩ :=
    exists_factorRepr_of_dvd (spFormulaSizeSpec F n d) hchar F_in hf0 hd hdvd
      (P := fun _ => True) (Q := fun _ => True)
      (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ => trivial)
  exact ⟨F_out, hpoly, hpd, hnc⟩

/-- **Constant-depth `SPCircuit` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_spCircuit_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (C_in : SPCircuit F n) (hf0 : C_in.polynomial ≠ 0) (hd : C_in.polynomial.totalDegree ≤ d)
    {g : MvPolynomial (Fin n) F} (hdvd : g ∣ C_in.polynomial) :
    ∃ C_out : SPCircuit F n,
      C_out.polynomial = g ∧
      C_out.productDepth ≤ C_in.productDepth + 8 ∧
      C_out.depth ≤ C_in.depth + 42 ∧
      SPCircuit.wireSize C_out ≤ factorClosureCircuitCost d n * SPCircuit.wireSize C_in := by
  obtain ⟨C_out, hpoly, hpd, hws, hdep⟩ :=
    exists_factorRepr_of_dvd (spCircuitSizeSpec F n d) hchar C_in hf0 hd hdvd
      (P := fun C => C.depth ≤ C_in.depth + 40) (Q := fun C => C.depth ≤ C_in.depth + 42)
      (fun hmd e a b c_m c_den h₀ h₁ =>
        depth_irredFactor_le hmd hchar e a b c_m c_den h₀ h₁ C_in)
      (fun _ _ hxs =>
        SPCircuit.depth_add_le (D := C_in.depth + 41) _ _ (Fin.forall_fin_one.mpr
          (SPCircuit.depth_prodOn_le (D := C_in.depth + 40) fun j _ => hxs j)))
  exact ⟨C_out, hpoly, hpd, hdep, hws⟩

/-- **Binary arithmetic `Formula` closure under multivariate factorization** in zero or large
characteristic (`CharZeroOrGt F ((d + 2) ^ 5)`). -/
theorem exists_arithFormula_of_dvd {F : Type*} [Field F] {n d : ℕ}
    (hchar : CharZeroOrGt F ((d + 2) ^ 5))
    (F_in : Formula (arithSignature F) n) (hf0 : Formula.arithPoly F_in ≠ 0)
    (hd : (Formula.arithPoly F_in).totalDegree ≤ d)
    {g : MvPolynomial (Fin n) F} (hdvd : g ∣ Formula.arithPoly F_in) :
    ∃ F_out : Formula (arithSignature F) n,
      Formula.arithPoly F_out = g ∧
      F_out.nodeCount ≤ 5 * factorClosureFormulaCost d * F_in.nodeCount := by
  have hp := polynomial_arithFormulaToSPFormula F_in
  obtain ⟨F_sp, hpoly, -, hnc⟩ := exists_spFormula_of_dvd hchar (arithFormulaToSPFormula F_in)
    (hp.symm ▸ hf0) (hp.symm ▸ hd) (hp.symm ▸ hdvd)
  refine ⟨spFormulaToArithFormula F_sp, (arithPoly_spFormulaToArithFormula F_sp).trans hpoly, ?_⟩
  rw [nodeCount_arithFormulaToSPFormula] at hnc
  exact (nodeCount_spFormulaToArithFormula_le F_sp).trans
    ((Nat.mul_le_mul_left 5 hnc).trans_eq (by ring))

end LargeCharClosure

section SanityChecks

private example :
    let C_in : SPCircuit ℚ 2 :=
      SPCircuit.mul ![SPCircuit.add ![1, -1] ![SPCircuit.input 0, SPCircuit.input 1],
        SPCircuit.add ![1, 1] ![SPCircuit.input 0, SPCircuit.input 1]]
    ∃ C_out : SPCircuit ℚ 2,
      C_out.polynomial = MvPolynomial.X 0 - MvPolynomial.X 1 ∧
      C_out.productDepth ≤ C_in.productDepth + 8 ∧
      C_out.depth ≤ C_in.depth + 42 := by
  intro C_in
  have hpoly : C_in.polynomial =
      (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 1) := by
    simp [C_in, SPCircuit.polynomial_mul, SPCircuit.polynomial_add, SPCircuit.polynomial_input,
      Fin.prod_univ_two, Fin.sum_univ_two, sub_eq_add_neg]
  have hf0 : C_in.polynomial ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    rw [hpoly] at this; norm_num at this
  obtain ⟨C_out, hp, hpd, hdep, _⟩ := exists_spCircuit_of_dvd (d := 2)
    (CharZeroOrGt.of_charZero ℚ _) C_in hf0 (by rw [hpoly]; total_degree)
    (hpoly ▸ dvd_mul_right _ _)
  exact ⟨C_out, hp, hpd, hdep⟩

private example :
    let F_in : SPFormula (ZMod 1031) 2 :=
      SPFormula.mul ![SPFormula.add ![1, -1] ![.input 0, .input 1],
        SPFormula.add ![1, -1] ![.input 0, .input 1]]
    ∃ F_out : SPFormula (ZMod 1031) 2,
      F_out.polynomial = MvPolynomial.X 0 - MvPolynomial.X 1 ∧
      F_out.productDepth ≤ F_in.productDepth + 8 ∧
      F_out.nodeCount ≤ factorClosureFormulaCost 2 * F_in.nodeCount := by
  have : Fact (Nat.Prime 1031) := ⟨by norm_num⟩
  intro F_in
  have hpoly : F_in.polynomial = (MvPolynomial.X (0 : Fin 2) - MvPolynomial.X 1) ^ 2 := by
    simp [F_in, Fin.prod_univ_two, Fin.sum_univ_two, sq, sub_eq_add_neg]
  have hf0 : F_in.polynomial ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ZMod 1031)) h0
    rw [hpoly] at this
    simp at this
  exact exists_spFormula_of_dvd (d := 2) (Or.inr (by rw [ZMod.ringChar_zmod_n]; norm_num)) F_in hf0
    (by rw [hpoly]; total_degree) (by rw [hpoly, sq]; exact dvd_mul_right _ _)

end SanityChecks

end Cslib.Circuits.Arithmetic
